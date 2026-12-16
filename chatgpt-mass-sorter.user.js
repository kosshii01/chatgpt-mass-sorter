// ==UserScript==
// @name         ChatGPT Chat Mass Sorter
// @namespace    local.chatgpt.mass-sorter
// @version      1.6.5
// @description  Rank ChatGPT chats by conversation mass, cache full user/assistant text locally, live-search it with literal/fuzzy and kana-aware modes, expand every matching message on demand, and export/backup full conversations.
// @match        https://chatgpt.com/*
// @match        https://chat.openai.com/*
// @run-at       document-idle
// @grant        none
// @noframes
// ==/UserScript==

(() => {
  'use strict';

  const APP_ID = 'cg-mass-sorter';
  // Stable storage keys intentionally do NOT contain the userscript version.
  // This keeps the first full scan and all statistics across future script updates.
  const CACHE_KEY = `${APP_ID}:cache`;
  const INDEX_KEY = `${APP_ID}:index`;
  // Large statistics/index snapshots live in IndexedDB; legacy localStorage keys
  // are read only for one-time migration, not used for future writes.
  const STATE_DB_NAME = `${APP_ID}:statistics-state:v1`;
  const STATE_SIGNAL_KEY = `${APP_ID}:statistics-committed:v1`;
  const STATE_MIGRATED_KEY = `${APP_ID}:statistics-migrated:v1`;
  const STATE_MIGRATION_LOCK = `${APP_ID}:statistics-migration:v1`;
  let stateDbPromise = null;
  let stateStorageReady = false;
  let stateStorageError = null;
  const SYNC_KEY = `${APP_ID}:sync`;
  const SETTINGS_KEY = `${APP_ID}:settings`;
  // Small, independent diagnostic journal: never mix this with statistics cache or IndexedDB.
  const DIAGNOSTIC_KEY = `${APP_ID}:diagnostics:v1`;
  // 403/404 detail responses are quarantined per account/workspace; no chat/index/DB data is deleted.
  const UNAVAILABLE_KEY = `${APP_ID}:unavailable:v1`;
  const DIAGNOSTIC_LIMIT = 160;
  // Keep the floating-button layout in its own key. It used to live only inside
  // the general settings blob, so an unrelated settings reset/parse failure could
  // make the button jump back to its default position.
  const FAB_LAYOUT_KEY = `${APP_ID}:fab-layout:v1`;
  const LEGACY_KEYS = {
    cache: [`${APP_ID}:cache:v1`],
    settings: [`${APP_ID}:settings:v1`],
  };
  const PAGE_SIZE = 100;
  const DETAIL_CONCURRENCY = 1;
  const REQUEST_SPACING_MS = 450;
  // Conversation-body requests are deliberately much slower than metadata requests.
  // 4 seconds = ~15 detail requests/minute in the happy path.
  const DETAIL_REQUEST_SPACING_MS = 4 * 1000;
  const MAX_TRANSIENT_RETRIES = 5;
  // Long-haul 429 policy: first hit -> 5 min, second -> 15 min, third+ -> 30 min.
  // There is intentionally no hard retry ceiling: the queue keeps its place until
  // the user presses Stop, even if the server remains rate-limited for hours.
  const RATE_LIMIT_PAUSE_STEPS_MS = [5 * 60 * 1000, 15 * 60 * 1000, 30 * 60 * 1000];
  const CHECKPOINT_KEY = `${APP_ID}:checkpoint`;
  const RATE_STATE_KEY = `${APP_ID}:rate-state`;
  const SCAN_LOCK_KEY = `${APP_ID}:scan-lock`;
  // Web Locks is atomic and has no expiring heartbeat (background tabs can be throttled).
  const AUTO_SYNC_KEY = `${APP_ID}:auto-sync:v1`;
  const BASELINE_RESET_PREFIX = `${APP_ID}:baseline-reset:`;
  let scanLockRelease = null;
  let scanLockRequestPending = false;
  let autoSyncTimer = 0;
  let autoSyncGeneration = 0;
  const INSTANCE_ID = (typeof crypto !== 'undefined' && typeof crypto.randomUUID === 'function')
    ? crypto.randomUUID()
    : `${Date.now()}-${Math.random().toString(36).slice(2)}`;
  const RENDER_LIMIT_DEFAULT = 250;
  const DELTA_OVERLAP_MS = 5 * 60 * 1000;

  // Full-text search data is intentionally kept in IndexedDB instead of localStorage.
  // A complete history can easily exceed tens of megabytes, while localStorage is
  // commonly limited to only a few megabytes per origin.
  const FULLTEXT_DB_NAME = `${APP_ID}:fulltext:v1`;
  const FULLTEXT_DB_VERSION = 2;
  // Independent additive archive: never upgrade or mutate the established
  // full-text DB schema to collect model labels and displayed reasoning recaps.
  const AUX_DB_NAME = `${APP_ID}:message-metadata:v1`;
  // Independent, tiny preference key: enabled by default; never reset other saved preferences.
  const AUTO_ANALYSIS_ARCHIVE_KEY = `${APP_ID}:auto-analysis-archive:v1`;
  let auxiliaryDbPromise = null;
  // One-off, memory-only diagnostic report; never store an API response or raw recap text.
  let recapDiagnosticReport = null;
  let recapDiagnosticRunning = false;
  let recapActivitySaved = false;
  let recapCandidateRequestSerial = 0;
  // Temporary, in-memory comparison inputs. Nothing here is persisted unless
  // the user expressly exports a selected excerpt. Never keep hidden thoughts.
  let recapShortApiValues = [];
  let recapLatestVisibleSelection = null;


  const FULLTEXT_RENDER_LIMIT_DEFAULT = 200;
  let fullTextDbPromise = null;

  // Deferred automatic full-text repair uses the same lock and ON/OFF setting
  // as regular synchronization. The initial repair runs within the sync lock.
  let startupFullTextBootstrapTimer = 0;

  const DEFAULT_SETTINGS = {
    includeArchived: false,
    includeProjects: true,
    autoSync: true,
    sort: 'mass',
    direction: 'desc',
    renderLimit: RENDER_LIMIT_DEFAULT,
    // Optional personal synonym/abbreviation groups for fuzzy full-text search.
    // One group per line, separated with =, |, comma or tab.
    fullTextFuzzyAliases: '',
    // Ordering used by the full-text search result list. 'best' preserves the
    // historical behavior: fuzzy=relevance, literal=hit count, then newest update.
    fullTextResultSort: 'best',
    fab: { x: null, y: null, xRatio: null, yRatio: null, width: 110, height: 40, fontSize: 13, label: '📚 物量順' },
  };

  migrateLegacyStorage();
  const loadedSettings = loadJson(SETTINGS_KEY, {});
  const loadedFabLayout = loadBestFabLayout(loadedSettings);
  const state = {
    token: null,
    accountId: null,
    authContextReady: false,
    userScope: null,
    metadata: [],
    rows: [],
    cache: loadCacheWithCheckpoint(false),
    index: loadJson(INDEX_KEY, {}),
    sync: { lastSyncAt: 0, normalBaseline: false, archivedBaseline: false, projectBaselines: {}, ...loadJson(SYNC_KEY, {}) },
    settings: {
      ...DEFAULT_SETTINGS,
      ...loadedSettings,
      autoSync: isAutoSyncEnabled(),
      fab: { ...DEFAULT_SETTINGS.fab, ...(loadedSettings.fab || {}), ...(loadedFabLayout || {}) },
    },
    running: false,
    cancelled: false,
    progressDone: 0,
    progressTotal: 0,
    // A normal sync may be followed by automatic full-text repair. Keep its
    // summary in memory until both stages finish, instead of leaving the last
    // visible status as "本文DB取得対象は完了".
    lastSyncSummary: null,
    currentFilter: '',
    onlyScanned: false,
    sourceFilter: 'all',
    fabEditOriginal: null,
    fabDraft: null,
    rateLimit: loadRateLimitState(),
    autoWork: false,
    fullTextSearchResults: [],
    fullTextSearchTerms: [],
    fullTextSearchCaseSensitive: false,
    fullTextSearchKanaSensitive: false,
    fullTextSearchMode: 'literal',
    fullTextSearchHighlightTerms: [],
    fullTextSearchRunning: false,
    fullTextSearchCancelled: false,
    // Live-search coordination. Every input/options change increments the generation.
    // An in-flight older search aborts at the next document boundary and only the
    // newest generation is then executed, preventing stale results from flashing.
    fullTextSearchGeneration: 0,
    fullTextSearchPending: false,
    fullTextSearchManualStop: false,
    fullTextTransferRunning: false,
    fullTextRenderLimit: FULLTEXT_RENDER_LIMIT_DEFAULT,
    // Search cards show three compact snippets by default. Expanded cards are
    // opt-in because a single conversation can contain hundreds of matching
    // messages and rendering them all globally would make the dialog sluggish.
    fullTextExpandedResultIds: new Set(),
    fullTextExpandedDocs: new Map(),
    fullTextExpandLoading: new Set(),
    // Bulk preview/full-message toggle for the search-result cards currently rendered.
    // The token cancels a bulk load immediately when the query changes or the panel closes.
    fullTextBulkExpandRunning: false,
    fullTextBulkExpandToken: 0,
    fullTextLastScope: '',
    fullTextSaveWarningShown: false,
  };

  function migrateLegacyStorage() {
    try {
      if (localStorage.getItem(STATE_MIGRATED_KEY) !== '1' && !localStorage.getItem(CACHE_KEY)) {
        for (const key of LEGACY_KEYS.cache) {
          const v = localStorage.getItem(key);
          if (v) { localStorage.setItem(CACHE_KEY, v); break; }
        }
      }
      if (!localStorage.getItem(SETTINGS_KEY)) {
        for (const key of LEGACY_KEYS.settings) {
          const v = localStorage.getItem(key);
          if (v) { localStorage.setItem(SETTINGS_KEY, v); break; }
        }
      }
    } catch (err) {
      console.warn('[Chat Mass Sorter] Legacy cache migration failed:', err);
    }
  }

  function sanitizeStoredFab(raw) {
    if (!raw || typeof raw !== 'object' || Array.isArray(raw)) return null;
    const out = {};
    for (const key of ['x', 'y', 'xRatio', 'yRatio', 'width', 'height', 'fontSize']) {
      if (raw[key] == null || raw[key] === '') continue;
      const n = Number(raw[key]);
      if (Number.isFinite(n)) out[key] = n;
    }
    if (typeof raw.label === 'string' && raw.label.trim()) out.label = raw.label.slice(0, 40);
    return Object.keys(out).length ? out : null;
  }

  function fabLooksCustomized(fab) {
    if (!fab) return false;
    if (fab.x != null || fab.y != null) return true;
    if (fab.width != null && Number(fab.width) !== DEFAULT_SETTINGS.fab.width) return true;
    if (fab.height != null && Number(fab.height) !== DEFAULT_SETTINGS.fab.height) return true;
    if (fab.fontSize != null && Number(fab.fontSize) !== DEFAULT_SETTINGS.fab.fontSize) return true;
    if (fab.label != null && String(fab.label) !== DEFAULT_SETTINGS.fab.label) return true;
    return false;
  }

  function loadBestFabLayout(loadedSettings = {}) {
    try {
      // The dedicated key is authoritative from v1.2.7 onward.
      const dedicated = sanitizeStoredFab(loadJson(FAB_LAYOUT_KEY, null));
      if (dedicated) return dedicated;

      // Try every historical settings location before accepting a default layout.
      // This can recover a previously saved position if another settings blob was
      // reset while an older copy still survives in localStorage.
      const candidates = [];
      const add = value => {
        const fab = sanitizeStoredFab(value?.fab ?? value);
        if (fab) candidates.push(fab);
      };
      add(loadedSettings);
      for (const key of [SETTINGS_KEY, ...LEGACY_KEYS.settings]) add(loadJson(key, null));

      // Also inspect old app-owned keys without assuming an exact historical name.
      for (let i = 0; i < localStorage.length; i++) {
        const key = localStorage.key(i);
        if (!key || !key.startsWith(`${APP_ID}:`) || key === FAB_LAYOUT_KEY) continue;
        if (!/setting|layout|fab|position/i.test(key)) continue;
        add(loadJson(key, null));
      }

      const best = candidates.find(fabLooksCustomized) || candidates[0] || null;
      if (best) saveJson(FAB_LAYOUT_KEY, best);
      return best || {};
    } catch (err) {
      console.warn('[Chat Mass Sorter] Failed to restore floating-button layout:', err);
      return sanitizeStoredFab(loadedSettings?.fab) || {};
    }
  }

  function saveFabLayout(layout) {
    const fab = sanitizeStoredFab(layout);
    if (!fab) return false;
    return saveJson(FAB_LAYOUT_KEY, fab);
  }

  function loadJson(key, fallback) {
    try {
      const raw = localStorage.getItem(key);
      return raw ? JSON.parse(raw) : fallback;
    } catch {
      return fallback;
    }
  }

  function saveJson(key, value) {
    try {
      localStorage.setItem(key, JSON.stringify(value));
      return true;
    } catch (err) {
      console.warn('[Chat Mass Sorter] Failed to save local cache:', err);
      return false;
    }
  }

  // Diagnostic logs contain chat titles and conversation IDs but NEVER conversation
  // bodies, bearer tokens, cookie values, API response bodies, or stack traces.
  // Retaining a small journal across reloads makes an elusive one-chat error inspectable.
  let diagnosticEntries = (() => {
    const data = loadJson(DIAGNOSTIC_KEY, []);
    return Array.isArray(data) ? data.slice(-DIAGNOSTIC_LIMIT) : [];
  })();
  let diagnosticPersistenceFailed = false;

  // Only a detail API's 403/404 qualifies. A 429, 5xx, network failure, or
  // transient IndexedDB problem must NEVER be put into this registry.
  const unavailableEntries = (() => {
    const saved = loadJson(UNAVAILABLE_KEY, {});
    return saved && typeof saved === 'object' && !Array.isArray(saved) ? saved : {};
  })();
  function unavailableKey(scope, id) {
    return `${scope}\u0000${id}`;
  }
  function unavailableFor(meta, scope) {
    if (!meta?.id || !scope) return null;
    const entry = unavailableEntries[unavailableKey(scope, meta.id)];
    // When the server changes the metadata version, give a previously blocked
    // chat a fresh chance. Explicit manual retry also removes this marker.
    return entry && (entry.httpStatus === 403 || entry.httpStatus === 404) &&
      entry.versionKey === String(meta.update_time || '') ? entry : null;
  }
  function unavailableCount(metadata, scope) {
    return metadata.reduce((count, meta) => count + (unavailableFor(meta, scope) ? 1 : 0), 0);
  }
  function markUnavailable(meta, scope, status) {
    if (!meta?.id || !scope || (status !== 403 && status !== 404)) return false;
    const key = unavailableKey(scope, meta.id);
    unavailableEntries[key] = {
      id: meta.id, scope, title: String(meta.title || '無題のチャット'),
      versionKey: String(meta.update_time || ''), httpStatus: status, at: new Date().toISOString(),
    };
    const saved = saveJson(UNAVAILABLE_KEY, unavailableEntries);
    if (!saved) diagnosticLog('warn', 'unavailable_save_failed', { meta,
      note: 'アクセス不可の一時除外を保存できません。ページ再読込後に再試行される場合があります。' });
    refreshDiagnosticPreview();
    return saved;
  }
  function clearUnavailableEntry(meta, scope) {
    const key = unavailableKey(scope, meta?.id || '');
    if (Object.hasOwn(unavailableEntries, key)) {
      delete unavailableEntries[key];
      saveJson(UNAVAILABLE_KEY, unavailableEntries);
      refreshDiagnosticPreview();
    }
  }
  async function retryUnavailableChats() {
    if (state.running || state.fullTextSearchRunning || state.fullTextTransferRunning) {
      toast('取得・検索・バックアップ/復元の完了後に再確認してください。', 'warn');
      return;
    }
    if (!confirm('アクセス不可として一時除外した会話を再確認しますか？ 403/404が続いた場合は再び除外します。保存済み本文は消しません。')) return;
    await buildFullTextDatabase({ retryUnavailable: true });
  }

  function clearUnavailableForRetry(scope) {
    const entries = Object.entries(unavailableEntries).filter(([, item]) => item?.scope === scope);
    if (!entries.length) { toast('このアカウントにアクセス不可の一時除外はありません。'); return false; }
    for (const [key] of entries) delete unavailableEntries[key];
    if (!saveJson(UNAVAILABLE_KEY, unavailableEntries)) {
      for (const [key, entry] of entries) unavailableEntries[key] = entry;
      diagnosticLog('warn', 'unavailable_clear_save_failed', { note: '一時除外の解除を保存できませんでした。' });
      toast('除外解除の保存に失敗しました。ブラウザのサイトデータ容量を確認してください。', 'warn');
      return false;
    }
    diagnosticLog('info', 'unavailable_manual_retry', { details: { requested: entries.length }, note: 'ユーザー操作により、アクセス不可の項目を再取得対象へ戻しました。' });
    refreshDiagnosticPreview();
    return true;
  }

  function safeDiagnosticMessage(err) {
    if (!err) return '';
    const status = Number(err.httpStatus || 0);
    if (status >= 100 && status <= 599) return `HTTP ${status}（サーバー応答本文は記録しません）`;
    const name = String(err.name || 'Error').slice(0, 70);
    if (name === 'SyntaxError') return 'SyntaxError: 応答またはデータの解析に失敗しました（入力内容は記録しません）';
    const message = String(err.message || err || '')
      .replace(/Bearer\s+[^\s,'"<>]+/gi, 'Bearer [REDACTED]')
      .replace(/(access[_-]?token|authorization|cookie|session[_-]?token)\s*[:=]\s*[^\s,'"<>]+/gi, '$1=[REDACTED]')
      .replace(/https?:\/\/[^\s]+/gi, '[URL omitted]')
      .replace(/[\r\n\t]+/g, ' ')
      .slice(0, 320);
    return `${name}: ${message}`;
  }

  function diagnosticLog(level, phase, { meta = null, err = null, note = '', status = 0, details = null } = {}) {
    try {
      const entry = {
        at: new Date().toISOString(),
        level: ['info', 'warn', 'error'].includes(level) ? level : 'info',
        phase: String(phase || 'unknown').slice(0, 64),
        conversationId: String(meta?.id || '').slice(0, 150),
        title: String(meta?.title || '').slice(0, 160),
        source: String(meta?._source || '').slice(0, 36),
        httpStatus: Number(err?.httpStatus || status || 0),
        error: safeDiagnosticMessage(err),
        note: String(note || '').slice(0, 240),
      };
      if (details && typeof details === 'object') {
        // Explicit allowlist; arbitrary API payloads must not enter the log.
        entry.details = {};
        for (const key of ['requested','processed','failures','remaining','storedExists','versionMatch','titleMatch','sourceMatch','projectMatch','urlMatch','excluded']) {
          if (typeof details[key] === 'number' || typeof details[key] === 'boolean') entry.details[key] = details[key];
        }
      }
      const latest = loadJson(DIAGNOSTIC_KEY, []);
      if (!diagnosticPersistenceFailed && Array.isArray(latest)) diagnosticEntries = latest;
      diagnosticEntries.push(entry);
      diagnosticEntries = diagnosticEntries.slice(-DIAGNOSTIC_LIMIT);
      // Site storage may be full; retain the current-session log in memory anyway.
      if (!saveJson(DIAGNOSTIC_KEY, diagnosticEntries)) diagnosticPersistenceFailed = true;
      refreshDiagnosticPreview();
    } catch (logError) {
      console.warn('[Chat Mass Sorter] Diagnostic journal unavailable:', logError?.name || 'Error');
    }
  }

  function diagnosticEntryLine(entry) {
    const parts = [entry.at, `[${entry.level.toUpperCase()}]`, entry.phase];
    if (entry.conversationId) parts.push(`ID=${entry.conversationId}`);
    if (entry.title) parts.push(`タイトル=${entry.title}`);
    if (entry.source) parts.push(`種類=${entry.source}`);
    if (entry.httpStatus) parts.push(`HTTP=${entry.httpStatus}`);
    if (entry.error) parts.push(`原因=${entry.error}`);
    if (entry.note) parts.push(entry.note);
    if (entry.details) parts.push(JSON.stringify(entry.details));
    return parts.join(' | ');
  }

  function refreshDiagnosticPreview() {
    const summary = document.getElementById(`${APP_ID}-ft-diagnostics-summary`);
    const preview = document.getElementById(`${APP_ID}-ft-diagnostics-preview`);
    const bad = diagnosticEntries.filter(x => x.level === 'warn' || x.level === 'error').length;
    const scope = state.fullTextLastScope;
    const blocked = scope ? Object.values(unavailableEntries).filter(x => x?.scope === scope) : [];
    if (summary) summary.textContent = `診断ログ（${fmtInt(diagnosticEntries.length)}件・警告/エラー ${fmtInt(bad)}件${diagnosticPersistenceFailed ? '・保存失敗' : ''}）`;
    if (preview) {
      const blockedDetails = scope
        ? `現在のアカウントでアクセス不可（自動取得除外）：${fmtInt(blocked.length)}件` +
          (blocked.length ? '\n' + blocked.map(x => `HTTP ${x.httpStatus} | ID=${x.id} | タイトル=${x.title}`).join('\n') : '') + '\n\n'
        : '';
      preview.textContent = (diagnosticPersistenceFailed ? '注意：ブラウザへのログ保存に失敗しました。再起動前にTXT出力してください。\n\n' : '') + blockedDetails + (diagnosticEntries.length
        ? diagnosticEntries.slice(-30).map(diagnosticEntryLine).join('\n')
        : '記録はまだありません。本文DB構築/更新を実行すると、失敗した段階と会話IDが記録されます。');
    }
  }

  function exportDiagnosticLog() {
    // No network calls: diagnostics are exported directly from the local journal.
    const header = [
      'Chat Mass Sorter 診断ログ / version 1.5.5',
      `出力日時: ${new Date().toISOString()}`,
      `記録件数: ${diagnosticEntries.length}（直近 ${DIAGNOSTIC_LIMIT} 件まで）`,
      '注意: 会話ID・タイトルが含まれます。会話本文、認証トークン、Cookie、API応答本文は記録しません。',
      'v1.4.5以降の失敗が対象です。403/404はアクセス不可として自動再試行から一時除外されます。',
      '',
    ];
    downloadTextFile(`chatgpt_mass_sorter_diagnostic_log_v1.5.4_${filenameStamp()}.txt`,
      '\uFEFF' + header.concat(diagnosticEntries.map(diagnosticEntryLine)).join('\n'));
  }

  function clearDiagnosticLog() {
    if (!confirm('診断ログのみ削除します。本文DBや統計キャッシュは削除しません。よろしいですか？')) return;
    diagnosticEntries = [];
    diagnosticPersistenceFailed = false;
    try { localStorage.removeItem(DIAGNOSTIC_KEY); } catch (_) {}
    refreshDiagnosticPreview();
    toast('診断ログを削除しました。');
  }

  function loadCacheWithCheckpoint(recover = false) {
    const cache = loadJson(CACHE_KEY, {});
    const journal = loadJson(CHECKPOINT_KEY, []);
    if (!Array.isArray(journal) || journal.length === 0) return cache;

    let recovered = 0;
    for (const entry of journal) {
      if (!entry?.id || !entry?.stats) continue;
      cache[entry.id] = entry.stats;
      recovered++;
    }
    if (recover && recovered > 0) {
      // Fold the tiny crash-safe journal back into the main cache on startup.
      if (saveJson(CACHE_KEY, cache)) {
        try { localStorage.removeItem(CHECKPOINT_KEY); } catch (_) {}
      }
      console.info(`[Chat Mass Sorter] Recovered ${recovered} detail checkpoint(s) from the previous session.`);
    }
    return cache;
  }

  // Statistics/index storage is separate from the existing full-text DB: no
  // full-text migration, record deletion or version change is necessary.
  async function openStatisticsStateDb() {
    if (stateDbPromise) return stateDbPromise;
    stateDbPromise = new Promise((resolve, reject) => {
      if (!globalThis.indexedDB) { reject(new Error('IndexedDBが利用できません。')); return; }
      const req = indexedDB.open(STATE_DB_NAME, 1);
      req.onupgradeneeded = () => {
        const db = req.result;
        if (!db.objectStoreNames.contains('snapshots')) db.createObjectStore('snapshots');
        if (!db.objectStoreNames.contains('checkpoints')) db.createObjectStore('checkpoints');
      };
      req.onsuccess = () => resolve(req.result);
      req.onerror = () => reject(req.error || new Error('統計DBを開けません。'));
      req.onblocked = () => console.warn('[Chat Mass Sorter] Statistics DB upgrade blocked by another tab.');
    }).catch(err => { stateDbPromise = null; throw err; });
    return stateDbPromise;
  }

  async function readStatisticsState() {
    const db = await openStatisticsStateDb();
    return new Promise((resolve, reject) => {
      const tx = db.transaction(['snapshots', 'checkpoints'], 'readonly');
      const snapReq = tx.objectStore('snapshots').get('main');
      const checksReq = tx.objectStore('checkpoints').getAll();
      let snapshot = null, checkpoints = [];
      snapReq.onsuccess = () => { snapshot = snapReq.result || null; };
      checksReq.onsuccess = () => { checkpoints = checksReq.result || []; };
      tx.oncomplete = () => resolve({ snapshot, checkpoints });
      tx.onabort = () => reject(tx.error || new Error('統計DBの読み込みに失敗しました。'));
      tx.onerror = () => reject(tx.error || new Error('統計DBの読み込みに失敗しました。'));
    });
  }

  async function commitStatisticsState({ clearCheckpoints = true } = {}) {
    if (!stateStorageReady) throw new Error('統計DBが準備できていません。');
    const db = await openStatisticsStateDb();
    // One transaction commits all three pieces together. A failed transaction
    // never advances the persistent sync cursor by itself.
    await new Promise((resolve, reject) => {
      const tx = db.transaction(['snapshots', 'checkpoints'], 'readwrite');
      tx.objectStore('snapshots').put({
        index: state.index, cache: state.cache, sync: state.sync,
        savedAt: Date.now(), schemaVersion: 1,
      }, 'main');
      if (clearCheckpoints) tx.objectStore('checkpoints').clear();
      tx.oncomplete = () => resolve();
      tx.onabort = () => reject(tx.error || new Error('統計DBへの保存が中断されました。'));
      tx.onerror = () => reject(tx.error || new Error('統計DBへの保存に失敗しました。'));
    });
    // This is merely a small cross-tab notification; failure doesn't invalidate
    // the already committed IndexedDB transaction.
    try { localStorage.setItem(STATE_SIGNAL_KEY, `${Date.now()}:${INSTANCE_ID}`); } catch (_) {}
    return true;
  }

  async function appendCheckpoint(stats) {
    if (!stats?.id || !stateStorageReady) return;
    const db = await openStatisticsStateDb();
    await new Promise((resolve, reject) => {
      const tx = db.transaction('checkpoints', 'readwrite');
      tx.objectStore('checkpoints').put({ id: stats.id, stats }, stats.id);
      tx.oncomplete = () => resolve();
      tx.onabort = () => reject(tx.error || new Error('統計チェックポイントの保存に失敗しました。'));
      tx.onerror = () => reject(tx.error || new Error('統計チェックポイントの保存に失敗しました。'));
    });
  }

  function mergeRecoveredStats(target, entries) {
    for (const entry of entries) {
      const item = entry?.stats;
      if (!entry?.id || !item?.id || item.id !== entry.id) continue;
      const old = target[entry.id];
      if (!old || Number(item.scannedAt || 0) >= Number(old.scannedAt || 0)) {
        target[entry.id] = item;
      }
    }
  }

  async function hydrateStatisticsState({ migrateLegacy = false } = {}) {
    // Reentrant reads are safe while another tab is running; writes during
    // migration are serialized across tabs using a separate Web Lock.
    const load = async () => {
      const { snapshot, checkpoints } = await readStatisticsState();
      if (!snapshot) {
        if (!migrateLegacy) throw new Error('統計DBの初回移行がまだ完了していません。');
        // The original keys and crash journal are used as the migration input.
        // We never remove them until a new snapshot has COMMITTED and is readable.
        const readLegacyStrict = (key, fallback) => {
          const raw = localStorage.getItem(key);
          if (raw == null) return fallback;
          const value = JSON.parse(raw);
          if (!value || typeof value !== 'object' || Array.isArray(value)) {
            throw new Error(`旧保存データ (${key}) の形式が不正です。移行せず元データを保持しました。`);
          }
          return value;
        };
        state.index = readLegacyStrict(INDEX_KEY, {});
        const oldCache = localStorage.getItem(CACHE_KEY) != null
          ? readLegacyStrict(CACHE_KEY, {})
          : readLegacyStrict(LEGACY_KEYS.cache[0], {});
        state.cache = oldCache;
        const legacyJournalRaw = localStorage.getItem(CHECKPOINT_KEY);
        if (legacyJournalRaw != null) {
          const legacyJournal = JSON.parse(legacyJournalRaw);
          if (!Array.isArray(legacyJournal)) throw new Error('旧チェックポイントの形式が不正です。');
          mergeRecoveredStats(state.cache, legacyJournal);
        }
        state.sync = { lastSyncAt: 0, normalBaseline: false, archivedBaseline: false, projectBaselines: {}, ...readLegacyStrict(SYNC_KEY, {}) };
        stateStorageReady = true;
        try { await commitStatisticsState(); }
        catch (err) { stateStorageReady = false; throw err; }
        const verify = (await readStatisticsState()).snapshot;
        if (!verify || JSON.stringify(verify.index) !== JSON.stringify(state.index) ||
            JSON.stringify(verify.cache) !== JSON.stringify(state.cache) ||
            JSON.stringify(verify.sync) !== JSON.stringify(state.sync)) {
          stateStorageReady = false;
          throw new Error('旧キャッシュの移行検証が完了しませんでした。旧データは保持しています。');
        }
        // Free the site's tight localStorage quota AFTER the verified migration.
        // These are only obsolete duplicates; the actual conversation text DB
        // and all newly committed statistics remain intact in IndexedDB.
        for (const key of [INDEX_KEY, CACHE_KEY, CHECKPOINT_KEY]) {
          try { localStorage.removeItem(key); } catch (_) {}
        }
        try { localStorage.setItem(STATE_MIGRATED_KEY, '1'); } catch (_) {}
        return;
      }
      state.index = snapshot.index && typeof snapshot.index === 'object' ? snapshot.index : {};
      state.cache = snapshot.cache && typeof snapshot.cache === 'object' ? snapshot.cache : {};
      state.sync = { lastSyncAt: 0, normalBaseline: false, archivedBaseline: false, projectBaselines: {}, ...(snapshot.sync || {}) };
      mergeRecoveredStats(state.cache, checkpoints);
      const legacyJournal = loadJson(CHECKPOINT_KEY, []);
      if (Array.isArray(legacyJournal)) mergeRecoveredStats(state.cache, legacyJournal);
      stateStorageReady = true;
      // Pending checkpoint recovery can be folded in on the next exclusive write.
    };
    try {
      if (migrateLegacy && navigator.locks?.request) {
        await navigator.locks.request(STATE_MIGRATION_LOCK, { mode: 'exclusive' }, load);
      } else {
        await load();
      }
      stateStorageError = null;
    } catch (err) {
      stateStorageError = err;
      stateStorageReady = false;
      throw err;
    }
  }

  function loadRateLimitState() {
    const saved = loadJson(RATE_STATE_KEY, {});
    const pauseUntil = Number(saved?.pauseUntil || 0);
    if (!Number.isFinite(pauseUntil) || pauseUntil <= Date.now()) {
      try { localStorage.removeItem(RATE_STATE_KEY); } catch (_) {}
      return { pauseUntil: 0, consecutive429: 0, currentPath: '' };
    }
    return {
      pauseUntil,
      consecutive429: Math.max(0, Number(saved?.consecutive429 || 0)),
      currentPath: String(saved?.currentPath || ''),
    };
  }

  function saveRateLimitState() {
    saveJson(RATE_STATE_KEY, {
      pauseUntil: Number(state?.rateLimit?.pauseUntil || 0),
      consecutive429: Number(state?.rateLimit?.consecutive429 || 0),
      currentPath: String(state?.rateLimit?.currentPath || ''),
    });
  }

  function clearRateLimitState() {
    state.rateLimit.pauseUntil = 0;
    state.rateLimit.consecutive429 = 0;
    state.rateLimit.currentPath = '';
    try { localStorage.removeItem(RATE_STATE_KEY); } catch (_) {}
  }

  function isAutoSyncEnabled() {
    const dedicated = loadJson(AUTO_SYNC_KEY, null);
    if (typeof dedicated === 'boolean') return dedicated;
    return loadJson(SETTINGS_KEY, {})?.autoSync !== false;
  }

  function syncAutoControl() {
    state.settings.autoSync = isAutoSyncEnabled();
    const control = document.getElementById(`${APP_ID}-autosync`);
    if (control instanceof HTMLButtonElement) {
      const enabled = state.settings.autoSync;
      control.textContent = `自動バックアップ：${enabled ? 'ON' : 'OFF'}`;
      control.setAttribute('aria-pressed', String(enabled));
      control.title = enabled ? 'クリックで自動取得を停止' : 'クリックで自動取得を開始';
    }
  }

  function cancelScheduledAutoWork() {
    autoSyncGeneration++;
    if (autoSyncTimer) clearTimeout(autoSyncTimer);
    if (startupFullTextBootstrapTimer) clearTimeout(startupFullTextBootstrapTimer);
    autoSyncTimer = startupFullTextBootstrapTimer = 0;
  }

  function cancelAutomaticWorkIfDisabled() {
    syncAutoControl();
    if (!state.settings.autoSync) {
      cancelScheduledAutoWork();
      if (state.running && state.autoWork) stopScan();
    }
  }

  function scheduleAutoSync(delayMs = 1200, retryBusy = false) {
    if (!isAutoSyncEnabled() || autoSyncTimer) return;
    const generation = autoSyncGeneration;
    autoSyncTimer = window.setTimeout(async () => {
      autoSyncTimer = 0;
      if (generation !== autoSyncGeneration || !isAutoSyncEnabled()) return;
      try {
        const started = await startScan({ auto: true });
        // Only the tab where the user explicitly enabled automation waits for a
        // busy lock. Other startup tabs never queue a second automatic scan.
        if (started === false && retryBusy && navigator.locks && generation === autoSyncGeneration && isAutoSyncEnabled()) {
          scheduleAutoSync(5000, true);
        }
      } catch (err) {
        diagnosticLog('error', 'startup_bootstrap', { err });
      }
    }, delayMs);
  }

  async function reloadSharedScanState() {
    // Always reload under the exclusive scan lock. Another tab may have committed
    // a new snapshot while this tab was idle.
    await hydrateStatisticsState();
    const freshSettings = loadJson(SETTINGS_KEY, {});
    state.settings.includeProjects = freshSettings.includeProjects ?? DEFAULT_SETTINGS.includeProjects;
    state.settings.includeArchived = freshSettings.includeArchived ?? DEFAULT_SETTINGS.includeArchived;
    reloadUnavailableEntries();
    for (const source of ['project', 'archived']) {
      const key = BASELINE_RESET_PREFIX + source;
      const requested = loadJson(key, null);
      if (!requested) continue;
      if (source === 'project') state.sync.projectBaselines = {};
      else state.sync.archivedBaseline = false;
      if (await persistAll() && loadJson(key, null) === requested) localStorage.removeItem(key);
    }
  }

  function reloadUnavailableEntries() {
    const saved = loadJson(UNAVAILABLE_KEY, {});
    for (const key of Object.keys(unavailableEntries)) delete unavailableEntries[key];
    if (saved && typeof saved === 'object' && !Array.isArray(saved)) Object.assign(unavailableEntries, saved);
  }

  function refreshScanLock() {
    if (state.autoWork && !isAutoSyncEnabled()) state.cancelled = true;
    return Boolean(scanLockRelease) && !state.cancelled;
  }

  async function acquireScanLock() {
    if (!stateStorageReady) {
      setStatus('統計DBを利用できないため、取得処理を停止しました。');
      return false;
    }
    if (scanLockRelease || scanLockRequestPending) return false;
    if (!navigator.locks || typeof navigator.locks.request !== 'function') {
      setStatus('排他制御（Web Locks）が利用できないため取得を開始しません。');
      diagnosticLog('warn', 'scan_lock_unavailable', { note: 'Web Locksが利用できません。重複取得を防ぐため停止しました。' });
      return false;
    }
    // Older versions used a localStorage lease. Respect an existing live lease;
    // all tabs should be updated to this version for atomic exclusion.
    const oldLock = loadJson(SCAN_LOCK_KEY, null);
    if (oldLock?.owner && oldLock.owner !== INSTANCE_ID && Number(oldLock.expiresAt) > Date.now()) return false;
    scanLockRequestPending = true;
    try {
      return await new Promise(resolve => {
        navigator.locks.request(SCAN_LOCK_KEY, { mode: 'exclusive', ifAvailable: true }, async lock => {
          if (!lock) { resolve(false); return; }
          let unlock;
          const held = new Promise(done => { unlock = done; });
          scanLockRelease = unlock;
          try {
            await reloadSharedScanState();
            resolve(true);
          } catch (err) {
            releaseScanLock();
            diagnosticLog('error', 'scan_lock_reload', { err });
            resolve(false);
          }
          return held;
        }).catch(err => {
          diagnosticLog('error', 'scan_lock_request', { err });
          resolve(false);
        });
      });
    } finally {
      scanLockRequestPending = false;
    }
  }

  function releaseScanLock() {
    const release = scanLockRelease;
    scanLockRelease = null;
    if (release) release();
  }

  function saveSettings(...keys) {
    // Only save the settings edited in this tab. A stale tab changing sort order
    // must not overwrite another tab's sources, placement or automation flag.
    const latest = loadJson(SETTINGS_KEY, {});
    for (const key of keys) latest[key] = state.settings[key];
    state.settings.autoSync = isAutoSyncEnabled();
    latest.autoSync = state.settings.autoSync;
    if (keys.includes('fab')) saveFabLayout(state.settings.fab);
    saveJson(SETTINGS_KEY, latest);
  }

  async function saveIndex() {
    return await persistAll();
  }

  async function saveSyncState() {
    return await persistAll();
  }

  async function persistAll() {
    try {
      await commitStatisticsState();
      return true;
    } catch (err) {
      diagnosticLog('error', 'statistics_state_save', { err });
      console.error('[Chat Mass Sorter] Statistics snapshot save failed:', err);
      return false;
    }
  }

  function sleep(ms) {
    return new Promise(resolve => setTimeout(resolve, ms));
  }

  function fmtInt(n) {
    return new Intl.NumberFormat('ja-JP').format(Number(n || 0));
  }

  function fmtCompact(n) {
    n = Number(n || 0);
    if (n < 1000) return String(Math.round(n));
    if (n < 1_000_000) return `${(n / 1000).toFixed(n < 10_000 ? 1 : 0)}k`;
    return `${(n / 1_000_000).toFixed(n < 10_000_000 ? 1 : 0)}M`;
  }

  function fmtDate(v) {
    if (!v) return '—';
    let d;
    if (typeof v === 'number') d = new Date(v > 10_000_000_000 ? v : v * 1000);
    else d = new Date(v);
    if (Number.isNaN(d.getTime())) return '—';
    return new Intl.DateTimeFormat('ja-JP', {
      year: 'numeric', month: '2-digit', day: '2-digit'
    }).format(d);
  }


  function fmtIso(v) {
    const t = normalizeTime(v);
    if (!t) return '';
    const d = new Date(t);
    return Number.isNaN(d.getTime()) ? '' : d.toISOString();
  }

  function csvCell(value) {
    if (value == null) return '""';
    const s = String(value).replace(/\r\n/g, '\n').replace(/\r/g, '\n');
    return `"${s.replace(/"/g, '""')}"`;
  }

  function downloadTextFile(filename, text, mime = 'text/plain;charset=utf-8') {
    const blob = new Blob([text], { type: mime });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = filename;
    a.style.display = 'none';
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 30_000);
  }


  function downloadBlobParts(filename, parts, mime = 'application/octet-stream') {
    const blob = new Blob(parts, { type: mime });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = filename;
    a.style.display = 'none';
    document.body.appendChild(a);
    a.click();
    a.remove();
    // Large exports can take a moment before the browser has consumed the object
    // URL. Keep it alive longer than the tiny statistics CSV download.
    setTimeout(() => URL.revokeObjectURL(url), 30_000);
  }

  function downloadBlobFile(filename, blob) {
    if (!(blob instanceof Blob)) throw new Error('ダウンロード対象がBlobではありません。');
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = filename;
    a.style.display = 'none';
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 30_000);
  }

  function filenameStamp() {
    const now = new Date();
    return `${now.getFullYear()}${String(now.getMonth()+1).padStart(2,'0')}${String(now.getDate()).padStart(2,'0')}_${String(now.getHours()).padStart(2,'0')}${String(now.getMinutes()).padStart(2,'0')}${String(now.getSeconds()).padStart(2,'0')}`;
  }

  function idbRequest(req) {
    return new Promise((resolve, reject) => {
      req.onsuccess = () => resolve(req.result);
      req.onerror = () => reject(req.error || new Error('IndexedDB request failed'));
    });
  }

  function idbTransactionDone(tx) {
    return new Promise((resolve, reject) => {
      tx.oncomplete = () => resolve();
      tx.onabort = () => reject(tx.error || new Error('IndexedDB transaction aborted'));
      tx.onerror = () => reject(tx.error || new Error('IndexedDB transaction failed'));
    });
  }

  function openFullTextDb() {
    if (!('indexedDB' in window)) return Promise.reject(new Error('このブラウザではIndexedDBを利用できません。'));
    if (fullTextDbPromise) return fullTextDbPromise;

    fullTextDbPromise = new Promise((resolve, reject) => {
      const request = indexedDB.open(FULLTEXT_DB_NAME, FULLTEXT_DB_VERSION);
      request.onupgradeneeded = () => {
        const db = request.result;
        if (!db.objectStoreNames.contains('docs')) {
          const docs = db.createObjectStore('docs', { keyPath: 'key' });
          docs.createIndex('scope', 'scope', { unique: false });
          docs.createIndex('updateTime', 'updateTime', { unique: false });
        }
        if (!db.objectStoreNames.contains('meta')) {
          const meta = db.createObjectStore('meta', { keyPath: 'key' });
          meta.createIndex('scope', 'scope', { unique: false });
          meta.createIndex('updateTime', 'updateTime', { unique: false });
        }
        // v1.5.0: immutable snapshots of previously stored conversation bodies.
        // Automatic sync may update the current document, but the previous local
        // copy is first archived here so server-side edits/deletions never erase
        // the only copy we already had.
        if (!db.objectStoreNames.contains('history')) {
          const history = db.createObjectStore('history', { keyPath: 'historyKey' });
          history.createIndex('scope', 'scope', { unique: false });
          history.createIndex('conversationKey', 'conversationKey', { unique: false });
          history.createIndex('id', 'id', { unique: false });
        }
      };
      request.onsuccess = () => {
        const db = request.result;
        db.onversionchange = () => {
          db.close();
          fullTextDbPromise = null;
        };
        resolve(db);
      };
      request.onerror = () => {
        fullTextDbPromise = null;
        reject(request.error || new Error('全文検索データベースを開けませんでした。'));
      };
      request.onblocked = () => {
        console.warn('[Chat Mass Sorter] Full-text DB upgrade is blocked by another tab.');
        diagnosticLog('warn', 'indexeddb_blocked', { note: '別のタブがデータベースの更新を妨げています。' });
      };
    });
    return fullTextDbPromise;
  }

  function openAuxiliaryDb() {
    if (auxiliaryDbPromise) return auxiliaryDbPromise;
    auxiliaryDbPromise = new Promise((resolve, reject) => {
      const request = indexedDB.open(AUX_DB_NAME, 1);
      request.onupgradeneeded = () => {
        const db = request.result;
        if (!db.objectStoreNames.contains('records')) {
          const store = db.createObjectStore('records', { keyPath: 'key' });
          store.createIndex('scope', 'scope', { unique: false });
        }
      };
      request.onsuccess = () => {
        const db = request.result;
        db.onversionchange = () => { db.close(); auxiliaryDbPromise = null; };
        resolve(db);
      };
      request.onerror = () => { auxiliaryDbPromise = null; reject(request.error || new Error('追加メタデータDBを開けません。')); };
      request.onblocked = () => diagnosticLog('warn', 'aux_database_blocked', { note: '別タブが追加メタデータDBの更新を妨げています。' });
    });
    return auxiliaryDbPromise;
  }

  function optionalModelLabel(...values) {
    for (const val of values) {
      if (typeof val === 'string' && val.trim() && val.length <= 200) return val.trim();
    }
    return null;
  }

  function extractAuxiliaryConversation(conv, meta, scope) {
    // Only archive the user-visible recap content type. Do NOT save `thoughts`
    // or `reasoning`: those may be hidden/private internal process data.
    const records = [];
    const defaultModel = optionalModelLabel(conv?.default_model_slug, conv?.model_slug);
    for (const node of activeBranch(conv)) {
      const msg = node?.message;
      if (!msg) continue;
      const role = String(msg?.author?.role || '');
      const kind = String(msg?.content?.content_type || '').toLowerCase();
      const md = msg?.metadata || {};
      // Never archive hidden reasoning nodes, even for their model metadata.
      if (kind === 'thoughts' || kind === 'reasoning' || md.is_visually_hidden_from_conversation || md.is_hidden) continue;
      const id = String(msg?.id || node?.id || '');
      if (!id || (role !== 'assistant' && kind !== 'reasoning_recap')) continue;
      const explicitModel = role === 'assistant' ? optionalModelLabel(
        md.model_slug, md.model, md.request_model_slug, msg?.model_slug,
      ) : null;
      const model = explicitModel || (role === 'assistant' ? defaultModel : null);
      const recap = kind === 'reasoning_recap' && !md?.is_visually_hidden_from_conversation && !md?.is_hidden
        ? visibleTextFromContent(msg.content).slice(0, 200000) : '';
      // Missing metadata is not interpreted as a model change.
      if (!model && !recap) continue;
      records.push({ id, role, contentType: kind, createTime: normalizeTime(msg.create_time || node.create_time),
        ...(model ? { model, modelSource: explicitModel ? 'message' : 'conversation_default' } : {}),
        ...(recap ? { displayedReasoningRecap: recap } : {}) });
    }
    return {
      key: fullTextRecordKey(scope, meta.id), scope, id: String(meta.id),
      title: String(meta.title || conv?.title || ''),
      observedAt: Date.now(), defaultModel,
      messages: records,
      toolActivities: extractVisibleToolActivities(conv),
    };
  }

  // `reasoning_recap` often contains only a short display/status label. The
  // user-visible code interpreter panel is represented by *separate* `code`
  // and `execution_output` nodes in the active conversation branch.
  // Deliberately exclude hidden/internal thoughts, system prompts, generic
  // tool-call arguments and raw API objects. Preserve only readable text from
  // the two known user-displayable tool-activity content types.
  const VISIBLE_TOOL_ACTIVITY_LIMIT = 2500000;

  function extractVisibleToolText(content) {
    if (!content || typeof content !== 'object') return { text: '', source: '' };
    for (const field of ['text', 'result', 'code', 'output', 'content']) {
      if (typeof content[field] === 'string' && content[field].length) {
        return { text: content[field], source: `content.${field}` };
      }
    }
    const parts = Array.isArray(content.parts) ? content.parts : [];
    const texts = [];
    for (const part of parts) {
      if (typeof part === 'string') texts.push(part);
      else if (part && typeof part === 'object') {
        for (const name of ['text', 'content', 'result', 'output', 'code']) {
          if (typeof part[name] === 'string' && part[name]) { texts.push(part[name]); break; }
        }
      }
    }
    return { text: texts.join('\n'), source: texts.length ? 'content.parts' : '' };
  }

  function visibleToolActivityNode(node) {
    const msg = node?.message;
    if (!msg) return null;
    const md = msg.metadata || {};
    if (md.is_visually_hidden_from_conversation || md.is_hidden) return null;
    const role = String(msg.author?.role || '');
    const kind = String(msg.content?.content_type || '').toLowerCase();
    if (!((role === 'assistant' && kind === 'code') || (role === 'tool' && kind === 'execution_output'))) return null;
    const id = String(msg.id || node.id || '');
    if (!id || id.length > 300) return null;
    return { id, role, contentType: kind, name: String(msg.author?.name || '').slice(0, 120),
      recipient: String(msg.recipient || '').slice(0, 120),
      createTime: normalizeTime(msg.create_time || node.create_time),
      content: msg.content };
  }

  function extractVisibleToolActivities(conv) {
    const out = [];
    for (const node of activeBranch(conv)) {
      const item = visibleToolActivityNode(node);
      if (!item) continue;
      const result = extractVisibleToolText(item.content);
      if (!result.text) continue;
      out.push({ id: item.id, role: item.role, contentType: item.contentType,
        name: item.name, recipient: item.recipient, createTime: item.createTime,
        text: result.text.slice(0, VISIBLE_TOOL_ACTIVITY_LIMIT),
        originalLength: result.text.length,
        truncated: result.text.length > VISIBLE_TOOL_ACTIVITY_LIMIT,
        sourceField: result.source });
    }
    return out;
  }

  // Diagnostic includes no code, tool output, hidden reasoning or credentials.
  // A user-provided substring can be tested without placing its surrounding
  // content in the exported diagnostic report.
  function inspectVisibleToolActivities(conv, query = '') {
    const key = String(query || '').trim().slice(0, 200);
    const items = [];
    let codeNodes = 0, outputNodes = 0, populated = 0, characters = 0, matched = 0;
    const allTypes = Object.create(null);
    for (const node of activeBranch(conv)) {
      const msg = node?.message;
      if (!msg || msg.metadata?.is_visually_hidden_from_conversation || msg.metadata?.is_hidden) continue;
      const role = String(msg.author?.role || '');
      const kind = String(msg.content?.content_type || '').toLowerCase();
      if (role === 'assistant' || role === 'tool') {
        const label = `${role}/${kind}`;
        allTypes[label] = (allTypes[label] || 0) + 1;
      }
      const item = visibleToolActivityNode(node);
      if (!item) continue;
      if (item.contentType === 'code') codeNodes++; else outputNodes++;
      const result = extractVisibleToolText(item.content);
      if (result.text) populated++;
      characters += result.text.length;
      const hasKeyword = Boolean(key) && result.text.includes(key);
      if (hasKeyword) matched++;
      if (items.length < 40) items.push({ messageId: item.id, role: item.role,
        contentType: item.contentType, toolName: item.name || item.recipient || '',
        textChars: result.text.length, textSource: result.source,
        ...(key ? { matchesQuery: hasKeyword } : {}) });
    }
    return { codeNodes, outputNodes, populatedNodes: populated, totalCharacters: characters,
      querySupplied: Boolean(key), matchingNodes: matched, allVisibleAssistantToolTypes: allTypes,
      examples: items };
  }

  // Only summaries and tool-activity text *rendered in expanded user-visible panels*
  // are eligible. The hidden/internal `reasoning` and `thoughts` API nodes are
  // never considered. An older version remains available when a text changes.
  function sanitizeRenderedAnalysisPanel(raw) {
    if (!raw || typeof raw !== 'object') return null;
    const turnKey = String(raw.turnKey || '');
    if (!/^[\w-]{8,160}$/.test(turnKey)) return null;
    const panelIndex = Number(raw.panelIndex);
    if (!Number.isInteger(panelIndex) || panelIndex < 0 || panelIndex > 5000) return null;
    const kind = String(raw.kind || '');
    if (kind !== 'expanded-thinking-label' && kind !== 'expanded-activity') return null;
    const text = raw.text;
    if (typeof text !== 'string' || !text.trim() || text.length > 500000) return null;
    return {
      turnKey, panelIndex, kind, label: String(raw.label || '').slice(0, 150), text,
      characters: text.length, source: 'visible-expanded-dom',
      firstSeenAt: String(raw.firstSeenAt || raw.observedAt || new Date().toISOString()).slice(0, 60),
      lastSeenAt: String(raw.lastSeenAt || raw.observedAt || new Date().toISOString()).slice(0, 60),
    };
  }

  function renderedAnalysisPanelKey(panel) {
    // Label is deliberately excluded: timing/status labels may change on reload.
    return `${panel.turnKey}\u0000${panel.kind}\u0000${panel.panelIndex}`;
  }

  function mergeRenderedAnalysisPanels(previous, incoming) {
    const map = new Map();
    let storedCharacters = 0;
    const add = (raw, oldRecord) => {
      const clean = sanitizeRenderedAnalysisPanel(raw);
      if (!clean) return;
      const key = renderedAnalysisPanelKey(clean);
      const existing = map.get(key);
      if (!existing) {
        if (!oldRecord && (map.size >= ANALYSIS_CAPTURE_MAX_SECTIONS
          || storedCharacters + clean.text.length > ANALYSIS_CAPTURE_MAX_CHARS)) return;
        storedCharacters += clean.text.length;
        const versions = Array.isArray(raw.previousTexts) ? raw.previousTexts
          .filter(v => v && typeof v.text === 'string' && v.text && v.text !== clean.text)
          .map(v => ({ text: v.text.slice(0, 500000), observedAt: String(v.observedAt || '').slice(0,60) })) : [];
        map.set(key, { ...clean, ...(versions.length ? { previousTexts: versions } : {}) });
        return;
      }
      if (existing.text === clean.text) {
        if (clean.lastSeenAt > existing.lastSeenAt) existing.lastSeenAt = clean.lastSeenAt;
        return;
      }
      let versions = Array.isArray(existing.previousTexts) ? [...existing.previousTexts] : [];
      const olderText = existing.text.length >= clean.text.length ? clean.text : existing.text;
      if (!versions.some(v => v.text === olderText)) versions.push({ text: olderText, observedAt: new Date().toISOString() });
      const winner = existing.text.length >= clean.text.length ? existing : clean;
      if (!oldRecord && storedCharacters - existing.text.length + winner.text.length > ANALYSIS_CAPTURE_MAX_CHARS) return;
      storedCharacters += winner.text.length - existing.text.length;
      map.set(key, { ...winner,
        firstSeenAt: existing.firstSeenAt || clean.firstSeenAt,
        lastSeenAt: clean.lastSeenAt,
        previousTexts: versions,
      });
    };
    for (const item of Array.isArray(previous) ? previous : []) add(item, true);
    for (const item of Array.isArray(incoming) ? incoming : []) add(item, false);
    return [...map.values()];
  }

  async function mergeAuxiliaryRecord(incoming) {
    const db = await openAuxiliaryDb();
    // This is an append/merge operation. Do not replace a previously captured
    // model or recap merely because a later API response omitted it.
    const tx = db.transaction('records', 'readwrite');
    const store = tx.objectStore('records');
    const priorReq = store.get(incoming.key);
    priorReq.onsuccess = () => {
      const prior = priorReq.result;
      const previous = new Map((Array.isArray(prior?.messages) ? prior.messages : []).map(m => [m.id, m]));
      for (const msg of incoming.messages || []) {
        const old = previous.get(msg.id);
        const keepExplicit = old?.model && old?.modelSource === 'message' && msg.modelSource !== 'message';
        previous.set(msg.id, { ...old, ...msg,
          model: keepExplicit ? old.model : (msg.model || old?.model || undefined),
          modelSource: keepExplicit ? old.modelSource : (msg.model ? (msg.modelSource || 'imported') : old?.modelSource),
          displayedReasoningRecap: msg.displayedReasoningRecap || old?.displayedReasoningRecap || undefined });
      }
      const tools = new Map((Array.isArray(prior?.toolActivities) ? prior.toolActivities : [])
        .filter(item => item && typeof item.id === 'string').map(item => [item.id, item]));
      for (const item of Array.isArray(incoming.toolActivities) ? incoming.toolActivities : []) {
        if (!item || typeof item.id !== 'string') continue;
        const older = tools.get(item.id);
        // Do not discard a previously saved output when a later API response
        // contains a partial, empty or different representation of the node.
        if (older?.text && item.text && older.text !== item.text) {
          const versions = Array.isArray(older.previousTexts) ? older.previousTexts : [];
          tools.set(item.id, { ...older, ...item,
            previousTexts: [...versions, { text: older.text, observedAt: older.observedAt || prior?.observedAt || 0 }] });
        } else {
          tools.set(item.id, { ...older, ...item, text: item.text || older?.text || '' });
        }
      }
      store.put({ ...prior, ...incoming,
        title: incoming.title || prior?.title || '',
        defaultModel: incoming.defaultModel || prior?.defaultModel || null,
        messages: [...previous.values()],
        toolActivities: [...tools.values()],
        renderedAnalysis: mergeRenderedAnalysisPanels(prior?.renderedAnalysis, incoming.renderedAnalysis),
        titleHistory: mergeTitleHistory(prior?.titleHistory, prior?.title, incoming.titleHistory, incoming.title),
      });
    };
    await idbTransactionDone(tx);
  }

  async function getAuxiliaryRecords(scope) {
    const db = await openAuxiliaryDb();
    const tx = db.transaction('records', 'readonly');
    const done = idbTransactionDone(tx);
    const rows = await idbRequest(tx.objectStore('records').index('scope').getAll(IDBKeyRange.only(scope)));
    await done;
    return rows;
  }

  async function exportAuxiliaryMetadata() {
    try {
      const scope = await currentFullTextScope();
      const rows = await getAuxiliaryRecords(scope);
      if (!rows.length) { toast('追加メタデータはまだありません。今後の本文取得、または手動の全件再取得後に利用できます。', 'warn'); return; }
      const payload = { format: 'CGMS_AUX_METADATA', formatVersion: 1, appVersion: '1.6.5',
        exportedAt: new Date().toISOString(), scope, records: rows };
      downloadBlobFile(`chatgpt_mass_sorter_models_recaps_${filenameStamp()}.json`,
        new Blob([JSON.stringify(payload)], { type: 'application/json;charset=utf-8' }));
      toast(`モデル名・表示分析・コード/実行結果を${fmtInt(rows.length)}トーク分出力しました。`);
    } catch (err) {
      diagnosticLog('error', 'aux_export', { err });
      toast(`追加メタデータ出力に失敗しました：${err?.message || err}`, 'error');
    }
  }

  async function importAuxiliaryMetadata(file) {
    try {
      if (!file || file.size > 300 * 1024 * 1024) throw new Error('ファイルがありません、または300MBを超えています。');
      const incoming = JSON.parse(await file.text());
      if (incoming?.format !== 'CGMS_AUX_METADATA' || incoming?.formatVersion !== 1 || !Array.isArray(incoming.records)) {
        throw new Error('対応する追加メタデータJSONではありません。');
      }
      const scope = await currentFullTextScope();
      if (!confirm(`${incoming.records.length}件の追加メタデータを現在のアカウントへマージ復元します。既存の本文DBには触れません。続行しますか？`)) return;
      let merged = 0;
      for (const raw of incoming.records) {
        if (!raw || !isSafeConversationId(String(raw.id || '')) || !Array.isArray(raw.messages)) continue;
        const messages = raw.messages.filter(m => m && typeof m.id === 'string' && m.id.length <= 300)
          .slice(0, 20000).map(m => ({ id: m.id,
            role: m.role === 'assistant' ? 'assistant' : 'recap',
            contentType: String(m.contentType || '').slice(0, 80),
            createTime: Number(m.createTime || 0),
            ...(typeof m.model === 'string' ? { model: m.model.slice(0, 200), modelSource: String(m.modelSource || 'imported').slice(0, 80) } : {}),
            ...(typeof m.displayedReasoningRecap === 'string' ? { displayedReasoningRecap: m.displayedReasoningRecap.slice(0, 200000) } : {}) }));
        const toolActivities = (Array.isArray(raw.toolActivities) ? raw.toolActivities : [])
          .filter(item => item && typeof item.id === 'string' && item.id.length <= 300
            && ((item.role === 'assistant' && item.contentType === 'code')
              || (item.role === 'tool' && item.contentType === 'execution_output')))
          .slice(0, 20000).map(item => ({
            id: item.id, role: item.role, contentType: item.contentType,
            name: String(item.name || '').slice(0, 120), recipient: String(item.recipient || '').slice(0, 120),
            createTime: Number(item.createTime || 0), sourceField: String(item.sourceField || '').slice(0, 80),
            text: typeof item.text === 'string' ? item.text.slice(0, VISIBLE_TOOL_ACTIVITY_LIMIT) : '',
            originalLength: Number(item.originalLength || (item.text || '').length),
            truncated: Boolean(item.truncated || (typeof item.text === 'string' && item.text.length > VISIBLE_TOOL_ACTIVITY_LIMIT)),
            ...(Array.isArray(item.previousTexts) ? { previousTexts: item.previousTexts
              .filter(v => v && typeof v.text === 'string')
              .slice(0, 1000).map(v => ({ text: v.text.slice(0, VISIBLE_TOOL_ACTIVITY_LIMIT),
                observedAt: Number(v.observedAt || 0) })) } : {}),
          }));
        const renderedAnalysis = (Array.isArray(raw.renderedAnalysis) ? raw.renderedAnalysis : [])
          .slice(0, ANALYSIS_CAPTURE_MAX_SECTIONS).map(item => {
            const panel = sanitizeRenderedAnalysisPanel(item);
            if (!panel) return null;
            const previousTexts = Array.isArray(item.previousTexts) ? item.previousTexts
              .filter(v => v && typeof v.text === 'string' && v.text.length <= 500000)
              .map(v => ({ text: v.text, observedAt: String(v.observedAt || '').slice(0,60) })) : [];
            return { ...panel, ...(previousTexts.length ? { previousTexts } : {}) };
          }).filter(Boolean);
        await mergeAuxiliaryRecord({ key: fullTextRecordKey(scope, raw.id), scope, id: raw.id,
          title: String(raw.title || '').slice(0, 1000), defaultModel: optionalModelLabel(raw.defaultModel),
          observedAt: Date.now(), messages, toolActivities, renderedAnalysis,
          titleHistory: mergeTitleHistory(raw.titleHistory, raw.title) });
        merged++;
      }
      toast(`追加メタデータを${fmtInt(merged)}件マージ復元しました。`);
    } catch (err) {
      diagnosticLog('error', 'aux_import', { err });
      toast(`追加メタデータ復元に失敗しました：${err?.message || err}`, 'error');
    }
  }

  // Recap structure probe: only user-visible `reasoning_recap` content is
  // inspected. The report contains structural keys and string lengths, NEVER
  // string values, API bodies, tokens, hidden `thoughts` or `reasoning` nodes.
  function recapShape(value, depth = 0) {
    if (value === null) return { type: 'null' };
    if (typeof value === 'string') return { type: 'string', length: value.length, nonempty: Boolean(value.trim()) };
    if (typeof value !== 'object') return { type: typeof value };
    if (depth >= 5) return { type: Array.isArray(value) ? 'array' : 'object', truncated: true };
    if (Array.isArray(value)) {
      return { type: 'array', length: value.length, samples: value.slice(0, 3).map(v => recapShape(v, depth + 1)) };
    }
    const keys = Object.keys(value).slice(0, 25);
    const fields = Object.create(null);
    for (const key of keys) {
      // Exclude anything resembling raw/hidden reasoning or credentials,
      // even when it occurs under a supposedly displayable recap node.
      if (/^(?:thoughts?|raw_reasoning|internal_reasoning|hidden_reasoning|access_token|authorization|cookie|secret)$/i.test(key)) {
        fields[key] = { type: 'excluded' };
      } else {
        fields[key] = recapShape(value[key], depth + 1);
      }
    }
    return { type: 'object', keyCount: Object.keys(value).length, fields };
  }

  function recapStringPaths(value) {
    const paths = [];
    const seen = new WeakSet();
    function walk(v, path, depth) {
      if (paths.length >= 35 || depth > 6 || v == null) return;
      if (typeof v === 'string') {
        if (v.trim()) paths.push({ path, length: v.length });
        return;
      }
      if (typeof v !== 'object' || seen.has(v)) return;
      seen.add(v);
      if (Array.isArray(v)) {
        for (let i = 0; i < Math.min(v.length, 15); i++) walk(v[i], `${path}[${i}]`, depth + 1);
      } else {
        for (const key of Object.keys(v).slice(0, 35)) {
          if (/^(?:content_type|contentType|type|role|thoughts?|raw_reasoning|internal_reasoning|hidden_reasoning|access_token|authorization|cookie|secret)$/i.test(key)) continue;
          walk(v[key], `${path}.${key}`, depth + 1);
        }
      }
    }
    walk(value, 'content', 0);
    return paths;
  }

  function summarizeRecapResponse(conv, conversationId) {
    const mapping = conv?.mapping && typeof conv.mapping === 'object' ? conv.mapping : {};
    const branch = activeBranch(conv);
    const recapNode = node => String(node?.message?.content?.content_type || '').toLowerCase() === 'reasoning_recap';
    const allRecaps = Object.values(mapping).filter(recapNode);
    const branchRecaps = branch.filter(recapNode);
    const examples = [];
    let visible = 0;
    let hidden = 0;
    let extracted = 0;
    let otherStrings = 0;
    const shapeSignatures = new Map();
    for (const node of branchRecaps) {
      const msg = node.message;
      const md = msg?.metadata || {};
      if (md.is_visually_hidden_from_conversation || md.is_hidden) { hidden++; continue; }
      visible++;
      const chars = visibleTextFromContent(msg?.content).length;
      const textPaths = recapStringPaths(msg?.content);
      if (chars) extracted++;
      if (textPaths.some(x => x.length > 0)) otherStrings++;
      const shape = recapShape(msg?.content);
      const signature = JSON.stringify(shape);
      const sig = shapeSignatures.get(signature) || { count: 0, shape };
      sig.count++;
      shapeSignatures.set(signature, sig);
      if (examples.length < 12) examples.push({
        messageId: String(msg?.id || node?.id || '').slice(0, 100),
        recognizedExtractorChars: chars,
        nonemptyStringPaths: textPaths,
        contentShape: shape,
        // Metadata keys are useful when the recap lives outside content.
        // Do not record metadata values except lengths of display-labelled fields.
        metadataKeys: Object.keys(md).slice(0, 45),
        metadataDisplayFields: Object.keys(md).filter(k => /(?:summary|recap|display|preview)/i.test(k))
          .slice(0, 8).map(k => ({ key: k, shape: recapShape(md[k]) })),
      });
    }
    const report = {
      format: 'CGMS_RECAP_STRUCTURE_DIAGNOSTIC', formatVersion: 1, appVersion: '1.6.5',
      observedAt: new Date().toISOString(), conversationId,
      privacy: 'Schema and string lengths only. No recap text, hidden reasoning, auth headers or raw API response.',
      summary: {
        mappingNodes: Object.keys(mapping).length,
        activeBranchNodes: branch.length,
        recapNodesInMapping: allRecaps.length,
        recapNodesInActiveBranch: branchRecaps.length,
        visibleRecapNodesInBranch: visible,
        hiddenRecapNodesInBranch: hidden,
        existingExtractorNonempty: extracted,
        visibleRecapsWithAnyStringFields: otherStrings,
      },
      contentShapes: [...shapeSignatures.values()].slice(0, 20),
      recapExamples: examples,
    };
    return report;
  }

  function recapDiagnosticPreview(report) {
    const sum = report.summary;
    const lines = [
      `対象: ${report.conversationId}`,
      `思考要約: 全ノード${sum.recapNodesInMapping}件 / 現在のブランチ${sum.recapNodesInActiveBranch}件 / 表示対象${sum.visibleRecapNodesInBranch}件`,
      `既存抽出関数で本文あり: ${sum.existingExtractorNonempty}件`,
      `API構造に文字列候補あり: ${sum.visibleRecapsWithAnyStringFields}件`,
      '診断JSONには本文・非公開推論・認証情報を含めていません。',
      ...(report.toolActivity ? [
        `分析済み内のコード: ${report.toolActivity.codeNodes}件 / 実行結果: ${report.toolActivity.outputNodes}件 / テキスト取得: ${report.toolActivity.populatedNodes}件 / 合計${report.toolActivity.totalCharacters}文字`,
        ...(report.toolActivity.querySupplied ? [`指定キーワードを含むノード: ${report.toolActivity.matchingNodes}件`] : []),
        `この会話の表示コード・実行結果のDB保存: ${report.toolActivity.saved ? '成功' : '未保存（詳細は診断ログ）'}`,
        ...report.toolActivity.examples.slice(0, 6).map(item => `${item.role}/${item.contentType} ${item.textChars}字 (${item.textSource || '抽出不能'})${item.matchesQuery ? ' [指定文字列あり]' : ''}`),
      ] : []),
      '--- 思考要約ノードの例（格納場所と文字数だけ）---',
    ];
    for (const example of report.recapExamples.slice(0, 4)) {
      lines.push(`message ${example.messageId}: 抽出${example.recognizedExtractorChars}字`);
      lines.push(example.nonemptyStringPaths.length
        ? example.nonemptyStringPaths.map(x => `${x.path}: ${x.length}字`).join(' / ')
        : 'content内に文字列候補なし');
      lines.push('構造: ' + JSON.stringify(example.contentShape).slice(0, 1800));
    }
    return lines.join('\n');
  }

  function recapIdFromInput(raw) {
    const value = String(raw || '').trim();
    if (/^[a-f\d]{8}-[a-f\d]{4}-[a-f\d]{4}-[a-f\d]{4}-[a-f\d]{12}$/i.test(value)) return value;
    try {
      const url = new URL(value);
      if (!['https://chatgpt.com', 'https://chat.openai.com'].includes(url.origin)) return null;
      const match = url.pathname.match(/^\/(?:g\/[^/]+\/)?c\/([a-f\d-]{36})\/?$/i);
      return match && /^[a-f\d]{8}-[a-f\d]{4}-[a-f\d]{4}-[a-f\d]{4}-[a-f\d]{12}$/i.test(match[1]) ? match[1] : null;
    } catch (_) { return null; }
  }

  // Read candidates with a cursor instead of loading every auxiliary record
  // (the user's full archive may eventually contain thousands of chats).
  async function listRecapDiagnosticCandidates(scope) {
    const db = await openAuxiliaryDb();
    return new Promise((resolve, reject) => {
      const found = [];
      const tx = db.transaction('records', 'readonly');
      const request = tx.objectStore('records').index('scope').openCursor(IDBKeyRange.only(scope), 'prev');
      request.onsuccess = () => {
        const cursor = request.result;
        if (!cursor || found.length >= 30) { resolve(found); return; }
        const record = cursor.value;
        let recapCount = 0;
        for (const msg of (record?.messages || [])) {
          if (msg?.contentType === 'reasoning_recap') recapCount++;
        }
        if (recapCount && recapIdFromInput(record.id)) {
          found.push({ id: record.id, title: record.title || '', recapCount });
        }
        cursor.continue();
      };
      request.onerror = () => reject(request.error || new Error('候補一覧の読み取りに失敗しました。'));
      tx.onabort = () => reject(tx.error || new Error('候補一覧の取得が中断されました。'));
    });
  }

  // Show actual conversation titles in a visible selector. A <datalist> with
  // UUID values hides its option labels in some browsers, making selection opaque.
  async function populateRecapDiagnosticSuggestions() {
    const input = document.getElementById(`${APP_ID}-ft-recap-target`);
    const select = document.getElementById(`${APP_ID}-ft-recap-select`);
    const status = document.getElementById(`${APP_ID}-ft-recap-select-status`);
    if (!(input instanceof HTMLInputElement) || !(select instanceof HTMLSelectElement) || !(status instanceof HTMLElement)) return;
    const serial = ++recapCandidateRequestSerial;
    const initialInputValue = input.value;
    const setPlaceholder = text => {
      const option = document.createElement('option');
      option.value = '';
      option.textContent = text;
      select.replaceChildren(option);
    };
    setPlaceholder('候補を読み込み中…');
    select.disabled = true;
    status.textContent = '保存済みのモデル・思考要約DBから候補を探しています。';
    try {
      const scope = await currentFullTextScope();
      const suggested = await listRecapDiagnosticCandidates(scope);
      if (serial !== recapCandidateRequestSerial || !select.isConnected) return;
      setPlaceholder(suggested.length ? '候補を選択してください' : '保存済み候補がありません');
      for (const item of suggested) {
        const option = document.createElement('option');
        option.value = item.id;
        option.textContent = `${item.title || 'タイトル未取得'}（思考要約${item.recapCount}件） · ${item.id.slice(0, 8)}`;
        select.appendChild(option);
      }
      select.disabled = suggested.length === 0;
      if (suggested.length) {
        // Preserve a URL/ID typed while the async list was loading.
        const manuallyEdited = input.value !== initialInputValue;
        const inputId = recapIdFromInput(input.value);
        const currentPageId = currentPageConversationId();
        const requested = suggested.find(x => x.id === inputId)
          || (!manuallyEdited && !input.value.trim() && suggested.find(x => x.id === currentPageId))
          || (!manuallyEdited && !input.value.trim() ? suggested[0] : null);
        if (requested) {
          select.value = requested.id;
          if (!manuallyEdited) input.value = requested.id;
        }
        status.textContent = `候補${suggested.length}件。トーク名を選ぶと下の会話IDに反映します。候補以外はURL/IDを直接入力できます。`;
      } else {
        status.textContent = '現在の追加情報DBには思考要約付き候補がありません。会話URLまたはIDは手入力できます。';
        if (!input.value.trim()) input.value = currentPageConversationId() || '';
      }
    } catch (err) {
      if (serial !== recapCandidateRequestSerial || !select.isConnected) return;
      setPlaceholder('候補の読込に失敗しました');
      select.disabled = true;
      status.textContent = '候補を読み込めませんでした。会話URL/IDを直接入力するか、診断ログを確認してください。';
      diagnosticLog('warn', 'recap_diagnostic_candidates', { err });
      if (!input.value.trim()) input.value = currentPageConversationId() || '';
    }
  }

  // Scan ONLY the rendered chat's assistant-turn UI. Never inspect hidden
  // API `thoughts`/`reasoning`, user messages, or the Mass Sorter overlay.
  // Text of surrounding messages is never added to a diagnostic export.
  function visibleAssistantUi(element) {
    if (!(element instanceof Element) || element.closest(`#${APP_ID}-fulltext, #${APP_ID}-panel, #${APP_ID}-editor`)) return false;
    if (!element.isConnected || element.closest('[hidden], [inert], [aria-hidden="true"]')) return false;
    let current = element;
    while (current instanceof Element && current !== document.documentElement) {
      const style = getComputedStyle(current);
      if (style.display === 'none' || style.visibility === 'hidden' || style.visibility === 'collapse') return false;
      current = current.parentElement;
    }
    return true;
  }

  function assistantTurnOf(element) {
    if (!(element instanceof Element)) return null;
    const article = element.closest('[data-turn="assistant"], [data-message-author-role="assistant"]');
    if (!(article instanceof Element)) return null;
    // A nested label may be in a message; ensure it is not actually a user turn.
    if (article.closest('[data-turn="user"], [data-message-author-role="user"]')) return null;
    return article;
  }

  function analysisToggleLabel(text) {
    const label = String(text || '').replace(/\s+/g, ' ').trim().slice(0, 100);
    // ChatGPT can label the same expandable panel by state or by elapsed time.
    // Examples: "分析済み", "1m 1s 考えました", "45s 考えました", "2分3秒考えました".
    if (/^(?:分析済み|分析中|思考済み|思考中|思考しました|考え中|考えました|Thought for\b|Thinking\b|Thought for a few|Reasoned for\b|Reasoning\b|Show thinking\b|View thinking\b)/i.test(label)) return true;
    // Require actual time units plus a thinking-state suffix to avoid mistaking
    // ordinary buttons or message content for expandable analysis controls.
    return /^(?:\d+(?:[.,]\d+)?\s*(?:hours?|hrs?|minutes?|mins?|seconds?|secs?|h|m|s|時間|分|秒)\s*){1,4}(?:考えました|思考しました|分析しました|考え中|思考中|Thought\b(?:\s+for)?|Reasoned\b(?:\s+for)?|Thinking\b|Reasoning\b)(?:\s*[>›⌄∨▼])?$/i.test(label);
  }

  // ChatGPT has two distinct rendered turn layouts. The classic web client
  // uses data-turn / data-message-author-role; the desktop/Codex-style client
  // wraps a user+assistant exchange in data-talvt-turn-state and uses a
  // data-turn-disclosure-button. The latter MUST NOT be treated as an entire
  // assistant-only message when exporting selected text.
  function analysisControlLabel(widget) {
    let label = String(widget?.textContent || '').replace(/\s+/g, ' ').trim();
    if (!label && widget?.getAttribute) {
      const labelledBy = String(widget.getAttribute('aria-labelledby') || '').trim();
      if (labelledBy) {
        const labels = labelledBy.split(/\s+/).slice(0, 4)
          .map(id => document.getElementById(id)?.textContent || '');
        label = labels.join(' ').replace(/\s+/g, ' ').trim();
      }
      if (!label) label = String(widget.getAttribute('aria-label') || '').trim();
    }
    return label.slice(0, 150);
  }

  function analysisBodyForControl(widget) {
    if (!(widget instanceof Element)) return null;
    if (widget.matches('[data-turn-disclosure-button]')) {
      // In the desktop layout: <div class="flex flex-col">
      //    <div><button data-turn-disclosure-button ...></button></div>
      //    <div>...the expanded reasoning UI...</div>
      // </div>
      const column = widget.parentElement?.parentElement;
      return column?.children?.[1] instanceof Element ? column.children[1] : null;
    }
    const parent = widget.parentElement;
    if (parent instanceof Element && parent.classList.contains('group/activity-header')) {
      // Activity headers have an empty overlay button whose accessible name
      // comes from aria-labelledby; the sibling holds the code/tool display.
      return parent.nextElementSibling;
    }
    return null;
  }

  function visibleAnalysisRegionOf(element) {
    if (!(element instanceof Element) || !visibleAssistantUi(element)) return null;
    const desktopTurn = element.closest('[data-talvt-turn-state]');
    if (!(desktopTurn instanceof Element)) return null;
    const widgets = desktopTurn.querySelectorAll('[data-turn-disclosure-button], button[aria-labelledby]');
    for (const widget of widgets) {
      if (!analysisToggleLabel(analysisControlLabel(widget))) continue;
      if (widget.getAttribute('aria-expanded') !== 'true') continue;
      const body = analysisBodyForControl(widget);
      if (body instanceof Element && body.contains(element) && visibleAssistantUi(body)) {
        return { turn: desktopTurn, body };
      }
    }
    return null;
  }

  function inspectRenderedAnalysisPanel(targetId) {
    const currentId = currentPageConversationId();
    const data = {
      format: 'CGMS_RENDERED_ANALYSIS_DIAGNOSTIC', version: 2,
      observedAt: new Date().toISOString(), conversationId: currentId || null,
      targetMatched: Boolean(targetId && currentId === targetId),
      apiRecapShortValuesInMemory: recapShortApiValues.length,
      note: 'Rendered assistant analysis UI only; structural metadata and lengths, no text, no hidden reasoning.',
      turnsInspected: 0, toggleCandidates: 0, expandedToggles: 0,
      candidateBodies: 0, likelyLongBodies: 0, apiShortLabelMatches: 0,
      layout: 'unknown', examples: [],
    };
    if (!data.targetMatched) { data.warning = '診断対象の会話を現在のChatGPT画面で開いてください。'; return data; }
    let roots = Array.from(document.querySelectorAll('[data-turn="assistant"]'));
    if (!roots.length) roots = Array.from(document.querySelectorAll('[data-message-author-role="assistant"]'));
    if (roots.length) data.layout = 'classic';
    else {
      roots = Array.from(document.querySelectorAll('[data-talvt-turn-state]'));
      if (roots.length) data.layout = 'desktop-virtualized';
    }
    const seen = new Set();
    for (const turn of roots.slice(0, 600)) {
      if (!visibleAssistantUi(turn)) continue;
      data.turnsInspected++;
      // The desktop-style root also contains the user's question and final
      // answer, so restrict capture to recognized analysis controls/bodies.
      const toggles = turn.querySelectorAll('button, summary, [role="button"], .relative.my-1.min-h-6 > span');
      for (const toggle of toggles) {
        if (!visibleAssistantUi(toggle)) continue;
        if (!analysisToggleLabel(analysisControlLabel(toggle))) continue;
        const widget = toggle.closest('button, summary, [role="button"]') || toggle;
        if (seen.has(widget)) continue;
        seen.add(widget);
        data.toggleCandidates++;
        const parent = widget.parentElement;
        const container = widget.closest('.relative.my-1.min-h-6') || parent;
        const expanded = widget.getAttribute('aria-expanded') === 'true'
          || widget.closest('details')?.open === true
          || widget.getAttribute('data-state') === 'open'
          || container?.getAttribute('data-state') === 'open';
        if (expanded) data.expandedToggles++;
        const structuralBody = analysisBodyForControl(widget);
        const possible = data.layout === 'desktop-virtualized'
          ? [structuralBody]
          : [
              structuralBody,
              widget.nextElementSibling,
              container?.nextElementSibling,
              container?.parentElement?.nextElementSibling,
              container?.querySelector('[role="region"]'),
              container?.parentElement?.querySelector(':scope > [role="region"]'),
            ];
        const seenBody = new Set();
        const nearby = [];
        for (const body of possible) {
          if (!(body instanceof Element) || seenBody.has(body) || !expanded) continue;
          seenBody.add(body);
          if (!turn.contains(body) || !visibleAssistantUi(body)) continue;
          if (body.matches('[data-message-author-role], [data-turn]')) continue;
          if (body.querySelector('[data-message-author-role], [data-turn]')) continue;
          if (body.matches('.markdown.prose') || body.closest('[data-message-author-role="assistant"] .markdown.prose')) continue;
          const text = String(body instanceof HTMLElement ? body.innerText : body.textContent || '');
          if (!text.trim() || text.length > 200000) continue;
          nearby.push({
            tag: body.tagName.toLowerCase(), characters: text.trim().length,
            region: body.getAttribute('role') === 'region',
            matchesApiShortValue: recapShortApiValues.some(x => x && text.includes(x)),
          });
          if (nearby.length >= 4) break;
        }
        if (nearby.length) data.candidateBodies++;
        if (nearby.some(x => x.characters >= 100)) data.likelyLongBodies++;
        if (nearby.some(x => x.matchesApiShortValue)) data.apiShortLabelMatches++;
        if (data.examples.length < 30) data.examples.push({
          turnId: String(turn.getAttribute('data-turn-id')
            || turn.closest('[data-content-search-turn-key]')?.getAttribute('data-content-search-turn-key') || '').slice(0, 100),
          toggleTag: widget.tagName.toLowerCase(),
          // A label may be an aria-labelledby reference; do not put text in the report.
          toggleChars: analysisControlLabel(widget).length,
          ariaExpanded: widget.getAttribute('aria-expanded'),
          expanded, nearby,
        });
      }
    }
    if (!roots.length) data.warning = 'ChatGPTの会話ターンDOMが見つかりませんでした。ページの読み込み・仮想化表示を確認してください。';
    else if (!data.toggleCandidates) data.warning = '分析ラベルを検出できませんでした。対象トークを開いて「分析済み」または「○m ○s 考えました」を展開し、再実行してください。';
    else if (!data.expandedToggles) data.warning = '展開済みの状態を確認できません。画面上の「分析済み／考えました」を一度開いてから再実行してください。';
    return data;
  }

  // Opt-in, bounded, memory-only collection of rendered analysis summaries.
  // A virtualized chat displays only a fraction of its turns at any instant.
  // The user starts/stops collection; visible opened sections encountered as
  // they scroll are deduplicated. No DB or network writes, and no hidden thoughts.
  let analysisCaptureSession = null;
  let analysisCaptureObserver = null;
  let analysisCaptureTimer = 0;
  const ANALYSIS_CAPTURE_MAX_SECTIONS = 1500;
  const ANALYSIS_CAPTURE_MAX_CHARS = 8000000;

  function renderedAnalysisNow() {
    let turns = Array.from(document.querySelectorAll('[data-turn="assistant"]'));
    if (!turns.length) turns = Array.from(document.querySelectorAll('[data-message-author-role="assistant"]'));
    if (!turns.length) turns = Array.from(document.querySelectorAll('[data-talvt-turn-state]'));
    const capture = [];
    const seen = new Set();
    const report = { mountedTurns: 0, recognizedLabels: 0, expandedLabels: 0, candidateSections: 0 };
    for (const turn of turns.slice(0, 600)) {
      if (!visibleAssistantUi(turn)) continue;
      report.mountedTurns++;
      const controls = turn.querySelectorAll('[data-turn-disclosure-button], button[aria-labelledby], button[aria-expanded], summary[aria-expanded]');
      let panelIndex = 0;
      for (const widget of controls) {
        if (!visibleAssistantUi(widget) || seen.has(widget)) continue;
        seen.add(widget);
        const label = analysisControlLabel(widget);
        if (!analysisToggleLabel(label)) continue;
        const ordinal = panelIndex++;
        report.recognizedLabels++;
        if (widget.getAttribute('aria-expanded') !== 'true') continue;
        report.expandedLabels++;
        const body = analysisBodyForControl(widget);
        if (!(body instanceof Element) || !turn.contains(body) || !visibleAssistantUi(body)) continue;
        // Critical: only the known panel's own body, not a generic turn or
        // ancestor containing the user prompt or the final assistant response.
        if (body.matches('[data-message-author-role], [data-turn]') || body.querySelector('[data-message-author-role], [data-turn]')) continue;
        const text = String(body instanceof HTMLElement ? body.innerText : body.textContent || '');
        if (!text.trim() || text.length > 500000) continue;
        report.candidateSections++;
        const turnKey = String(turn.getAttribute('data-turn-id') || turn.closest('[data-content-search-turn-key]')?.getAttribute('data-content-search-turn-key') || '');
        capture.push({ body, record: {
          turnKey,
          panelIndex: ordinal,
          label,
          kind: widget.hasAttribute('data-turn-disclosure-button') ? 'expanded-thinking-label' : 'expanded-activity',
          characters: text.length,
          text,
        }});
      }
    }
    // If the parent reasoning panel holds subsidiary activity panels, keep
    // the parent only. Independent sibling panels are kept independently.
    const sections = capture.filter(item => !capture.some(other => other !== item && other.body.contains(item.body)))
      .map(item => item.record);
    return { sections, report };
  }

  // v1.6.4: Passive, persistent archive. It archives ONLY panels already
  // expanded on the currently opened conversation; no API detail fetch, no
  // forced opening of collapsed panels, no full-history recrawl.
  let autoAnalysisObserver = null;
  let autoAnalysisScanTimer = 0;
  let autoAnalysisFlushTimer = 0;
  let autoAnalysisWriting = false;
  const autoAnalysisQueue = new Map(); // conversation id => Map(panel key => panel)
  const autoAnalysisSeen = new Map(); // page-local cache of already queued panel text
  let autoAnalysisInFlight = null;
  let autoAnalysisLastResult = '';
  let autoAnalysisSavedCount = 0;
  const AUTO_ANALYSIS_QUEUE_LIMIT = 2500;

  function autoAnalysisArchiveEnabled() {
    try { return localStorage.getItem(AUTO_ANALYSIS_ARCHIVE_KEY) !== 'false'; }
    catch (_) { return true; }
  }

  function autoAnalysisArchiveStatus(text) {
    autoAnalysisLastResult = text;
    const node = document.getElementById(`${APP_ID}-ft-recap-auto-status`);
    if (node) {
      const label = `${autoAnalysisArchiveEnabled() ? '自動保存ON' : '自動保存OFF'}。${text || '展開された表示内容だけを保存します。未表示の内容は対象外です。'}`;
      if (node.textContent !== label) node.textContent = label;
    }
  }

  async function writeRenderedAnalysisToAuxDb(conversationId, sections) {
    if (!isSafeConversationId(conversationId)) throw new Error('無効な会話IDです。');
    const safe = (sections || []).map(sanitizeRenderedAnalysisPanel).filter(Boolean);
    if (!safe.length) return 0;
    const scope = await currentFullTextScope();
    const db = await openAuxiliaryDb();
    const tx = db.transaction('records', 'readwrite');
    const store = tx.objectStore('records');
    const key = fullTextRecordKey(scope, conversationId);
    const get = store.get(key);
    let appended = 0;
    let refused = 0;
    get.onsuccess = () => {
      const old = get.result;
      const before = Array.isArray(old?.renderedAnalysis) ? old.renderedAnalysis : [];
      const after = mergeRenderedAnalysisPanels(before, safe);
      appended = after.length - before.length;
      const savedKeys = new Set(after.map(renderedAnalysisPanelKey));
      refused = safe.filter(item => !savedKeys.has(renderedAnalysisPanelKey(item))).length;
      // No other stored metadata field is removed or rewritten. A concurrent
      // metadata sync shares this same IDB store transaction lock.
      const title = old?.title || state.metadata.find(m => m?.id === conversationId)?.title
        || (currentPageConversationId() === conversationId ? document.title : '') || '';
      store.put({ ...(old || {}), key, scope, id: conversationId,
        title, observedAt: old?.observedAt || Date.now(),
        messages: Array.isArray(old?.messages) ? old.messages : [],
        toolActivities: Array.isArray(old?.toolActivities) ? old.toolActivities : [],
        renderedAnalysis: after,
      });
    };
    await idbTransactionDone(tx);
    if (refused) {
      diagnosticLog('warn', 'rendered_analysis_archive_limit', { note: `1トークの保存上限のため${refused}件を記録できませんでした。` });
      autoAnalysisArchiveStatus(`保存上限に達しました。今回の${refused}件は未保存です。既存情報は維持しています。`);
    }
    return appended;
  }

  function scanAndQueueAutoAnalysis() {
    if (!autoAnalysisObserver || !autoAnalysisArchiveEnabled()) return;
    const id = currentPageConversationId();
    if (!id) return;
    const { sections } = renderedAnalysisNow();
    if (!sections.length) return;
    let batch = autoAnalysisQueue.get(id);
    if (!autoAnalysisSeen.has(id)) autoAnalysisSeen.set(id, new Map());
    const seen = autoAnalysisSeen.get(id);
    // Keep the cache bounded across many visited conversations.
    if (autoAnalysisSeen.size > 100) autoAnalysisSeen.delete(autoAnalysisSeen.keys().next().value);
    for (const section of sections) {
      const clean = sanitizeRenderedAnalysisPanel(section);
      if (!clean) continue;
      const key = renderedAnalysisPanelKey(clean);
      const prior = batch?.get(key);
      if (prior?.text === clean.text) continue;
      const seenText = seen.get(key);
      if (seenText === clean.text) continue;
      if (!prior && (batch?.size || 0) >= AUTO_ANALYSIS_QUEUE_LIMIT) {
        autoAnalysisArchiveStatus('1トークの保留上限に達しました。保存状況を確認してください。'); break;
      }
      if (!batch) { batch = new Map(); autoAnalysisQueue.set(id, batch); }
      batch.set(key, clean);
      if (seen.size >= AUTO_ANALYSIS_QUEUE_LIMIT && !seen.has(key)) seen.delete(seen.keys().next().value);
      seen.set(key, clean.text);
    }
    if (batch?.size && !autoAnalysisFlushTimer) {
      autoAnalysisFlushTimer = setTimeout(() => {
        autoAnalysisFlushTimer = 0;
        void flushAutoAnalysisQueue();
      }, 450);
    }
  }

  async function flushAutoAnalysisQueue() {
    if (autoAnalysisWriting) return autoAnalysisInFlight;
    if (!autoAnalysisQueue.size) return;
    if (!autoAnalysisArchiveEnabled()) { autoAnalysisQueue.clear(); return; }
    autoAnalysisWriting = true;
    autoAnalysisInFlight = (async () => {
      while (autoAnalysisQueue.size && autoAnalysisArchiveEnabled()) {
        const [id, batch] = autoAnalysisQueue.entries().next().value;
        autoAnalysisQueue.delete(id);
        try {
          const appended = await writeRenderedAnalysisToAuxDb(id, [...batch.values()]);
          autoAnalysisSavedCount += appended;
          autoAnalysisArchiveStatus(`このページの新規保存${autoAnalysisSavedCount}件。保存先：追加メタデータDB。`);
        } catch (err) {
          // No silent loss on a transient DB error. Keep this batch queued for
          // the next explicit/manual scan; avoid a tight background retry loop.
          if (!autoAnalysisQueue.has(id)) autoAnalysisQueue.set(id, batch);
          else for (const [key, item] of batch) if (!autoAnalysisQueue.get(id).has(key)) autoAnalysisQueue.get(id).set(key, item);
          autoAnalysisArchiveStatus(`保存エラー：${String(err?.message || err).slice(0, 130)}。診断ログを確認してください。`);
          diagnosticLog('error', 'auto_rendered_analysis_archive', { err });
          break;
        }
      }
    })();
    try { await autoAnalysisInFlight; }
    finally { autoAnalysisWriting = false; autoAnalysisInFlight = null; }
  }

  function scheduleAutoAnalysisScan(delay = 120) {
    if (!autoAnalysisObserver || !autoAnalysisArchiveEnabled() || autoAnalysisScanTimer) return;
    autoAnalysisScanTimer = setTimeout(() => {
      autoAnalysisScanTimer = 0;
      scanAndQueueAutoAnalysis();
    }, delay);
  }

  function startAutoAnalysisArchive() {
    if (!autoAnalysisArchiveEnabled() || autoAnalysisObserver || !document.body) return;
    autoAnalysisObserver = new MutationObserver(() => scheduleAutoAnalysisScan(120));
    autoAnalysisObserver.observe(document.body, { childList: true, subtree: true,
      attributes: true, attributeFilter: ['aria-expanded', 'data-state', 'hidden', 'aria-hidden'] });
    scheduleAutoAnalysisScan(150);
    autoAnalysisArchiveStatus(autoAnalysisLastResult || '展開済みの分析欄を検出すると、追加メタデータDBへ自動保存します。');
  }

  function stopAutoAnalysisArchive() {
    if (autoAnalysisObserver) { autoAnalysisObserver.disconnect(); autoAnalysisObserver = null; }
    if (autoAnalysisScanTimer) { clearTimeout(autoAnalysisScanTimer); autoAnalysisScanTimer = 0; }
    if (autoAnalysisFlushTimer) { clearTimeout(autoAnalysisFlushTimer); autoAnalysisFlushTimer = 0; }
    autoAnalysisQueue.clear();
    autoAnalysisSeen.clear();
    autoAnalysisArchiveStatus('無効です。既に保存したデータは削除しません。');
  }

  function switchAutoAnalysisArchive(checked) {
    try { localStorage.setItem(AUTO_ANALYSIS_ARCHIVE_KEY, checked ? 'true' : 'false'); }
    catch (err) { diagnosticLog('warn', 'auto_analysis_setting', { err }); }
    if (checked) startAutoAnalysisArchive();
    else stopAutoAnalysisArchive();
  }

  async function exportSavedRenderedAnalysisForCurrentChat() {
    try {
      if (autoAnalysisObserver) scanAndQueueAutoAnalysis();
      await flushAutoAnalysisQueue();
      const id = currentPageConversationId();
      if (!id) return toast('まず対象トークを開いてください。', 'warn');
      const scope = await currentFullTextScope();
      const db = await openAuxiliaryDb();
      const tx = db.transaction('records', 'readonly');
      const done = idbTransactionDone(tx);
      const row = await idbRequest(tx.objectStore('records').get(fullTextRecordKey(scope, id)));
      await done;
      const panels = Array.isArray(row?.renderedAnalysis) ? row.renderedAnalysis : [];
      if (!panels.length) return toast('このトークの表示分析はまだDBに保存されていません。分析欄を展開してください。', 'warn');
      const payload = { format: 'CGMS_SAVED_RENDERED_ANALYSIS', formatVersion: 1,
        appVersion: '1.6.5', exportedAt: new Date().toISOString(),
        conversationId: id, scope, title: row.title || '', sectionCount: panels.length,
        note: 'Persisted user-visible expanded analysis panels. Completeness cannot be inferred for virtualized conversations; never includes hidden internal reasoning.',
        sections: panels };
      downloadBlobFile(`chatgpt_mass_sorter_saved_analysis_${id.slice(0, 8)}_${filenameStamp()}.json`,
        new Blob([JSON.stringify(payload, null, 2)], { type: 'application/json;charset=utf-8' }));
      toast(`この会話の保存済み分析${fmtInt(panels.length)}件を出力しました。`);
    } catch (err) {
      diagnosticLog('error', 'saved_rendered_analysis_export', { err });
      toast(`保存済み分析の出力に失敗しました：${err?.message || err}`, 'error');
    }
  }

  async function importRenderedAnalysisCollection(file) {
    try {
      if (!file || file.size > 30 * 1024 * 1024) throw new Error('ファイルがありません、または30MBを超えています。');
      const source = JSON.parse(await file.text());
      if (!['CGMS_RENDERED_ANALYSIS_COLLECTION','CGMS_RENDERED_ANALYSIS_SNAPSHOT','CGMS_SAVED_RENDERED_ANALYSIS'].includes(source?.format)
        || !isSafeConversationId(String(source?.conversationId || '')) || !Array.isArray(source?.sections)) {
        throw new Error('対応する分析表示JSONではありません。');
      }
      const sections = source.sections.slice(0, ANALYSIS_CAPTURE_MAX_SECTIONS)
        .map(sanitizeRenderedAnalysisPanel).filter(Boolean);
      if (!sections.length) throw new Error('有効な表示分析欄がありません。');
      if (!confirm(`会話ID ${source.conversationId} の表示分析${sections.length}件を現在のアカウントの追加メタデータDBへマージします。既存データは削除しません。続行しますか？`)) return;
      const added = await writeRenderedAnalysisToAuxDb(source.conversationId, sections);
      autoAnalysisArchiveStatus(`手動取込：${sections.length}件（新規${added}件）。以前の保存済みデータは保持しました。`);
      toast(`分析表示${sections.length}件を保存しました（新規${added}件、残りは既存と統合）。`);
    } catch (err) {
      diagnosticLog('error', 'rendered_analysis_import', { err });
      toast(`分析表示JSONの取込に失敗しました：${err?.message || err}`, 'error');
    }
  }

  function updateRenderedAnalysisCaptureStatus() {
    const status = document.getElementById(`${APP_ID}-ft-recap-collect-status`);
    const toggle = document.getElementById(`${APP_ID}-ft-recap-collect-toggle`);
    const session = analysisCaptureSession;
    const active = Boolean(analysisCaptureObserver);
    if (toggle instanceof HTMLButtonElement) { const label = active ? '■ 収集停止' : '▶ 表示収集開始'; if (toggle.textContent !== label) toggle.textContent = label; }
    if (status) {
      const label = !session ? '収集未開始。開始後は、対象トークをスクロールして分析欄を開いてください。'
        : `${active ? '収集中' : '停止中'}／蓄積${session.sections.size}件・${fmtInt(session.totalCharacters)}文字${session.capped ? '（上限到達）' : ''}／直近の画面：ターン${session.lastReport.mountedTurns}件、分析ラベル${session.lastReport.recognizedLabels}件、展開${session.lastReport.expandedLabels}件。画面に未表示の部分は取得できません。`;
      if (status.textContent !== label) status.textContent = label;
    }
  }

  function stopRenderedAnalysisCapture(announce = true) {
    if (analysisCaptureTimer) { clearTimeout(analysisCaptureTimer); analysisCaptureTimer = 0; }
    if (analysisCaptureObserver) { analysisCaptureObserver.disconnect(); analysisCaptureObserver = null; }
    updateRenderedAnalysisCaptureStatus();
    if (announce) toast('表示収集を停止しました。蓄積内容はこのページを再読み込みするまでメモリに残ります。');
  }

  function ingestRenderedAnalysisNow() {
    const session = analysisCaptureSession;
    if (!session) return;
    if (currentPageConversationId() !== session.conversationId) {
      stopRenderedAnalysisCapture(false);
      toast('別の会話に移動したため、表示収集を停止しました。蓄積内容はまだ出力できます。', 'warn');
      return;
    }
    const { sections, report } = renderedAnalysisNow();
    session.lastReport = report;
    for (const section of sections) {
      // User content is not part of the key. The same DOM panel can be
      // remounted as the user scrolls; index disambiguates sibling controls.
      const key = `${section.turnKey}\u0000${section.kind}\u0000${section.panelIndex}\u0000${section.label}`;
      const prev = session.sections.get(key);
      if (prev?.text === section.text || (prev && prev.characters >= section.characters)) continue;
      if (!prev && session.sections.size >= ANALYSIS_CAPTURE_MAX_SECTIONS) { session.capped = true; break; }
      const revisedTotal = session.totalCharacters - (prev?.characters || 0) + section.characters;
      if (revisedTotal > ANALYSIS_CAPTURE_MAX_CHARS) { session.capped = true; break; }
      session.sections.set(key, section);
      session.totalCharacters = revisedTotal;
    }
    session.passes++;
    updateRenderedAnalysisCaptureStatus();
  }

  function scheduleRenderedAnalysisCapture() {
    if (!analysisCaptureObserver || analysisCaptureTimer) return;
    analysisCaptureTimer = setTimeout(() => {
      analysisCaptureTimer = 0;
      if (analysisCaptureObserver) ingestRenderedAnalysisNow();
    }, 180);
  }

  function toggleRenderedAnalysisCapture() {
    if (analysisCaptureObserver) { ingestRenderedAnalysisNow(); stopRenderedAnalysisCapture(); return; }
    const targetInput = document.getElementById(`${APP_ID}-ft-recap-target`);
    const id = recapIdFromInput(targetInput instanceof HTMLInputElement ? targetInput.value : '');
    if (!id || currentPageConversationId() !== id) {
      toast('対象のトークを開き、診断候補の会話IDを一致させてください。', 'warn'); return;
    }
    if (analysisCaptureSession && analysisCaptureSession.conversationId !== id) {
      // Prevent unrelated conversations from sharing an export buffer.
      // The old collection remains until explicitly exported/reset.
      toast('前の会話の収集内容が残っています。先に累積JSONを出力してから「収集リセット」を押してください。', 'warn'); return;
    }
    if (!analysisCaptureSession) analysisCaptureSession = {
      conversationId: id, startedAt: new Date().toISOString(), sections: new Map(),
      passes: 0, totalCharacters: 0, capped: false,
      lastReport: { mountedTurns: 0, recognizedLabels: 0, expandedLabels: 0, candidateSections: 0 },
    };
    analysisCaptureObserver = new MutationObserver(scheduleRenderedAnalysisCapture);
    analysisCaptureObserver.observe(document.body, { subtree: true, childList: true, attributes: true,
      attributeFilter: ['aria-expanded', 'data-state', 'hidden', 'aria-hidden'] });
    // Initial scan and subsequent scans when ChatGPT mounts/unmounts turns.
    ingestRenderedAnalysisNow();
    toast('表示収集を開始しました。トークをスクロールして分析欄を開いてください。収集中の文字はメモリ内だけに保持します。');
  }

  function resetRenderedAnalysisCapture() {
    stopRenderedAnalysisCapture(false);
    analysisCaptureSession = null;
    updateRenderedAnalysisCaptureStatus();
    toast('蓄積した表示分析データだけを破棄しました。既存DBには影響しません。');
  }

  // Single snapshot: preserve v1.6.2 behavior without affecting collection.
  function exportCurrentRenderedAnalysisSnapshot() {
    const targetInput = document.getElementById(`${APP_ID}-ft-recap-target`);
    const id = recapIdFromInput(targetInput instanceof HTMLInputElement ? targetInput.value : '');
    if (!id || currentPageConversationId() !== id) {
      toast('診断対象と現在開いている会話を一致させてください。', 'warn'); return;
    }
    const { sections, report } = renderedAnalysisNow();
    if (!sections.length) {
      toast('表示中の展開済み分析本文を検出できませんでした。ラベルを開いてから再実行してください。', 'warn'); return;
    }
    const payload = {
      format: 'CGMS_RENDERED_ANALYSIS_SNAPSHOT', formatVersion: 2,
      appVersion: '1.6.5', exportedAt: new Date().toISOString(),
      conversationId: id, sectionCount: sections.length, renderedAudit: report,
      note: 'Only analysis sections visibly expanded and currently mounted in the browser at export time. Not hidden reasoning or a full conversation export.',
      sections,
    };
    downloadBlobFile(`chatgpt_mass_sorter_visible_analysis_${id.slice(0, 8)}_${filenameStamp()}.json`,
      new Blob([JSON.stringify(payload, null, 2)], { type: 'application/json;charset=utf-8' }));
    toast(`表示中の分析 ${fmtInt(sections.length)}件・${fmtInt(sections.reduce((n, x) => n + x.characters, 0))}文字を保存しました。`);
  }

  function exportCollectedRenderedAnalysis() {
    if (analysisCaptureObserver) ingestRenderedAnalysisNow();
    const session = analysisCaptureSession;
    if (!session?.sections.size) {
      toast('まだ収集した分析本文がありません。「表示収集開始」後に展開してスクロールしてください。', 'warn'); return;
    }
    const sections = Array.from(session.sections.values());
    const payload = {
      format: 'CGMS_RENDERED_ANALYSIS_COLLECTION', formatVersion: 1,
      appVersion: '1.6.5', exportedAt: new Date().toISOString(),
      conversationId: session.conversationId, startedAt: session.startedAt,
      sectionCount: sections.length, totalCharacters: session.totalCharacters,
      passes: session.passes, capped: session.capped,
      mostRecentMountedAudit: session.lastReport,
      completeness: 'UNKNOWN: dynamic and virtualized ChatGPT DOM; counts describe captured panels, not the complete conversation.',
      note: 'Opt-in collection of rendered, expanded analysis only. No hidden reasoning or other conversation turns. Memory only until exported.',
      sections,
    };
    downloadBlobFile(`chatgpt_mass_sorter_analysis_collection_${session.conversationId.slice(0,8)}_${filenameStamp()}.json`,
      new Blob([JSON.stringify(payload, null, 2)], { type: 'application/json;charset=utf-8' }));
    toast(`累積した分析 ${fmtInt(sections.length)}件・${fmtInt(session.totalCharacters)}文字を書き出しました。`);
  }

  // A visible selection is made deliberately by the user; save ONLY the
  // selection text in memory, never automatically into the archive. This also
  // provides a fallback when ChatGPT changes its expansion-panel DOM layout.
  function rememberExplicitVisibleSelection() {
    const sel = window.getSelection?.();
    if (!sel || sel.isCollapsed) return;
    const text = String(sel.toString() || '');
    if (!text.trim() || text.length > 250000) return;
    const element = (sel.anchorNode?.nodeType === 1 ? sel.anchorNode : sel.anchorNode?.parentElement);
    const other = (sel.focusNode?.nodeType === 1 ? sel.focusNode : sel.focusNode?.parentElement);
    const aRegion = visibleAnalysisRegionOf(element);
    const bRegion = visibleAnalysisRegionOf(other);
    if (aRegion || bRegion) {
      // Explicit export of a desktop-style analysis subsection. Both ends
      // must stay in the SAME displayed body; never include user/final text.
      if (!aRegion || !bRegion || aRegion.body !== bRegion.body) return;
    } else {
      const selectionTurn = assistantTurnOf(element);
      // A selection spanning several turns may include user messages.
      if (!selectionTurn || assistantTurnOf(other) !== selectionTurn || !visibleAssistantUi(element) || !visibleAssistantUi(other)) return;
    }
    const id = currentPageConversationId();
    if (!id) return;
    recapLatestVisibleSelection = { conversationId: id, text, observedAt: new Date().toISOString() };
  }

  function compareCurrentRenderedAnalysis() {
    const report = recapDiagnosticReport;
    const targetInput = document.getElementById(`${APP_ID}-ft-recap-target`);
    const id = recapIdFromInput(targetInput instanceof HTMLInputElement ? targetInput.value : '');
    const output = document.getElementById(`${APP_ID}-ft-recap-output`);
    if (!id) { if (output) output.textContent = '先に候補トークを選択してください。'; return; }
    const dom = inspectRenderedAnalysisPanel(id);
    // No API calls, persistent writes or background collection.
    if (report && report.conversationId === id) report.renderedUi = dom;
    else recapDiagnosticReport = { format: 'CGMS_RECAP_UI_ONLY_DIAGNOSTIC', formatVersion: 1,
      appVersion: '1.6.5', conversationId: id, observedAt: dom.observedAt,
      renderedUi: dom };
    const lines = [
      `画面DOM照合: ${dom.targetMatched ? '対象会話を確認' : '対象会話が現在の画面と違います'}`,
      `assistantターン: ${dom.turnsInspected} / 分析ラベル: ${dom.toggleCandidates} / 展開状態: ${dom.expandedToggles}`,
      `近傍本文候補: ${dom.candidateBodies} / 100文字以上: ${dom.likelyLongBodies}`,
      `API側の短文が画面候補に含まれる: ${dom.apiShortLabelMatches}箇所`,
      dom.warning || '詳細は「診断JSON出力」で確認できます。文章本文は含みません。',
      ...(recapLatestVisibleSelection?.conversationId === id
        ? [`ユーザーが画面上で選択した文字: ${recapLatestVisibleSelection.text.length}文字（診断JSONには含みません）`]
        : ['表示文章そのものを確かめる場合は、対象会話の「分析済み」内でテキストを選択してください。']),
    ];
    if (output) output.textContent = [
      ...(report?.summary ? [recapDiagnosticPreview(report)] : []),
      '--- 画面DOM照合 ---', ...lines,
    ].join('\n');
    const exportButton = document.getElementById(`${APP_ID}-ft-recap-export`);
    if (exportButton instanceof HTMLButtonElement) exportButton.disabled = false;
  }

  // The optional selected excerpt is exported only on explicit click, never
  // placed into diagnostics or overwritten into the fulltext/auxiliary DB.
  function exportExplicitRenderedSelection() {
    const input = document.getElementById(`${APP_ID}-ft-recap-target`);
    const id = recapIdFromInput(input instanceof HTMLInputElement ? input.value : '');
    const chosen = recapLatestVisibleSelection;
    if (!id || !chosen || chosen.conversationId !== id || !chosen.text.trim()) {
      toast('対象会話を開き、「分析済み」の見えている文章をドラッグ選択してから実行してください。', 'warn'); return;
    }
    const payload = {
      format: 'CGMS_USER_SELECTED_VISIBLE_TEXT', formatVersion: 1,
      appVersion: '1.6.5', conversationId: id,
      selectedAt: chosen.observedAt, exportedAt: new Date().toISOString(),
      source: 'user-explicit-text-selection-from-rendered-assistant-turn',
      note: 'This is exactly the text selected by the user, NOT automatically extracted hidden reasoning.',
      text: chosen.text,
    };
    downloadBlobFile(`chatgpt_mass_sorter_selected_visible_${id.slice(0, 8)}_${filenameStamp()}.json`,
      new Blob([JSON.stringify(payload, null, 2)], { type: 'application/json;charset=utf-8' }));
    toast(`選択した${fmtInt(chosen.text.length)}文字を保存しました。`);
  }

  async function runRecapStructureDiagnostic() {
    const input = document.getElementById(`${APP_ID}-ft-recap-target`);
    const output = document.getElementById(`${APP_ID}-ft-recap-output`);
    const button = document.getElementById(`${APP_ID}-ft-recap-probe`);
    const exportButton = document.getElementById(`${APP_ID}-ft-recap-export`);
    if (!(input instanceof HTMLInputElement) || !(output instanceof HTMLElement) || !(button instanceof HTMLButtonElement)) return;
    if (recapDiagnosticRunning) return;
    const id = recapIdFromInput(input.value);
    if (!id) { output.textContent = '正しいChatGPT会話URL、またはUUID形式の会話IDを入力してください。'; return; }
    if (state.running || state.fullTextTransferRunning) {
      output.textContent = '同期・バックアップ中です。完了後に診断してください。'; return;
    }
    const persistentPause = loadRateLimitState();
    const pauseUntil = Math.max(Number(state.rateLimit?.pauseUntil || 0), Number(persistentPause?.pauseUntil || 0));
    if (pauseUntil > Date.now()) {
      output.textContent = `現在APIのレート制限待機中です。残り約${Math.ceil((pauseUntil - Date.now()) / 60000)}分後に診断してください。`;
      return;
    }
    recapDiagnosticRunning = true;
    recapDiagnosticReport = null;
    recapShortApiValues = [];
    recapActivitySaved = false;
    const activityExportButton = document.getElementById(`${APP_ID}-ft-recap-activity-export`);
    if (activityExportButton instanceof HTMLButtonElement) activityExportButton.disabled = true;
    button.disabled = true;
    if (exportButton instanceof HTMLButtonElement) exportButton.disabled = true;
    output.textContent = '対象トークを1回だけ読み取り、表示用思考要約の構造を確認しています…';
    let locked = false;
    let abortTimeout = 0;
    const abortController = new AbortController();
    try {
      locked = await acquireScanLock();
      if (!locked) throw new Error('別タブで取得中、または排他ロックが利用できません。');
      // Probe exactly once; a 429 is reported, never aggressively retried.
      await ensureAuthContext(false);
      abortTimeout = setTimeout(() => abortController.abort(), 30000);
      const response = await fetch(new URL(`/backend-api/conversation/${encodeURIComponent(id)}`, location.origin).href, {
        credentials: 'include', cache: 'no-store', method: 'GET', headers: authHeaders(), signal: abortController.signal,
      });
      if (!response.ok) {
        throw Object.assign(new Error(`会話本文APIがHTTP ${response.status}を返しました。診断用の再試行はしません。`), { httpStatus: response.status });
      }
      const conv = await response.json();
      recapShortApiValues = activeBranch(conv).filter(node => {
        const msg = node?.message;
        return msg?.content?.content_type === 'reasoning_recap'
          && !msg?.metadata?.is_hidden && !msg?.metadata?.is_visually_hidden_from_conversation;
      }).map(node => node.message?.content?.content)
        .filter(v => typeof v === 'string' && v.length > 0 && v.length <= 200);
      const report = summarizeRecapResponse(conv, id);
      const query = document.getElementById(`${APP_ID}-ft-tool-match`);
      report.toolActivity = inspectVisibleToolActivities(conv, query instanceof HTMLInputElement ? query.value : '');
      // Reuse the *same* GET response; do not query the API twice just to save
      // displayable code/output. This optional sidecar write must never modify
      // established full-text docs, index, statistics or title history.
      try {
        const scope = await currentFullTextScope();
        await mergeAuxiliaryRecord(extractAuxiliaryConversation(conv, { id,
          title: String(conv?.title || document.title || '名称未取得') }, scope));
        recapActivitySaved = true;
        report.toolActivity.saved = true;
      } catch (saveErr) {
        report.toolActivity.saved = false;
        diagnosticLog('warn', 'tool_activity_save', { meta: { id }, err: saveErr });
      }
      if (activityExportButton instanceof HTMLButtonElement) {
        activityExportButton.disabled = !recapActivitySaved || report.toolActivity.populatedNodes === 0;
      }
      recapDiagnosticReport = report;
      output.textContent = recapDiagnosticPreview(report);
      if (exportButton instanceof HTMLButtonElement) exportButton.disabled = false;
      diagnosticLog('info', 'recap_probe_complete', { meta: { id }, note: `表示対象${report.summary.visibleRecapNodesInBranch}件・抽出成功${report.summary.existingExtractorNonempty}件` });
    } catch (err) {
      output.textContent = `診断に失敗しました：${err?.message || err}`;
      diagnosticLog('warn', 'recap_probe_failed', { meta: { id }, err });
    } finally {
      if (abortTimeout) clearTimeout(abortTimeout);
      if (locked) releaseScanLock();
      recapDiagnosticRunning = false;
      button.disabled = false;
    }
  }

  function exportRecapStructureDiagnostic() {
    if (!recapDiagnosticReport) return toast('先に思考要約の構造診断を実行してください。', 'warn');
    const json = JSON.stringify(recapDiagnosticReport, null, 2);
    downloadBlobFile(`chatgpt_mass_sorter_recap_diagnostic_${filenameStamp()}.json`,
      new Blob([json], { type: 'application/json;charset=utf-8' }));
    toast('本文を含まない思考要約の構造診断JSONを出力しました。');
  }

  async function exportOneConversationToolActivity() {
    try {
      if (!recapDiagnosticReport || !recapActivitySaved) {
        toast('先に「この1件を診断・保存」を実行してください。', 'warn'); return;
      }
      const id = recapDiagnosticReport.conversationId;
      const scope = await currentFullTextScope();
      const db = await openAuxiliaryDb();
      const tx = db.transaction('records', 'readonly');
      const finished = idbTransactionDone(tx);
      const row = await idbRequest(tx.objectStore('records').get(fullTextRecordKey(scope, id)));
      await finished;
      const activities = Array.isArray(row?.toolActivities) ? row.toolActivities : [];
      if (!activities.length) { toast('表示コード・実行結果は見つかりませんでした。', 'warn'); return; }
      const payload = { format: 'CGMS_VISIBLE_TOOL_ACTIVITY', formatVersion: 1,
        appVersion: '1.6.5', exportedAt: new Date().toISOString(), conversationId: id,
        title: row?.title || '', scope,
        note: 'Visible assistant code and tool execution output only; no hidden reasoning.',
        activities };
      downloadBlobFile(`chatgpt_mass_sorter_visible_tools_${id.slice(0, 8)}_${filenameStamp()}.json`,
        new Blob([JSON.stringify(payload, null, 2)], { type: 'application/json;charset=utf-8' }));
      toast(`表示コード・実行結果を${fmtInt(activities.length)}ノード出力しました。`);
    } catch (err) {
      diagnosticLog('error', 'tool_activity_export', { err });
      toast('表示コード・実行結果の出力に失敗しました。診断ログを確認してください。', 'error');
    }
  }

  function fullTextRecordKey(scope, id) {
    return `${scope}\u0000${id}`;
  }

  async function currentFullTextScope() {
    await ensureAuthContext(false);
    const user = String(state.userScope || 'default-user');
    // The workspace cookie/account id matters: the same ChatGPT login can expose
    // different conversation sets in personal vs. team/workspace contexts.
    const workspace = String(state.accountId || getCookie('_account') || 'personal');
    const scope = `${user}::${workspace}`;
    state.fullTextLastScope = scope;
    return scope;
  }

  function mergeTitleHistory(existing, ...titles) {
    const out = [];
    const seen = new Set();
    const add = value => {
      if (Array.isArray(value)) {
        value.forEach(add);
        return;
      }
      const title = String(value ?? '').trim();
      if (!title || seen.has(title)) return;
      seen.add(title);
      out.push(title);
    };
    if (Array.isArray(existing)) existing.forEach(add);
    titles.forEach(add);
    return out;
  }

  function tinyStableHash(value) {
    const text = String(value ?? '');
    let h = 2166136261;
    for (let i = 0; i < text.length; i++) {
      h ^= text.charCodeAt(i);
      h = Math.imul(h, 16777619);
    }
    return (h >>> 0).toString(16).padStart(8, '0');
  }

  function storedBodyFingerprint(doc) {
    if (!doc) return '';
    return tinyStableHash(JSON.stringify(
      Array.isArray(doc.messages) ? doc.messages.map(m => [m?.id || '', m?.role || '', Number(m?.createTime || 0), m?.text || '']) : []
    ));
  }

  function storedDocumentFingerprint(doc) {
    if (!doc) return '';
    return tinyStableHash(JSON.stringify({
      versionKey: String(doc.versionKey || ''),
      title: String(doc.title || ''),
      url: String(doc.url || ''),
      source: String(doc.source || 'normal'),
      projectName: String(doc.projectName || ''),
      updateTime: Number(doc.updateTime || 0),
      body: storedBodyFingerprint(doc),
    }));
  }

  function sameStoredBody(a, b) {
    return Boolean(a && b) && storedBodyFingerprint(a) === storedBodyFingerprint(b);
  }

  function historySnapshotFromDocument(doc, reason = 'before_update') {
    const fingerprint = storedDocumentFingerprint(doc);
    return {
      historyKey: `${doc.key}\u0000${encodeURIComponent(String(doc.versionKey || doc.updateTime || 'unknown'))}\u0000${fingerprint}`,
      conversationKey: doc.key,
      scope: doc.scope,
      id: doc.id,
      title: doc.title,
      versionKey: doc.versionKey,
      updateTime: doc.updateTime,
      storedAt: doc.storedAt,
      archivedAt: Date.now(),
      archiveReason: reason,
      doc,
    };
  }

  async function getFullTextMetaRecord(scope, id) {
    const db = await openFullTextDb();
    const tx = db.transaction('meta', 'readonly');
    const done = idbTransactionDone(tx);
    const row = await idbRequest(tx.objectStore('meta').get(fullTextRecordKey(scope, id)));
    await done;
    return row || null;
  }

  async function putFullTextDocument(doc, { archiveReason = 'before_update' } = {}) {
    // Read first, then archive+replace in one write transaction. Existing data is
    // never deleted merely because the server has a newer version.
    const [existingDoc, existingMeta] = await Promise.all([
      getFullTextDocument(doc.scope, doc.id).catch(() => null),
      getFullTextMetaRecord(doc.scope, doc.id).catch(() => null),
    ]);
    const titleHistory = mergeTitleHistory(
      existingMeta?.titleHistory,
      existingMeta?.title,
      existingMeta?.latestObservedTitle,
      existingDoc?.title,
      doc.title,
    );

    const db = await openFullTextDb();
    const tx = db.transaction(['docs', 'meta', 'history'], 'readwrite');
    if (existingDoc && !sameStoredBody(existingDoc, doc)) {
      tx.objectStore('history').put(historySnapshotFromDocument(existingDoc, archiveReason));
    }
    tx.objectStore('docs').put(doc);
    tx.objectStore('meta').put({
      key: doc.key,
      scope: doc.scope,
      id: doc.id,
      title: doc.title,
      titleHistory,
      latestObservedTitle: doc.title,
      latestObservedUpdateTime: doc.updateTime,
      availability: 'available',
      lastAccessStatus: 200,
      lastObservedAt: Date.now(),
      indexPresent: true,
      orphanedAt: null,
      versionKey: doc.versionKey,
      updateTime: doc.updateTime,
      createTime: doc.createTime,
      source: doc.source,
      projectName: doc.projectName,
      url: doc.url,
      charCount: doc.charCount,
      messageCount: doc.messages.length,
      storedAt: doc.storedAt,
    });
    await idbTransactionDone(tx);
    return true;
  }

  async function recordObservedMetadata(meta, scope, { availability = null, httpStatus = 0 } = {}) {
    // Metadata observations must never overwrite the body/version that was last
    // successfully downloaded. They only append title/history and availability.
    const row = await getFullTextMetaRecord(scope, meta?.id || '');
    if (!row) return false;
    const observedTitle = String(meta?.title || row.latestObservedTitle || row.title || '無題のチャット');
    const db = await openFullTextDb();
    const tx = db.transaction('meta', 'readwrite');
    tx.objectStore('meta').put({
      ...row,
      titleHistory: mergeTitleHistory(row.titleHistory, row.title, row.latestObservedTitle, observedTitle),
      latestObservedTitle: observedTitle,
      latestObservedUpdateTime: normalizeTime(meta?.update_time) || row.latestObservedUpdateTime || row.updateTime || 0,
      ...(availability ? { availability } : {}),
      ...(httpStatus ? { lastAccessStatus: Number(httpStatus) } : {}),
      lastObservedAt: Date.now(),
    });
    await idbTransactionDone(tx);
    return true;
  }

  async function getFullTextMeta(scope) {
    const db = await openFullTextDb();
    const tx = db.transaction('meta', 'readonly');
    const done = idbTransactionDone(tx);
    const index = tx.objectStore('meta').index('scope');
    const rows = await idbRequest(index.getAll(IDBKeyRange.only(scope)));
    await done;
    return Array.isArray(rows) ? rows : [];
  }

  async function getFullTextMetaMap(scope) {
    const rows = await getFullTextMeta(scope);
    return new Map(rows.map(row => [row.id, row]));
  }

  async function reconcileStoredMetadataFromIndex(scope, metadata) {
    const expected = new Map((Array.isArray(metadata) ? metadata : []).filter(x => x?.id).map(x => [x.id, x]));
    const rows = await getFullTextMeta(scope);
    if (!rows.length) return 0;
    const db = await openFullTextDb();
    const tx = db.transaction('meta', 'readwrite');
    const store = tx.objectStore('meta');
    let changed = 0;
    const now = Date.now();
    for (const row of rows) {
      const current = expected.get(row.id);
      if (!current) continue;
      const observedTitle = String(current.title || row.latestObservedTitle || row.title || '無題のチャット');
      const titleHistory = mergeTitleHistory(row.titleHistory, row.title, row.latestObservedTitle, observedTitle);
      const nextObservedUpdate = normalizeTime(current.update_time) || row.latestObservedUpdateTime || row.updateTime || 0;
      const needsWrite = JSON.stringify(titleHistory) !== JSON.stringify(Array.isArray(row.titleHistory) ? row.titleHistory : []) ||
        String(row.latestObservedTitle || '') !== observedTitle ||
        Number(row.latestObservedUpdateTime || 0) !== Number(nextObservedUpdate) ||
        row.indexPresent === false;
      if (!needsWrite) continue;
      store.put({
        ...row,
        titleHistory,
        latestObservedTitle: observedTitle,
        latestObservedUpdateTime: nextObservedUpdate,
        indexPresent: true,
        orphanedAt: null,
        lastObservedAt: now,
      });
      changed++;
    }
    await idbTransactionDone(tx);
    return changed;
  }

  async function getFullTextDocument(scope, id) {
    const db = await openFullTextDb();
    const tx = db.transaction('docs', 'readonly');
    const done = idbTransactionDone(tx);
    const doc = await idbRequest(tx.objectStore('docs').get(fullTextRecordKey(scope, id)));
    await done;
    return doc || null;
  }

  async function iterateFullTextDocs(scope, visitor) {
    const db = await openFullTextDb();
    return new Promise((resolve, reject) => {
      const tx = db.transaction('docs', 'readonly');
      const index = tx.objectStore('docs').index('scope');
      const request = index.openCursor(IDBKeyRange.only(scope));
      let count = 0;
      let stopped = false;

      request.onerror = () => reject(request.error || new Error('全文データの読み込みに失敗しました。'));
      request.onsuccess = () => {
        const cursor = request.result;
        if (!cursor || stopped) return;
        try {
          count++;
          if (visitor(cursor.value, count) === false) {
            stopped = true;
            try { tx.abort(); } catch (_) {}
            resolve(count);
            return;
          }
          cursor.continue();
        } catch (err) {
          stopped = true;
          try { tx.abort(); } catch (_) {}
          reject(err);
        }
      };
      tx.oncomplete = () => { if (!stopped) resolve(count); };
      tx.onabort = () => { if (!stopped) reject(tx.error || new Error('全文データの読み込みが中断されました。')); };
      tx.onerror = () => { if (!stopped) reject(tx.error || new Error('全文データの読み込みに失敗しました。')); };
    });
  }

  async function getFullTextHistory(scope) {
    const db = await openFullTextDb();
    const tx = db.transaction('history', 'readonly');
    const done = idbTransactionDone(tx);
    const rows = await idbRequest(tx.objectStore('history').index('scope').getAll(IDBKeyRange.only(scope)));
    await done;
    return Array.isArray(rows) ? rows : [];
  }

  async function deleteFullTextScope(scope) {
    // Explicit user reset is the only place that deletes preserved snapshots.
    const db = await openFullTextDb();
    const [metas, historyRows] = await Promise.all([getFullTextMeta(scope), getFullTextHistory(scope)]);
    if (!metas.length && !historyRows.length) return 0;
    const tx = db.transaction(['docs', 'meta', 'history'], 'readwrite');
    const docs = tx.objectStore('docs');
    const meta = tx.objectStore('meta');
    const history = tx.objectStore('history');
    for (const row of metas) {
      docs.delete(row.key);
      meta.delete(row.key);
    }
    for (const row of historyRows) history.delete(row.historyKey);
    await idbTransactionDone(tx);
    return metas.length;
  }

  async function pruneFullTextScope(scope, validIds) {
    // Historical policy (<=1.4.9) deleted local full-text records that vanished
    // from the current index. v1.5.0 is preservation-first: mark them as no longer
    // present in the latest index, but NEVER delete an automatically saved body.
    const valid = validIds instanceof Set ? validIds : new Set(validIds || []);
    const metas = await getFullTextMeta(scope);
    if (!metas.length) return 0;
    const db = await openFullTextDb();
    const tx = db.transaction('meta', 'readwrite');
    const store = tx.objectStore('meta');
    let retained = 0;
    const now = Date.now();
    for (const row of metas) {
      const present = valid.has(row.id);
      if (!present) retained++;
      store.put({
        ...row,
        indexPresent: present,
        orphanedAt: present ? null : (row.orphanedAt || now),
      });
    }
    await idbTransactionDone(tx);
    return retained;
  }

  function buildFullTextDocument(conv, meta, scope) {
    const messages = [];
    let charCount = 0;
    const branch = activeBranch(conv);
    for (const node of branch) {
      const msg = node?.message;
      if (!msg || isHiddenMessage(msg)) continue;
      const role = msg?.author?.role || '';
      if (role !== 'user' && role !== 'assistant') continue;
      const text = visibleTextFromContent(msg.content);
      // Keep empty visible user/assistant nodes out of the corpus. They add no
      // searchable information and can otherwise create misleading blank rows.
      if (!text) continue;
      charCount += text.length;
      messages.push({
        index: messages.length,
        id: String(msg?.id || node?.id || ''),
        role,
        createTime: normalizeTime(msg?.create_time || node?.create_time),
        text,
      });
    }

    return {
      key: fullTextRecordKey(scope, meta.id),
      scope,
      id: meta.id,
      title: meta.title || conv?.title || '無題のチャット',
      url: buildConversationUrl(meta),
      source: meta._source || 'normal',
      projectName: meta._projectName || null,
      createTime: normalizeTime(meta.create_time || conv?.create_time),
      updateTime: normalizeTime(meta.update_time || conv?.update_time || conv?.create_time),
      versionKey: String(meta.update_time || ''),
      storedAt: Date.now(),
      charCount,
      messages,
    };
  }

  async function putFullTextDocumentsBatch(docs, { archiveReason = 'backup_restore' } = {}) {
    const list = Array.isArray(docs) ? docs : [];
    let written = 0;
    // Restore is infrequent; correctness matters more than a single giant IDB
    // transaction. Reuse the preservation-aware writer so a backup can never
    // silently erase the local version it replaces.
    for (const doc of list) {
      await putFullTextDocument(doc, { archiveReason });
      written++;
    }
    return written;
  }

  async function putFullTextHistorySnapshotsBatch(records) {
    const list = Array.isArray(records) ? records : [];
    if (!list.length) return 0;
    const db = await openFullTextDb();
    const tx = db.transaction('history', 'readwrite');
    const store = tx.objectStore('history');
    let written = 0;
    for (const raw of list) {
      if (!raw?.doc?.id || !raw?.scope || !raw?.historyKey) continue;
      store.put(raw);
      written++;
    }
    await idbTransactionDone(tx);
    return written;
  }

  function isSafeConversationId(id) {
    const raw = String(id || '');
    if (/[\u0000-\u001f\u007f]/.test(raw)) return false;
    const s = raw.trim();
    if (!s || s.length > 512) return false;
    if (['__proto__', 'prototype', 'constructor'].includes(s)) return false;
    return true;
  }

  function safeConversationUrl(rawUrl, id, gizmoId = null) {
    const safeId = String(id || '').trim();
    const fallbackMeta = { id: safeId, gizmo_id: gizmoId || null, gizmoId: gizmoId || null };
    const fallback = isSafeConversationId(safeId) ? buildConversationUrl(fallbackMeta) : '/';
    if (!rawUrl) return fallback;
    try {
      const u = new URL(String(rawUrl), location.origin);
      if (!['https://chatgpt.com', 'https://chat.openai.com'].includes(u.origin)) return fallback;
      const encodedId = encodeURIComponent(safeId);
      const normal = `/c/${encodedId}`;
      if (u.pathname === normal) return normal;
      const projectMatch = u.pathname.match(/^\/g\/(g-p-[^/]+)\/c\/([^/]+)$/);
      if (projectMatch && decodeURIComponent(projectMatch[2]) === safeId) return u.pathname;
      return fallback;
    } catch (_) {
      return fallback;
    }
  }

  function normalizeImportedFullTextDocument(raw, targetScope) {
    if (!raw || typeof raw !== 'object') throw new Error('本文レコードがオブジェクトではありません。');
    const id = String(raw.id || '').trim();
    if (!isSafeConversationId(id)) throw new Error('本文レコードのconversation idが不正です。');
    if (!Array.isArray(raw.messages)) throw new Error(`本文レコード ${id} にmessages配列がありません。`);

    const messages = [];
    let charCount = 0;
    for (const item of raw.messages) {
      if (!item || typeof item !== 'object') continue;
      const role = String(item.role || '');
      if (role !== 'user' && role !== 'assistant') continue;
      if (typeof item.text !== 'string' || !item.text) continue;
      const text = item.text;
      charCount += text.length;
      messages.push({
        index: messages.length,
        id: String(item.id || ''),
        role,
        createTime: normalizeTime(item.createTime),
        text,
      });
    }

    const source = ['normal', 'project', 'archived'].includes(String(raw.source || 'normal'))
      ? String(raw.source || 'normal')
      : 'normal';
    const updateTime = normalizeTime(raw.updateTime);
    const createTime = normalizeTime(raw.createTime);
    return {
      key: fullTextRecordKey(targetScope, id),
      scope: targetScope,
      id,
      title: String(raw.title || '無題のチャット').slice(0, 20_000),
      url: safeConversationUrl(raw.url, id, raw.gizmoId || raw.gizmo_id || null),
      source,
      projectName: raw.projectName == null ? null : String(raw.projectName),
      createTime,
      updateTime,
      versionKey: String(raw.versionKey ?? raw.updateTime ?? ''),
      storedAt: Number.isFinite(Number(raw.storedAt)) ? Number(raw.storedAt) : Date.now(),
      charCount,
      messages,
    };
  }

  async function fileLooksGzip(file) {
    if (!(file instanceof Blob) || file.size < 2) return false;
    const head = new Uint8Array(await file.slice(0, 2).arrayBuffer());
    return head[0] === 0x1f && head[1] === 0x8b;
  }

  async function* backupFileLines(file) {
    if (!(file instanceof Blob)) throw new Error('バックアップファイルを読み込めません。');
    let stream = file.stream();
    const gzip = await fileLooksGzip(file);
    if (gzip) {
      if (typeof DecompressionStream !== 'function') {
        throw new Error('このブラウザはgzipバックアップの展開に対応していません。新しいFirefox/Chrome系ブラウザで復元してください。');
      }
      stream = stream.pipeThrough(new DecompressionStream('gzip'));
    }
    const reader = stream.getReader();
    const decoder = new TextDecoder('utf-8', { fatal: true });
    let buffer = '';
    try {
      while (true) {
        const { value, done } = await reader.read();
        if (done) break;
        buffer += decoder.decode(value, { stream: true });
        let nl;
        while ((nl = buffer.indexOf('\n')) >= 0) {
          const line = buffer.slice(0, nl).replace(/\r$/, '');
          buffer = buffer.slice(nl + 1);
          if (line.trim()) yield line;
        }
      }
      buffer += decoder.decode();
      const tail = buffer.replace(/\r$/, '');
      if (tail.trim()) yield tail;
    } finally {
      try { reader.releaseLock(); } catch (_) {}
    }
  }

  async function sha256HexText(text) {
    if (!globalThis.crypto?.subtle) return null;
    const bytes = new TextEncoder().encode(String(text));
    const digest = await crypto.subtle.digest('SHA-256', bytes);
    return Array.from(new Uint8Array(digest), b => b.toString(16).padStart(2, '0')).join('');
  }

  async function verifyBackupRecordHash(record, payload) {
    if (!record || !record.sha256) throw new Error('バックアップのSHA-256検証値がありません。');
    const actual = await sha256HexText(JSON.stringify(payload));
    if (!actual) throw new Error('このブラウザではバックアップのSHA-256整合性検証を利用できません。');
    if (actual !== String(record.sha256).toLowerCase()) throw new Error('バックアップのSHA-256整合性検証に失敗しました。ファイルが破損または改変されています。');
  }

  function validateBackupManifest(record) {
    if (!record || record.recordType !== 'manifest' || record.magic !== 'CGMS_FULLTEXT_BACKUP') {
      throw new Error('Chat Mass Sorterの全文DBバックアップではありません。');
    }
    if (![1, 2].includes(Number(record.formatVersion))) {
      throw new Error(`未対応のバックアップ形式です (formatVersion=${record.formatVersion})。`);
    }
    return record;
  }

  async function inspectFullTextBackup(file) {
    let manifest = null;
    let trailer = null;
    let docs = 0;
    let messages = 0;
    let chars = 0;
    let historyCount = 0;
    const ids = new Set();
    const historyKeys = new Set();
    let lineNo = 0;
    let ended = false;
    let companionSeen = false;

    for await (const line of backupFileLines(file)) {
      lineNo++;
      let rec;
      try { rec = JSON.parse(line); }
      catch (err) { throw new Error(`バックアップの${lineNo}行目が壊れています: ${err?.message || err}`); }
      if (lineNo === 1) {
        manifest = validateBackupManifest(rec);
        continue;
      }
      if (ended) throw new Error(`バックアップの終端レコード後に余分なデータがあります (${lineNo}行目)。`);
      if (rec?.recordType === 'companion') {
        if (companionSeen) throw new Error('バックアップ内に補助キャッシュレコードが重複しています。');
        companionSeen = true;
        if (manifest?.hashAlgorithm === 'SHA-256') await verifyBackupRecordHash(rec, { index: rec.index || {}, cache: rec.cache || {} });
        continue;
      }
      if (rec?.recordType === 'doc') {
        const raw = rec.doc;
        if (manifest?.hashAlgorithm === 'SHA-256') await verifyBackupRecordHash(rec, raw);
        if (!raw || typeof raw !== 'object' || !String(raw.id || '').trim() || !Array.isArray(raw.messages)) {
          throw new Error(`バックアップの${lineNo}行目に不正な本文レコードがあります。`);
        }
        const id = String(raw.id);
        if (ids.has(id)) throw new Error(`バックアップ内でconversation idが重複しています: ${id}`);
        ids.add(id);
        docs++;
        for (const msg of raw.messages) {
          if (!msg || (msg.role !== 'user' && msg.role !== 'assistant') || typeof msg.text !== 'string') continue;
          messages++;
          chars += msg.text.length;
        }
        continue;
      }
      if (rec?.recordType === 'historyDoc') {
        if (Number(manifest?.formatVersion || 1) < 2) throw new Error('v1バックアップに履歴レコードが含まれています。');
        const raw = rec.snapshot;
        if (manifest?.hashAlgorithm === 'SHA-256') await verifyBackupRecordHash(rec, raw);
        if (!raw || typeof raw !== 'object' || !raw.doc || !String(raw.historyKey || '').trim()) {
          throw new Error(`バックアップの${lineNo}行目に不正な履歴レコードがあります。`);
        }
        if (historyKeys.has(String(raw.historyKey))) throw new Error(`バックアップ内で履歴キーが重複しています: ${raw.historyKey}`);
        historyKeys.add(String(raw.historyKey));
        historyCount++;
        continue;
      }
      if (rec?.recordType === 'end') {
        trailer = rec;
        ended = true;
        continue;
      }
      throw new Error(`バックアップの${lineNo}行目に未知のレコードがあります。`);
    }

    if (!manifest) throw new Error('バックアップのヘッダーがありません。');
    if (!trailer) throw new Error('バックアップが途中で切れています（終端レコードがありません）。');
    if (Number(trailer.documentCount) !== docs || Number(trailer.messageCount) !== messages || Number(trailer.charCount) !== chars ||
        (Number(manifest.formatVersion) >= 2 && Number(trailer.historyCount || 0) !== historyCount)) {
      throw new Error('バックアップの終端検証に失敗しました。ファイルが破損または途中までしか保存されていない可能性があります。');
    }
    return { manifest, trailer, docs, messages, chars, historyCount };
  }

  function buildBackupCompanion() {
    // Keep this deliberately smaller than the userscript settings blob: layout and
    // UI preferences are device-specific, while index/cache are what prevent a new
    // browser from immediately re-fetching every conversation detail page.
    return {
      recordType: 'companion',
      index: state.index && typeof state.index === 'object' ? state.index : {},
      cache: state.cache && typeof state.cache === 'object' ? state.cache : {},
    };
  }

  async function mergeBackupCompanion(rec) {
    if (!rec || rec.recordType !== 'companion') return { indexMerged: 0, cacheMerged: 0 };
    const incomingIndex = rec.index && typeof rec.index === 'object' ? rec.index : {};
    const incomingCache = rec.cache && typeof rec.cache === 'object' ? rec.cache : {};
    let indexMerged = 0;
    let cacheMerged = 0;

    for (const [id, item] of Object.entries(incomingIndex)) {
      if (!isSafeConversationId(id)) continue;
      if (!item || typeof item !== 'object' || String(item.id || id) !== String(id)) continue;
      const old = state.index?.[id];
      const incomingTime = normalizeTime(item.update_time || item.updateTime || item.create_time || item.createTime);
      const oldTime = normalizeTime(old?.update_time || old?.updateTime || old?.create_time || old?.createTime);
      const safeIncoming = { ...item, id: String(id) };
      const combinedHistory = mergeTitleHistory(old?._titleHistory, old?.title, safeIncoming?._titleHistory, safeIncoming?.title);
      if (!old || incomingTime >= oldTime) {
        state.index[id] = { ...old, ...safeIncoming, _titleHistory: combinedHistory };
        indexMerged++;
      } else if (combinedHistory.length !== (old?._titleHistory?.length || 0)) {
        state.index[id] = { ...old, _titleHistory: combinedHistory };
        indexMerged++;
      }
    }
    for (const [id, item] of Object.entries(incomingCache)) {
      if (!isSafeConversationId(id)) continue;
      if (!item || typeof item !== 'object' || String(item.id || id) !== String(id)) continue;
      const old = state.cache?.[id];
      const incomingTime = normalizeTime(item.updateTime || item.update_time || item.scannedAt || item.createTime || item.create_time);
      const oldTime = normalizeTime(old?.updateTime || old?.update_time || old?.scannedAt || old?.createTime || old?.create_time);
      if (!old || incomingTime >= oldTime) {
        const safeItem = { ...item, id: String(id) };
        safeItem.url = safeConversationUrl(safeItem.url, id, safeItem.gizmoId || safeItem.gizmo_id || null);
        state.cache[id] = safeItem;
        cacheMerged++;
      }
    }
    if (!await persistAll()) throw new Error('復元した統計索引の保存に失敗しました。');
    rebuildRowsFromIndex();
    return { indexMerged, cacheMerged };
  }

  async function exportFullTextBackup() {
    if (state.fullTextTransferRunning) return;
    state.fullTextTransferRunning = true;
    updateFullTextSearchControls();
    try {
      const scope = await currentFullTextScope();
      // Snapshot the list at the moment the backup starts. If the initial build is
      // still running, newly completed documents after this point are intentionally
      // left for the next backup; the file itself remains internally consistent.
      const metas = await getFullTextMeta(scope);
      const historyRows = await getFullTextHistory(scope);
      const expected = enabledIndexedMetadata();
      const metaById = new Map(metas.map(m => [m.id, m]));
      let current = 0;
      let stale = 0;
      for (const meta of expected) {
        const stored = metaById.get(meta.id);
        if (!stored) continue;
        if (isFullTextMetaCurrent(stored, meta)) current++;
        else stale++;
      }
      const missing = Math.max(0, expected.length - current - stale);
      const partial = missing > 0 || stale > 0 || state.running;
      const manifest = {
        recordType: 'manifest',
        magic: 'CGMS_FULLTEXT_BACKUP',
        formatVersion: 2,
        appVersion: '1.6.5',
        hashAlgorithm: globalThis.crypto?.subtle ? 'SHA-256' : null,
        exportedAt: new Date().toISOString(),
        sourceScope: scope,
        snapshotDocumentCount: metas.length,
        historySnapshotCount: historyRows.length,
        knownIndexCount: expected.length,
        latestCount: current,
        missingCount: missing,
        staleCount: stale,
        partial,
      };

      const useGzip = typeof CompressionStream === 'function';
      const encoder = new TextEncoder();
      let writer = null;
      let blobPromise = null;
      const parts = [];
      if (useGzip) {
        const compression = new CompressionStream('gzip');
        writer = compression.writable.getWriter();
        blobPromise = new Response(compression.readable, { headers: { 'Content-Type': 'application/gzip' } }).blob();
      }
      const writeLine = async obj => {
        const line = JSON.stringify(obj) + '\n';
        if (writer) await writer.write(encoder.encode(line));
        else parts.push(line);
      };

      await writeLine(manifest);
      const companion = buildBackupCompanion();
      const companionHash = manifest.hashAlgorithm === 'SHA-256' ? await sha256HexText(JSON.stringify({ index: companion.index, cache: companion.cache })) : null;
      await writeLine({ ...companion, ...(companionHash ? { sha256: companionHash } : {}) });
      let docs = 0;
      let messages = 0;
      let chars = 0;
      setFullTextActivity(`全文DBバックアップ作成中… 0 / ${fmtInt(metas.length)}${partial ? '（構築途中のスナップショット）' : ''}`);
      for (const meta of metas) {
        const doc = await getFullTextDocument(scope, meta.id);
        if (!doc) throw new Error(`本文レコードが見つかりません: ${meta.id}`);
        const docHash = manifest.hashAlgorithm === 'SHA-256' ? await sha256HexText(JSON.stringify(doc)) : null;
        await writeLine({ recordType: 'doc', ...(docHash ? { sha256: docHash } : {}), doc });
        docs++;
        const validMessages = Array.isArray(doc.messages) ? doc.messages.filter(m => m && (m.role === 'user' || m.role === 'assistant') && typeof m.text === 'string') : [];
        messages += validMessages.length;
        chars += validMessages.reduce((sum, m) => sum + m.text.length, 0);
        if (docs % 25 === 0 || docs === metas.length) {
          setFullTextActivity(`全文DBバックアップ作成中… ${fmtInt(docs)} / ${fmtInt(metas.length)}　${fmtInt(chars)}字`);
        }
      }
      let historyCount = 0;
      for (const snapshot of historyRows) {
        const snapshotHash = manifest.hashAlgorithm === 'SHA-256' ? await sha256HexText(JSON.stringify(snapshot)) : null;
        await writeLine({ recordType: 'historyDoc', ...(snapshotHash ? { sha256: snapshotHash } : {}), snapshot });
        historyCount++;
      }
      await writeLine({ recordType: 'end', documentCount: docs, messageCount: messages, charCount: chars, historyCount });

      let blob;
      let filename;
      if (writer) {
        await writer.close();
        blob = await blobPromise;
        filename = `chatgpt_mass_sorter_fulltext_backup_${filenameStamp()}.jsonl.gz`;
      } else {
        blob = new Blob(parts, { type: 'application/x-ndjson;charset=utf-8' });
        filename = `chatgpt_mass_sorter_fulltext_backup_${filenameStamp()}.jsonl`;
      }
      downloadBlobFile(filename, blob);
      setFullTextActivity(`全文DBバックアップ完了：${fmtInt(docs)}チャット / ${fmtInt(messages)}メッセージ / ${fmtInt(chars)}字 / 過去版 ${fmtInt(historyCount)}件${partial ? '。構築途中時点のバックアップです。' : '。'}`);
      toast(`全文DBをバックアップしました：${fmtInt(docs)}件${partial ? '（途中時点）' : ''}`);
    } catch (err) {
      console.error('[Chat Mass Sorter] Full-text backup failed:', err);
      setFullTextActivity(`バックアップエラー：${err?.message || err}`);
      toast(`バックアップに失敗しました: ${err?.message || err}`, 'error');
    } finally {
      state.fullTextTransferRunning = false;
      updateFullTextSearchControls();
    }
  }

  async function importFullTextBackup(file) {
    if (!(file instanceof File)) return;
    if (state.fullTextTransferRunning) return;
    if (state.running) return toast('同期/本文取得中です。停止または完了後に復元してください。', 'warn');
    if (state.fullTextSearchRunning) return toast('全文検索中です。検索停止後に復元してください。', 'warn');

    state.fullTextTransferRunning = true;
    updateFullTextSearchControls();
    let locked = false;
    try {
      setFullTextActivity('バックアップを事前検証中…（復元前にファイル全体を確認します）');
      const checked = await inspectFullTextBackup(file);
      const targetScope = await currentFullTextScope();
      const sourceScope = String(checked.manifest.sourceScope || '');
      const scopeWarning = sourceScope && sourceScope !== targetScope
        ? '\n\n注意: このバックアップは現在とは別のアカウント/ワークスペースで作成されています。復元すると現在の全文DBスコープへコピーします。'
        : '';
      const partialWarning = checked.manifest.partial
        ? '\n\nこのファイルは本文DB構築途中のスナップショットです。復元後、未保存/古いチャットは自動構築で補完できます。'
        : '';
      if (!confirm(`全文DBバックアップを復元します。\n\n${fmtInt(checked.docs)}チャット / ${fmtInt(checked.messages)}メッセージ / ${fmtInt(checked.chars)}字 / 過去版 ${fmtInt(checked.historyCount || 0)}件\n\n現在の本文DBは削除しません。同じconversation idの現行版を更新する場合も、置換前のローカル本文を過去版として保存してからマージします。バックアップに統計キャッシュ/索引が含まれる場合は、タイトル履歴を統合しつつ新しい方を優先します。${scopeWarning}${partialWarning}\n\n続行しますか？`)) return;

      locked = await acquireScanLock();
      if (!locked) throw new Error('別タブで同期/解析中です。そちらを完了または停止してから復元してください。');

      const existing = await getFullTextMetaMap(targetScope);
      let added = 0;
      let replaced = 0;
      let skippedNewer = 0;
      let readDocs = 0;
      let imported = 0;
      let batch = [];
      let historyBatch = [];
      let importedHistory = 0;
      let companion = null;
      let lineNo = 0;
      setFullTextActivity(`全文DB復元中… 0 / ${fmtInt(checked.docs)}`);
      for await (const line of backupFileLines(file)) {
        lineNo++;
        const rec = JSON.parse(line);
        if (lineNo === 1 || rec?.recordType === 'end') continue;
        if (rec?.recordType === 'companion') { companion = rec; continue; }
        if (rec?.recordType === 'historyDoc') {
          const raw = rec.snapshot;
          const histDoc = normalizeImportedFullTextDocument(raw?.doc, targetScope);
          const snapshot = {
            ...raw,
            scope: targetScope,
            id: histDoc.id,
            conversationKey: histDoc.key,
            historyKey: `${histDoc.key}\u0000${encodeURIComponent(String(raw?.versionKey || histDoc.versionKey || histDoc.updateTime || 'unknown'))}\u0000${storedDocumentFingerprint(histDoc)}`,
            doc: histDoc,
          };
          historyBatch.push(snapshot);
          if (historyBatch.length >= 50) {
            importedHistory += await putFullTextHistorySnapshotsBatch(historyBatch);
            historyBatch = [];
          }
          continue;
        }
        if (rec?.recordType !== 'doc') continue;
        const doc = normalizeImportedFullTextDocument(rec.doc, targetScope);
        readDocs++;
        const local = existing.get(doc.id);
        if (local && normalizeTime(local.updateTime) > normalizeTime(doc.updateTime)) {
          skippedNewer++;
          continue;
        }
        if (local) replaced++; else added++;
        existing.set(doc.id, { id: doc.id, updateTime: doc.updateTime, versionKey: doc.versionKey });
        batch.push(doc);
        imported++;
        if (batch.length >= 50) {
          await putFullTextDocumentsBatch(batch);
          batch = [];
          setFullTextActivity(`全文DB復元中… ${fmtInt(imported)} / ${fmtInt(checked.docs)}`);
        }
      }
      if (batch.length) await putFullTextDocumentsBatch(batch);
      if (historyBatch.length) importedHistory += await putFullTextHistorySnapshotsBatch(historyBatch);
      if (readDocs !== checked.docs) throw new Error(`復元ファイルの読込件数が検証時と一致しません (${readDocs}/${checked.docs})。`);
      const merged = companion ? await mergeBackupCompanion(companion) : { indexMerged: 0, cacheMerged: 0 };

      await refreshFullTextDbStatus();
      setFullTextActivity(`全文DB復元完了：現行 ${fmtInt(imported)}件（新規 ${fmtInt(added)} / 更新 ${fmtInt(replaced)} / ローカルの方が新しく保持 ${fmtInt(skippedNewer)}）、過去版 ${fmtInt(importedHistory)}件。統計キャッシュ ${fmtInt(merged.cacheMerged)}件・索引 ${fmtInt(merged.indexMerged)}件も安全にマージしました。不足・更新分は自動補完されます。`);
      toast(`全文DBを復元しました：${fmtInt(imported)}件${skippedNewer ? `（新しいローカル ${fmtInt(skippedNewer)}件は保持）` : ''}`);
      // If this was a partial/older backup, allow the normal startup bootstrap to
      // fill any missing or stale records without forcing the user to remember it.
      scheduleStartupFullTextBootstrap(1800);
    } catch (err) {
      console.error('[Chat Mass Sorter] Full-text restore failed:', err);
      setFullTextActivity(`復元エラー：${err?.message || err}`);
      toast(`全文DBの復元に失敗しました: ${err?.message || err}`, 'error');
    } finally {
      if (locked) releaseScanLock();
      state.fullTextTransferRunning = false;
      updateFullTextSearchControls();
      await refreshFullTextDbStatus().catch(() => {});
    }
  }

  function parseFullTextQuery(raw) {
    const input = String(raw || '').trim();
    if (!input) return [];
    const terms = [];
    const re = /"([^"]+)"|'([^']+)'|「([^」]+)」|“([^”]+)”|(\S+)/g;
    let match;
    while ((match = re.exec(input))) {
      const term = (match[1] ?? match[2] ?? match[3] ?? match[4] ?? match[5] ?? '').trim();
      if (term && !terms.includes(term)) terms.push(term);
    }
    return terms;
  }

  function countLiteralOccurrences(haystack, needle) {
    if (!needle) return 0;
    let count = 0;
    let pos = 0;
    while (true) {
      const found = haystack.indexOf(needle, pos);
      if (found < 0) return count;
      count++;
      pos = found + Math.max(1, needle.length);
    }
  }

  function firstTermIndex(haystack, terms) {
    let best = -1;
    for (const term of terms) {
      const i = haystack.indexOf(term);
      if (i >= 0 && (best < 0 || i < best)) best = i;
    }
    return best;
  }

  function makeSearchSnippet(text, comparableText, comparableTerms, radius = 110) {
    const hit = firstTermIndex(comparableText, comparableTerms);
    if (hit < 0) return text.slice(0, radius * 2);
    const start = Math.max(0, hit - radius);
    const end = Math.min(text.length, hit + Math.max(...comparableTerms.map(t => t.length), 1) + radius);
    return `${start > 0 ? '…' : ''}${text.slice(start, end)}${end < text.length ? '…' : ''}`;
  }

  function normalizeLiteralSearchText(value, caseSensitive = false, kanaSensitive = false) {
    let s = String(value ?? '');
    if (!caseSensitive) s = s.toLocaleLowerCase();
    // Default behaviour is kana-insensitive: a query such as "ちゃっと" also
    // matches "チャット".  This is intentionally the only normalization added to
    // literal mode; width/space/hyphen folding remains exclusive to fuzzy mode.
    if (!kanaSensitive) s = katakanaToHiragana(s);
    return s;
  }

  function highlightSearchSnippet(text, terms, caseSensitive, kanaSensitive = false) {
    if (!terms.length) return cssEscape(text);
    const original = String(text ?? '');
    const comparable = normalizeLiteralSearchText(original, caseSensitive, kanaSensitive);
    const needles = [...new Set(terms.filter(Boolean).map(t => normalizeLiteralSearchText(t, caseSensitive, kanaSensitive)).filter(Boolean))];
    if (!needles.length) return cssEscape(original);

    // Kana folding is one-code-point to one-code-point for ordinary Japanese
    // hiragana/katakana, so indices remain aligned with the original snippet.
    // Merge overlapping matches so aliases/duplicate terms cannot create broken
    // nested <mark> tags.
    const ranges = [];
    for (const needle of needles) {
      let pos = 0;
      while (pos <= comparable.length - needle.length) {
        const found = comparable.indexOf(needle, pos);
        if (found < 0) break;
        ranges.push([found, found + needle.length]);
        pos = found + Math.max(1, needle.length);
      }
    }
    if (!ranges.length) return cssEscape(original);
    ranges.sort((a, b) => a[0] - b[0] || b[1] - a[1]);
    const merged = [];
    for (const range of ranges) {
      const last = merged[merged.length - 1];
      if (!last || range[0] > last[1]) merged.push(range.slice());
      else if (range[1] > last[1]) last[1] = range[1];
    }
    let out = '';
    let cursor = 0;
    for (const [a, b] of merged) {
      out += cssEscape(original.slice(cursor, a));
      out += `<mark>${cssEscape(original.slice(a, b))}</mark>`;
      cursor = b;
    }
    out += cssEscape(original.slice(cursor));
    return out;
  }

  // --- Fuzzy full-text search -------------------------------------------------
  // This mode deliberately stays local/offline. It does not send the corpus to a
  // model or a search service. Instead it combines Unicode normalization,
  // Japanese orthographic normalization, aliases/synonyms, and bounded edit
  // distance. That makes it much more forgiving without changing the stored DB.
  const BUILTIN_FUZZY_ALIAS_GROUPS = [
    ['iphone 6s plus', 'iphone6splus', 'iphone 6s+', 'iphone6s+', '6s plus', '6splus', '6sp', '6sプラス'],
    ['sdカード', 'sd card', 'sdcard'],
    ['スクリーンショット', 'スクショ', 'screenshot'],
    ['アップデート', 'アプデ', 'update'],
    ['ファームウェア', 'ファーム', 'firmware'],
    ['バッテリー', '電池', 'battery'],
    ['充電器', 'チャージャー', 'charger'],
    ['イヤホン', 'イヤフォン', 'earphone', 'earphones'],
    ['ヘッドホン', 'ヘッドフォン', 'headphone', 'headphones'],
    ['バックアップ', 'backup'],
    ['ズーム', '拡大縮小', 'zoom'],
    ['書き込み', '書込み', '書込', '書き込'],
    ['読み込み', '読込み', '読込', '読み込'],
    ['取り込み', '取込み', '取込', '取り込'],
    ['書き出し', '書出し', '書出', '書き出'],
  ];

  function katakanaToHiragana(s) {
    return String(s).replace(/[ァ-ヶ]/g, ch => String.fromCharCode(ch.charCodeAt(0) - 0x60));
  }

  function containsJapaneseKana(value) {
    return /[ぁ-ゖァ-ヶ]/.test(String(value || ''));
  }

  function normalizeJapaneseOrthography(s) {
    return String(s)
      .replace(/書(?:き)?込(?:み)?/g, '書込')
      .replace(/読(?:み)?込(?:み)?/g, '読込')
      .replace(/取(?:り)?込(?:み)?/g, '取込')
      .replace(/申(?:し)?込(?:み)?/g, '申込')
      .replace(/組(?:み)?込(?:み)?/g, '組込')
      .replace(/書(?:き)?出(?:し)?/g, '書出');
  }

  function normalizeFuzzyText(value, caseSensitive = false, loose = false, kanaSensitive = false) {
    let s = String(value ?? '');
    try { s = s.normalize('NFKC'); } catch (_) {}
    if (!caseSensitive) s = s.toLocaleLowerCase();
    if (!kanaSensitive) s = katakanaToHiragana(s);
    // Spaces, width variants and hyphens are the most common source of misses in
    // product names: "GX-200" vs "GX200", "iPhone 6s" vs "iPhone6s".
    s = s.replace(/[\s\u3000_\-‐‑‒–—―・･/\\]+/g, '');
    s = normalizeJapaneseOrthography(s);
    if (loose) {
      // Treat optional Japanese long-vowel marks and small kana more leniently.
      // This intentionally runs only in fuzzy mode's second normalization tier.
      s = s.replace(/[ーｰ]/g, '');
      s = s.replace(/[ぁぃぅぇぉゃゅょっゎァィゥェォャュョッヮ]/g, ch => ({
        'ぁ':'あ','ぃ':'い','ぅ':'う','ぇ':'え','ぉ':'お','ゃ':'や','ゅ':'ゆ','ょ':'よ','っ':'つ','ゎ':'わ',
        'ァ':'ア','ィ':'イ','ゥ':'ウ','ェ':'エ','ォ':'オ','ャ':'ヤ','ュ':'ユ','ョ':'ヨ','ッ':'ツ','ヮ':'ワ'
      })[ch] || ch);
      s = s.replace(/[()（）\[\]［］{}｛｝「」『』【】.,，．:：;；!！?？~〜]/g, '');
    }
    return s;
  }

  function parseCustomAliasGroups(raw) {
    const groups = [];
    for (const line of String(raw || '').split(/\r?\n/)) {
      const trimmed = line.trim();
      if (!trimmed || trimmed.startsWith('#')) continue;
      const parts = trimmed.split(/\s*(?:=|\||,|\t)\s*/).map(x => x.trim()).filter(Boolean);
      const uniq = [...new Set(parts)];
      if (uniq.length >= 2) groups.push(uniq);
    }
    return groups;
  }

  function makeAliasLookup(caseSensitive, customRaw, kanaSensitive = false) {
    const lookup = new Map();
    const groups = [...BUILTIN_FUZZY_ALIAS_GROUPS, ...parseCustomAliasGroups(customRaw)];
    for (const group of groups) {
      const deduped = [...new Set(group.filter(Boolean))];
      if (deduped.length < 2) continue;
      for (const item of deduped) {
        const key = normalizeFuzzyText(item, caseSensitive, false, kanaSensitive);
        if (!key) continue;
        if (!lookup.has(key)) lookup.set(key, new Set());
        const set = lookup.get(key);
        for (const other of deduped) set.add(other);
      }
    }
    return lookup;
  }

  function buildFuzzyQueryPlans(terms, caseSensitive, aliasesEnabled, customAliasRaw, kanaSensitive = false) {
    const aliasLookup = aliasesEnabled ? makeAliasLookup(caseSensitive, customAliasRaw, kanaSensitive) : new Map();
    return terms.map(term => {
      const compact = normalizeFuzzyText(term, caseSensitive, false, kanaSensitive);
      const loose = normalizeFuzzyText(term, caseSensitive, true, kanaSensitive);
      const variants = [term];
      const aliases = aliasLookup.get(compact);
      if (aliases) variants.push(...aliases);
      const seen = new Set();
      const normalizedVariants = [];
      for (const raw of variants) {
        const c = normalizeFuzzyText(raw, caseSensitive, false, kanaSensitive);
        const l = normalizeFuzzyText(raw, caseSensitive, true, kanaSensitive);
        const key = `${c}\u0000${l}`;
        if (!c || seen.has(key)) continue;
        seen.add(key);
        normalizedVariants.push({ raw, compact: c, loose: l, isAlias: raw !== term });
      }
      return { term, compact, loose, variants: normalizedVariants };
    });
  }

  function boundedLevenshtein(a, b, maxDistance) {
    const al = a.length, bl = b.length;
    if (Math.abs(al - bl) > maxDistance) return maxDistance + 1;
    if (a === b) return 0;
    if (!al) return bl <= maxDistance ? bl : maxDistance + 1;
    if (!bl) return al <= maxDistance ? al : maxDistance + 1;

    let prev = new Array(bl + 1);
    let curr = new Array(bl + 1);
    for (let j = 0; j <= bl; j++) prev[j] = j;
    for (let i = 1; i <= al; i++) {
      curr[0] = i;
      let rowMin = curr[0];
      const from = Math.max(1, i - maxDistance);
      const to = Math.min(bl, i + maxDistance);
      for (let j = 1; j < from; j++) curr[j] = maxDistance + 1;
      for (let j = from; j <= to; j++) {
        const cost = a.charCodeAt(i - 1) === b.charCodeAt(j - 1) ? 0 : 1;
        curr[j] = Math.min(prev[j] + 1, curr[j - 1] + 1, prev[j - 1] + cost);
        if (curr[j] < rowMin) rowMin = curr[j];
      }
      for (let j = to + 1; j <= bl; j++) curr[j] = maxDistance + 1;
      if (rowMin > maxDistance) return maxDistance + 1;
      [prev, curr] = [curr, prev];
    }
    return prev[bl];
  }

  function allowedTypoDistance(termLength) {
    if (termLength < 4) return 0;
    if (termLength < 8) return 1;
    return 2;
  }

  // Approximate substring matching without scanning every possible window.
  // Splitting the pattern into k+1 chunks guarantees that an edit-distance <= k
  // match normally preserves at least one exact chunk. Candidate starts around
  // those anchors are then verified with bounded Levenshtein distance.
  function fuzzyFindApprox(haystack, needle, maxEdits) {
    if (!needle || !haystack || maxEdits <= 0) return null;
    const direct = haystack.indexOf(needle);
    if (direct >= 0) return { index: direct, distance: 0 };
    if (needle.length < 4 || haystack.length < Math.max(1, needle.length - maxEdits)) return null;

    const pieces = maxEdits + 1;
    const chunks = [];
    for (let p = 0; p < pieces; p++) {
      const start = Math.floor((needle.length * p) / pieces);
      const end = Math.floor((needle.length * (p + 1)) / pieces);
      const text = needle.slice(start, end);
      if (text) chunks.push({ start, text });
    }
    chunks.sort((a, b) => b.text.length - a.text.length);

    let best = null;
    let candidateChecks = 0;
    const seen = new Set();
    const MAX_CANDIDATE_CHECKS = 220;
    for (const chunk of chunks) {
      let pos = 0;
      while (candidateChecks < MAX_CANDIDATE_CHECKS) {
        const found = haystack.indexOf(chunk.text, pos);
        if (found < 0) break;
        pos = found + Math.max(1, chunk.text.length);
        const estimated = found - chunk.start;
        for (let shift = -maxEdits; shift <= maxEdits; shift++) {
          const baseStart = estimated + shift;
          if (baseStart < 0 || baseStart >= haystack.length) continue;
          for (let deltaLen = -maxEdits; deltaLen <= maxEdits; deltaLen++) {
            const len = needle.length + deltaLen;
            if (len <= 0 || baseStart + len > haystack.length) continue;
            const key = `${baseStart}:${len}`;
            if (seen.has(key)) continue;
            seen.add(key);
            candidateChecks++;
            const distance = boundedLevenshtein(needle, haystack.slice(baseStart, baseStart + len), maxEdits);
            if (distance <= maxEdits && (!best || distance < best.distance)) {
              best = { index: baseStart, distance };
              if (distance === 0) return best;
            }
            if (candidateChecks >= MAX_CANDIDATE_CHECKS) break;
          }
          if (candidateChecks >= MAX_CANDIDATE_CHECKS) break;
        }
      }
      if (best?.distance === 1) break;
    }
    return best;
  }

  function fuzzyTermMatch(searchSpace, plan, typoEnabled) {
    // Tier 1: actual literal query text (apart from optional case folding).
    const exactNeedle = searchSpace.caseSensitive ? plan.term : plan.term.toLocaleLowerCase();
    const exactCount = countLiteralOccurrences(searchSpace.literalRaw, exactNeedle);
    if (exactCount > 0) return { matched: true, count: exactCount, score: 120 + Math.min(80, (exactCount - 1) * 12), kind: 'exact', label: '完全一致' };

    // Tier 1.5: default kana-insensitive match. Keep this separate from exact so
    // the result explanation does not call ちゃっと -> チャット a perfect match.
    if (!searchSpace.kanaSensitive) {
      const kanaNeedle = normalizeLiteralSearchText(plan.term, searchSpace.caseSensitive, false);
      const kanaCount = countLiteralOccurrences(searchSpace.literal, kanaNeedle);
      if (kanaCount > 0) return { matched: true, count: kanaCount, score: 112 + Math.min(60, (kanaCount - 1) * 10), kind: 'kana', label: 'ひらがな/カタカナ' };
    }

    // Tier 2: width/space/hyphen/kana normalized forms, including aliases.
    let best = null;
    for (const variant of plan.variants) {
      const compactCount = countLiteralOccurrences(searchSpace.compact, variant.compact);
      if (compactCount > 0) {
        const score = (variant.isAlias ? 88 : 105) + Math.min(45, (compactCount - 1) * 8);
        const candidate = { matched: true, count: compactCount, score, kind: variant.isAlias ? 'alias' : 'normalized', label: variant.isAlias ? '類義語/略称' : '表記ゆれ', variant: variant.raw };
        if (!best || candidate.score > best.score) best = candidate;
      }
      if (variant.loose) {
        const looseCount = countLiteralOccurrences(searchSpace.loose, variant.loose);
        if (looseCount > 0) {
          const score = (variant.isAlias ? 76 : 92) + Math.min(35, (looseCount - 1) * 7);
          const candidate = { matched: true, count: looseCount, score, kind: variant.isAlias ? 'alias' : 'loose', label: variant.isAlias ? '類義語/略称' : 'ゆるい表記ゆれ', variant: variant.raw };
          if (!best || candidate.score > best.score) best = candidate;
        }
      }
    }
    if (best) return best;

    // Tier 3: typo tolerance. Kept as the weakest signal to avoid swamping good
    // exact/normalized matches. Terms shorter than 4 chars are never typo-matched.
    if (typoEnabled) {
      for (const variant of plan.variants) {
        const maxEdits = allowedTypoDistance(variant.compact.length);
        if (!maxEdits) continue;
        const approx = fuzzyFindApprox(searchSpace.compact, variant.compact, maxEdits);
        if (approx) {
          const base = approx.distance <= 1 ? 64 : 48;
          const aliasPenalty = variant.isAlias ? 8 : 0;
          const score = Math.max(20, base - aliasPenalty);
          const candidate = { matched: true, count: 1, score, kind: 'typo', label: `誤字≈${approx.distance}文字`, variant: variant.raw, distance: approx.distance };
          if (!best || candidate.score > best.score) best = candidate;
        }
      }
    }
    return best || { matched: false, count: 0, score: 0, kind: 'none', label: '' };
  }

  function makeFuzzySearchSpace(text, caseSensitive, kanaSensitive = false) {
    const original = String(text || '');
    let compactCache = null;
    let looseCache = null;
    return {
      caseSensitive,
      kanaSensitive,
      literalRaw: caseSensitive ? original : original.toLocaleLowerCase(),
      literal: normalizeLiteralSearchText(original, caseSensitive, kanaSensitive),
      // Normalizing a million-character conversation on every keystroke is costly.
      // Compute the heavier normalized forms only if exact matching did not already
      // settle the current term, and cache them for subsequent terms in this message.
      get compact() {
        if (compactCache == null) compactCache = normalizeFuzzyText(original, caseSensitive, false, kanaSensitive);
        return compactCache;
      },
      get loose() {
        if (looseCache == null) looseCache = normalizeFuzzyText(original, caseSensitive, true, kanaSensitive);
        return looseCache;
      },
    };
  }

  function fuzzySnippetFromText(text, plans, caseSensitive, kanaSensitive = false, radius = 110) {
    const original = String(text || '');
    const comparable = normalizeLiteralSearchText(original, caseSensitive, kanaSensitive);
    const candidates = [];
    for (const plan of plans) {
      candidates.push(plan.term, ...plan.variants.map(v => v.raw));
    }
    let best = -1;
    let bestLen = 0;
    for (const raw of candidates) {
      const needle = normalizeLiteralSearchText(raw, caseSensitive, kanaSensitive);
      if (!needle) continue;
      const idx = comparable.indexOf(needle);
      if (idx >= 0 && (best < 0 || idx < best)) { best = idx; bestLen = needle.length; }
    }
    // If spacing/kana/typo prevented a literal anchor, find a short raw fragment.
    if (best < 0) {
      for (const raw of candidates) {
        const clean = String(raw).replace(/\s+/g, '');
        for (const size of [Math.min(5, clean.length), 4, 3, 2]) {
          if (size < 2 || clean.length < size) continue;
          const needle = normalizeLiteralSearchText(clean.slice(0, size), caseSensitive, kanaSensitive);
          const idx = comparable.indexOf(needle);
          if (idx >= 0) { best = idx; bestLen = size; break; }
        }
        if (best >= 0) break;
      }
    }
    if (best < 0) return original.slice(0, radius * 2);
    const start = Math.max(0, best - radius);
    const end = Math.min(original.length, best + Math.max(bestLen, 1) + radius);
    return `${start > 0 ? '…' : ''}${original.slice(start, end)}${end < original.length ? '…' : ''}`;
  }

  function fuzzyTitleBonus(title, plans, caseSensitive, aliasesEnabled, typoEnabled, kanaSensitive = false) {
    if (!title) return 0;
    const space = makeFuzzySearchSpace(title, caseSensitive, kanaSensitive);
    let bonus = 0;
    for (const plan of plans) {
      const m = fuzzyTermMatch(space, plan, typoEnabled);
      if (m.matched) bonus += Math.min(35, Math.round(m.score * 0.22));
    }
    return bonus;
  }

  function fullTextSourceAllowed(doc, sourceFilter) {
    return sourceFilter === 'all' || doc.source === sourceFilter;
  }

  function isFullTextMetaCurrent(stored, meta) {
    if (!stored || !meta) return false;
    return stored.versionKey === String(meta.update_time || '') &&
      String(stored.title || '') === String(meta.title || '無題のチャット') &&
      String(stored.source || 'normal') === String(meta._source || 'normal') &&
      String(stored.projectName || '') === String(meta._projectName || '') &&
      String(stored.url || '') === String(buildConversationUrl(meta) || '');
  }

  async function refreshFullTextDbStatus() {
    const el = document.getElementById(`${APP_ID}-ft-db-status`);
    if (!el) return;
    try {
      el.textContent = '本文DBを確認中…';
      const scope = await currentFullTextScope();
      const metas = await getFullTextMeta(scope);
      const byId = new Map(metas.map(m => [m.id, m]));
      const expected = enabledIndexedMetadata();
      let current = 0;
      let stale = 0;
      let missing = 0;
      let unavailable = 0;
      for (const meta of expected) {
        const stored = byId.get(meta.id);
        if (isFullTextMetaCurrent(stored, meta)) current++;
        else if (unavailableFor(meta, scope)) unavailable++;
        else if (stored) stale++;
        else missing++;
      }
      const chars = metas.reduce((sum, m) => sum + Number(m.charCount || 0), 0);
      const msgs = metas.reduce((sum, m) => sum + Number(m.messageCount || 0), 0);
      el.textContent = `本文DB ${fmtInt(metas.length)}件 / ${fmtInt(chars)}字 / ${fmtInt(msgs)}メッセージ　現在の対象: 最新 ${fmtInt(current)}・未保存 ${fmtInt(missing)}・要更新 ${fmtInt(stale)}`;
      // The excluded count belongs to diagnostics only, not the everyday view.
      refreshDiagnosticPreview();
    } catch (err) {
      el.textContent = `本文DBを確認できません: ${err?.message || err}`;
    }
  }

  function setFullTextActivity(text) {
    const el = document.getElementById(`${APP_ID}-ft-activity`);
    if (el) el.textContent = text || '';
  }

  function updateFullTextSearchControls() {
    const running = state.fullTextSearchRunning;
    const transfer = state.fullTextTransferRunning;
    const searchBtn = document.getElementById(`${APP_ID}-ft-search-btn`);
    const cancelBtn = document.getElementById(`${APP_ID}-ft-search-cancel`);
    const resultExport = document.getElementById(`${APP_ID}-ft-export-results`);
    const buildBtn = document.getElementById(`${APP_ID}-ft-build`);
    const rebuildBtn = document.getElementById(`${APP_ID}-ft-rebuild`);
    const retryUnavailableBtn = document.getElementById(`${APP_ID}-ft-retry-unavailable`);
    const backupBtn = document.getElementById(`${APP_ID}-ft-backup`);
    const restoreBtn = document.getElementById(`${APP_ID}-ft-restore`);
    const clearBtn = document.getElementById(`${APP_ID}-ft-clear`);
    // Search requests are blocked during DB transfer. Disable the actual input
    // and search filters too, so typing cannot silently leave stale results.
    for (const suffix of ['query', 'mode', 'role', 'logic', 'source', 'case', 'kana-case', 'aliases-enabled', 'typo', 'custom-aliases']) {
      const control = document.getElementById(`${APP_ID}-ft-${suffix}`);
      if (control instanceof HTMLInputElement || control instanceof HTMLSelectElement || control instanceof HTMLTextAreaElement) control.disabled = transfer;
    }
    if (searchBtn instanceof HTMLButtonElement) searchBtn.disabled = running || transfer;
    if (cancelBtn instanceof HTMLButtonElement) cancelBtn.disabled = !running;
    if (resultExport instanceof HTMLButtonElement) resultExport.disabled = running || transfer || !(state.fullTextSearchResults?.length > 0);
    if (buildBtn instanceof HTMLButtonElement) buildBtn.disabled = running || transfer || state.running;
    if (rebuildBtn instanceof HTMLButtonElement) rebuildBtn.disabled = running || transfer || state.running;
    if (retryUnavailableBtn instanceof HTMLButtonElement) retryUnavailableBtn.disabled = running || transfer || state.running;
    // A backup is safe even while the initial corpus build is running: it snapshots
    // only the documents that existed when backup started. Restore is write-heavy and
    // therefore waits for normal sync/build to finish.
    if (backupBtn instanceof HTMLButtonElement) backupBtn.disabled = running || transfer;
    if (restoreBtn instanceof HTMLButtonElement) restoreBtn.disabled = running || transfer || state.running;
    if (clearBtn instanceof HTMLButtonElement) clearBtn.disabled = running || transfer || state.running;
    updateFullTextBulkExpandButton();
  }

  function resetFullTextExpandedResults() {
    state.fullTextBulkExpandToken++;
    state.fullTextBulkExpandRunning = false;
    state.fullTextExpandedResultIds.clear();
    state.fullTextExpandedDocs.clear();
    state.fullTextExpandLoading.clear();
    updateFullTextBulkExpandButton();
  }

  function visibleExpandableFullTextResults() {
    const results = Array.isArray(state.fullTextSearchResults) ? state.fullTextSearchResults : [];
    const limit = Math.max(25, Number(state.fullTextRenderLimit || FULLTEXT_RENDER_LIMIT_DEFAULT));
    return results.slice(0, limit).filter(r => {
      const matchCount = Array.isArray(r?.matchingMessageIndexes) ? r.matchingMessageIndexes.length : 0;
      const previewCount = Array.isArray(r?.snippets) ? r.snippets.length : 0;
      return matchCount > previewCount;
    });
  }

  function areVisibleFullTextResultsFullyExpanded() {
    const candidates = visibleExpandableFullTextResults();
    return candidates.length > 0 && candidates.every(r =>
      state.fullTextExpandedResultIds.has(String(r.id || '')) && state.fullTextExpandedDocs.has(String(r.id || ''))
    );
  }

  function updateFullTextBulkExpandButton() {
    const checkbox = document.getElementById(`${APP_ID}-ft-expand-results`);
    if (!(checkbox instanceof HTMLInputElement) || checkbox.type !== 'checkbox') return;
    const candidates = visibleExpandableFullTextResults();
    const expandedCount = candidates.filter(r =>
      state.fullTextExpandedResultIds.has(String(r.id || '')) && state.fullTextExpandedDocs.has(String(r.id || ''))
    ).length;
    const allExpanded = candidates.length > 0 && expandedCount === candidates.length;
    const shownCount = Math.min(
      Math.max(25, Number(state.fullTextRenderLimit || FULLTEXT_RENDER_LIMIT_DEFAULT)),
      Array.isArray(state.fullTextSearchResults) ? state.fullTextSearchResults.length : 0
    );
    // While a bulk load is running, keep the user's just-selected checkbox state
    // instead of snapping it back off before the requested documents finish loading.
    if (!state.fullTextBulkExpandRunning) {
      checkbox.checked = allExpanded;
      checkbox.indeterminate = false;
    }
    checkbox.title = allExpanded
      ? `現在表示中の${fmtInt(shownCount)}トークはすべて全文表示中です。チェックを外すと一括でプレビュー表示へ戻します`
      : `チェックすると、現在表示中の${fmtInt(shownCount)}トークについて省略されている一致メッセージを一括で全文表示します`;
    checkbox.disabled = state.fullTextSearchRunning || state.fullTextTransferRunning || state.fullTextBulkExpandRunning || state.fullTextExpandLoading.size > 0 || candidates.length === 0;
  }

  async function toggleBulkExpandedFullTextResults(expandRequested = null) {
    if (state.fullTextBulkExpandRunning || state.fullTextSearchRunning || state.fullTextTransferRunning) return;
    const candidates = visibleExpandableFullTextResults();
    if (!candidates.length) return;

    const shouldExpand = typeof expandRequested === 'boolean'
      ? expandRequested
      : !areVisibleFullTextResultsFullyExpanded();
    if (!shouldExpand) {
      state.fullTextBulkExpandToken++;
      for (const result of candidates) state.fullTextExpandedResultIds.delete(String(result.id || ''));
      renderFullTextSearchResults();
      updateFullTextBulkExpandButton();
      setFullTextActivity(`表示中の${fmtInt(candidates.length)}トークを一括でプレビュー表示へ戻しました。`);
      return;
    }

    const token = ++state.fullTextBulkExpandToken;
    const generation = state.fullTextSearchGeneration;
    const targets = candidates.filter(r => {
      const id = String(r.id || '');
      return id && !(state.fullTextExpandedResultIds.has(id) && state.fullTextExpandedDocs.has(id));
    });
    if (!targets.length) return;

    state.fullTextBulkExpandRunning = true;
    for (const result of targets) state.fullTextExpandLoading.add(String(result.id || ''));
    updateFullTextBulkExpandButton();
    renderFullTextSearchResults();

    let loaded = 0;
    let missing = 0;
    try {
      const scope = await currentFullTextScope();
      for (const result of targets) {
        if (token !== state.fullTextBulkExpandToken || generation !== state.fullTextSearchGeneration) return;
        const id = String(result.id || '');
        let doc = state.fullTextExpandedDocs.get(id);
        if (!doc) doc = await getFullTextDocument(scope, id);
        if (token !== state.fullTextBulkExpandToken || generation !== state.fullTextSearchGeneration) return;
        if (doc) {
          state.fullTextExpandedDocs.set(id, doc);
          state.fullTextExpandedResultIds.add(id);
          loaded++;
        } else {
          missing++;
        }
        state.fullTextExpandLoading.delete(id);
        if ((loaded + missing) % 10 === 0 || loaded + missing === targets.length) {
          setFullTextActivity(`一致メッセージを一括展開中… ${fmtInt(loaded + missing)} / ${fmtInt(targets.length)}トーク`);
          renderFullTextSearchResults();
          await new Promise(resolve => setTimeout(resolve, 0));
        }
      }
      if (token === state.fullTextBulkExpandToken && generation === state.fullTextSearchGeneration) {
        setFullTextActivity(`表示中の検索結果を一括展開しました：${fmtInt(loaded)}トーク${missing ? `（本文DBなし ${fmtInt(missing)}件）` : ''}`);
      }
    } catch (err) {
      console.error('[Chat Mass Sorter] Bulk expand matched messages failed:', err);
      toast(`一括表示エラー：${err?.message || err}`, 'error');
    } finally {
      if (token === state.fullTextBulkExpandToken) {
        for (const result of targets) state.fullTextExpandLoading.delete(String(result.id || ''));
        state.fullTextBulkExpandRunning = false;
        renderFullTextSearchResults();
        updateFullTextBulkExpandButton();
      }
    }
  }

  function clearFullTextSearchForEmptyQuery() {
    state.fullTextSearchGeneration++;
    state.fullTextSearchPending = false;
    state.fullTextSearchManualStop = false;
    if (state.fullTextSearchRunning) state.fullTextSearchCancelled = true;
    state.fullTextSearchResults = [];
    state.fullTextSearchTerms = [];
    state.fullTextSearchHighlightTerms = [];
    state.fullTextRenderLimit = FULLTEXT_RENDER_LIMIT_DEFAULT;
    resetFullTextExpandedResults();
    setFullTextActivity('検索語を入力すると、その場で検索結果を更新します。');
    renderFullTextSearchResults();
    updateFullTextSearchControls();
    updateFullTextQueryResetButton();
  }

  function updateFullTextQueryResetButton() {
    const input = document.getElementById(`${APP_ID}-ft-query`);
    const reset = document.getElementById(`${APP_ID}-ft-query-reset`);
    if (!(reset instanceof HTMLButtonElement)) return;
    const hasValue = input instanceof HTMLInputElement && input.value.length > 0;
    reset.classList.toggle('visible', hasValue);
    reset.tabIndex = hasValue ? 0 : -1;
    reset.setAttribute('aria-hidden', hasValue ? 'false' : 'true');
  }

  function fullTextSortMode() {
    const allowed = new Set(['best', 'updated_desc', 'updated_asc', 'created_desc', 'created_asc', 'hits_desc']);
    const value = String(state.settings.fullTextResultSort || 'best');
    return allowed.has(value) ? value : 'best';
  }

  function fullTextResultComparator() {
    const mode = fullTextSortMode();
    const fuzzy = state.fullTextSearchMode === 'fuzzy';
    const newestUpdate = (a, b) => (Number(b.updateTime || 0) - Number(a.updateTime || 0));
    const oldestUpdate = (a, b) => (Number(a.updateTime || 0) - Number(b.updateTime || 0));
    const newestCreate = (a, b) => (Number(b.createTime || 0) - Number(a.createTime || 0));
    const oldestCreate = (a, b) => (Number(a.createTime || 0) - Number(b.createTime || 0));
    const mostHits = (a, b) => (Number(b.hitCount || 0) - Number(a.hitCount || 0));
    const deterministicTie = (a, b) => newestUpdate(a, b) || String(a.title || '').localeCompare(String(b.title || ''), 'ja') || String(a.id || '').localeCompare(String(b.id || ''));

    switch (mode) {
      case 'updated_desc': return (a, b) => newestUpdate(a, b) || mostHits(a, b) || deterministicTie(a, b);
      case 'updated_asc': return (a, b) => oldestUpdate(a, b) || mostHits(a, b) || deterministicTie(a, b);
      case 'created_desc': return (a, b) => newestCreate(a, b) || newestUpdate(a, b) || mostHits(a, b) || deterministicTie(a, b);
      case 'created_asc': return (a, b) => oldestCreate(a, b) || oldestUpdate(a, b) || mostHits(a, b) || deterministicTie(a, b);
      case 'hits_desc': return (a, b) => mostHits(a, b) || (fuzzy ? (Number(b.relevanceScore || 0) - Number(a.relevanceScore || 0)) : 0) || deterministicTie(a, b);
      case 'best':
      default:
        return fuzzy
          ? (a, b) => (Number(b.relevanceScore || 0) - Number(a.relevanceScore || 0)) || mostHits(a, b) || deterministicTie(a, b)
          : (a, b) => mostHits(a, b) || deterministicTie(a, b);
    }
  }

  function sortFullTextSearchResults() {
    if (Array.isArray(state.fullTextSearchResults) && state.fullTextSearchResults.length > 1) {
      state.fullTextSearchResults.sort(fullTextResultComparator());
    }
  }

  function fullTextSortLabel() {
    switch (fullTextSortMode()) {
      case 'updated_desc': return '最終更新が新しい順';
      case 'updated_asc': return '最終更新が古い順';
      case 'created_desc': return '作成が新しい順';
      case 'created_asc': return '作成が古い順';
      case 'hits_desc': return 'ヒット数が多い順';
      default: return state.fullTextSearchMode === 'fuzzy' ? '関連度順' : 'ヒット数順';
    }
  }

  function requestFullTextSearch({ manual = false } = {}) {
    if (state.fullTextTransferRunning) return;
    const input = document.getElementById(`${APP_ID}-ft-query`);
    const raw = input instanceof HTMLInputElement ? input.value : '';
    if (!String(raw || '').trim()) {
      clearFullTextSearchForEmptyQuery();
      return;
    }

    const generation = ++state.fullTextSearchGeneration;
    state.fullTextSearchManualStop = false;
    if (state.fullTextSearchRunning) {
      // Do not allow an obsolete query to finish. IndexedDB iteration checks this
      // flag at every document, so rapid typing coalesces into the latest query.
      state.fullTextSearchPending = true;
      state.fullTextSearchCancelled = true;
      // Remove stale hits immediately on the keystroke instead of leaving the
      // previous query visible until its cursor notices the cancellation.
      state.fullTextSearchResults = [];
      state.fullTextRenderLimit = FULLTEXT_RENDER_LIMIT_DEFAULT;
      renderFullTextSearchResults();
      setFullTextActivity('入力が変わりました。前の検索を中断して最新の文字列で更新します…');
      updateFullTextSearchControls();
      return;
    }
    void runFullTextSearch(generation, { manual });
  }

  function stopFullTextSearch() {
    state.fullTextSearchManualStop = true;
    state.fullTextSearchPending = false;
    if (state.fullTextSearchRunning) {
      state.fullTextSearchCancelled = true;
      setFullTextActivity('検索停止中…');
    }
  }

  async function runFullTextSearch(generation = ++state.fullTextSearchGeneration, { manual = false } = {}) {
    if (state.fullTextSearchRunning || state.fullTextTransferRunning) return;
    const input = document.getElementById(`${APP_ID}-ft-query`);
    const roleEl = document.getElementById(`${APP_ID}-ft-role`);
    const logicEl = document.getElementById(`${APP_ID}-ft-logic`);
    const sourceEl = document.getElementById(`${APP_ID}-ft-source`);
    const caseEl = document.getElementById(`${APP_ID}-ft-case`);
    const kanaEl = document.getElementById(`${APP_ID}-ft-kana-case`);
    const modeEl = document.getElementById(`${APP_ID}-ft-mode`);
    const aliasEl = document.getElementById(`${APP_ID}-ft-aliases-enabled`);
    const typoEl = document.getElementById(`${APP_ID}-ft-typo`);
    const customAliasEl = document.getElementById(`${APP_ID}-ft-custom-aliases`);
    const role = roleEl instanceof HTMLSelectElement ? roleEl.value : 'all';
    const logic = logicEl instanceof HTMLSelectElement ? logicEl.value : 'and';
    const source = sourceEl instanceof HTMLSelectElement ? sourceEl.value : 'all';
    const caseSensitive = caseEl instanceof HTMLInputElement ? caseEl.checked : false;
    const kanaSensitive = kanaEl instanceof HTMLInputElement ? kanaEl.checked : false;
    const mode = modeEl instanceof HTMLSelectElement ? modeEl.value : 'literal';
    const fuzzy = mode === 'fuzzy';
    const aliasesEnabled = fuzzy && (!(aliasEl instanceof HTMLInputElement) || aliasEl.checked);
    const typoEnabled = fuzzy && (!(typoEl instanceof HTMLInputElement) || typoEl.checked);
    const customAliasRaw = customAliasEl instanceof HTMLTextAreaElement ? customAliasEl.value : String(state.settings.fullTextFuzzyAliases || '');
    let terms = parseFullTextQuery(input instanceof HTMLInputElement ? input.value : '');
    const termKeys = new Set();
    terms = terms.filter(term => {
      const key = normalizeLiteralSearchText(term, caseSensitive, kanaSensitive);
      if (termKeys.has(key)) return false;
      termKeys.add(key);
      return true;
    });
    if (!terms.length) {
      clearFullTextSearchForEmptyQuery();
      return;
    }

    // Literal mode only needs the kana-folding pass when the query itself contains
    // Japanese kana. ASCII/kanji-only searches therefore keep the v1.3.5 fast path.
    const literalKanaSensitive = kanaSensitive || !terms.some(containsJapaneseKana);
    const fuzzyPlans = fuzzy ? buildFuzzyQueryPlans(terms, caseSensitive, aliasesEnabled, customAliasRaw, kanaSensitive) : [];
    const highlightTerms = fuzzy
      ? [...new Set(fuzzyPlans.flatMap(p => [p.term, ...p.variants.map(v => v.raw)]).filter(Boolean))]
      : terms;

    const resultHost = document.getElementById(`${APP_ID}-ft-results`);
    if (resultHost) resultHost.scrollTop = 0;
    state.fullTextSearchRunning = true;
    state.fullTextSearchCancelled = false;
    state.fullTextSearchPending = false;
    state.fullTextSearchResults = [];
    resetFullTextExpandedResults();
    state.fullTextSearchTerms = terms;
    state.fullTextSearchHighlightTerms = highlightTerms;
    state.fullTextSearchCaseSensitive = caseSensitive;
    state.fullTextSearchKanaSensitive = fuzzy ? kanaSensitive : literalKanaSensitive;
    state.fullTextSearchMode = mode;
    state.fullTextRenderLimit = FULLTEXT_RENDER_LIMIT_DEFAULT;
    updateFullTextSearchControls();
    renderFullTextSearchResults();

    try {
      const scope = await currentFullTextScope();
      // If the user typed again while scope resolution was in progress, this search
      // is already obsolete and should yield immediately to the latest generation.
      if (generation !== state.fullTextSearchGeneration || state.fullTextSearchCancelled) return;
      const metas = await getFullTextMeta(scope);
      if (generation !== state.fullTextSearchGeneration || state.fullTextSearchCancelled) return;
      if (!metas.length) {
        setFullTextActivity('本文DBが空です。「本文DB構築/更新」を先に実行してください。');
        return;
      }
      const cmpTerms = terms.map(t => normalizeLiteralSearchText(t, caseSensitive, fuzzy ? kanaSensitive : literalKanaSensitive));
      let processed = 0;
      const modeLabel = fuzzy ? 'あいまい検索' : '完全/部分一致検索';
      setFullTextActivity(`${modeLabel}中… 0 / ${fmtInt(metas.length)}`);

      await iterateFullTextDocs(scope, doc => {
        if (state.fullTextSearchCancelled || generation !== state.fullTextSearchGeneration) return false;
        processed++;
        if (!fullTextSourceAllowed(doc, source)) {
          if (processed % 25 === 0) setFullTextActivity(`${modeLabel}中… ${fmtInt(processed)} / ${fmtInt(metas.length)}　該当 ${fmtInt(state.fullTextSearchResults.length)}件`);
          return true;
        }

        const termHits = new Array(terms.length).fill(0);
        const termScores = new Array(terms.length).fill(0);
        const termKinds = new Array(terms.length).fill(null).map(() => new Set());
        const matchingMessageIndexes = [];
        const snippets = [];
        let totalHits = 0;
        let relevanceScore = 0;

        for (let mi = 0; mi < doc.messages.length; mi++) {
          // Huge chats can contain 1,000+ messages. Check live-search cancellation
          // inside a document as well, otherwise one old query may keep chewing on a
          // giant chat noticeably after the next keystroke has already arrived.
          if ((mi & 15) === 0 && (state.fullTextSearchCancelled || generation !== state.fullTextSearchGeneration)) return false;
          const msg = doc.messages[mi];
          if (role !== 'all' && msg.role !== role) continue;
          let messageHits = 0;
          let messageScore = 0;
          const messageKinds = new Set();

          if (!fuzzy) {
            const hay = normalizeLiteralSearchText(msg.text, caseSensitive, literalKanaSensitive);
            for (let ti = 0; ti < cmpTerms.length; ti++) {
              const n = countLiteralOccurrences(hay, cmpTerms[ti]);
              if (n > 0) {
                termHits[ti] += n;
                termScores[ti] += n * 100;
                termKinds[ti].add('完全一致');
                messageHits += n;
                messageScore += n * 100;
                totalHits += n;
              }
            }
            if (messageHits > 0 && snippets.length < 3) {
              snippets.push({ role: msg.role, text: makeSearchSnippet(msg.text, hay, cmpTerms), matchLabel: '完全一致' });
            }
          } else {
            const space = makeFuzzySearchSpace(msg.text, caseSensitive, kanaSensitive);
            for (let ti = 0; ti < fuzzyPlans.length; ti++) {
              const match = fuzzyTermMatch(space, fuzzyPlans[ti], typoEnabled);
              if (!match.matched) continue;
              termHits[ti] += Math.max(1, match.count || 1);
              termScores[ti] += match.score;
              termKinds[ti].add(match.label || match.kind);
              messageHits += Math.max(1, match.count || 1);
              messageScore += match.score;
              totalHits += Math.max(1, match.count || 1);
              messageKinds.add(match.label || match.kind);
            }
            if (messageHits > 0 && snippets.length < 3) {
              snippets.push({
                role: msg.role,
                text: fuzzySnippetFromText(msg.text, fuzzyPlans, caseSensitive, kanaSensitive),
                matchLabel: [...messageKinds].join('・'),
              });
            }
          }

          if (messageHits > 0) {
            matchingMessageIndexes.push(mi);
            relevanceScore += messageScore;
          }
        }

        const qualifies = logic === 'or' ? termHits.some(n => n > 0) : termHits.every(n => n > 0);
        if (qualifies) {
          if (fuzzy) {
            const matchedTerms = termHits.filter(n => n > 0).length;
            relevanceScore += matchedTerms * 160;
            relevanceScore += Math.min(150, matchingMessageIndexes.length * 9);
            relevanceScore += fuzzyTitleBonus(doc.title, fuzzyPlans, caseSensitive, aliasesEnabled, typoEnabled, kanaSensitive);
          } else {
            relevanceScore = totalHits;
          }
          state.fullTextSearchResults.push({
            id: doc.id,
            title: doc.title,
            url: doc.url,
            source: doc.source,
            projectName: doc.projectName,
            updateTime: doc.updateTime,
            createTime: doc.createTime,
            hitCount: totalHits,
            relevanceScore,
            termScores,
            matchKinds: [...new Set(termKinds.flatMap(set => [...set]))],
            matchingMessageIndexes,
            snippets,
          });
        }

        if (processed % 25 === 0) {
          setFullTextActivity(`${modeLabel}中… ${fmtInt(processed)} / ${fmtInt(metas.length)}　該当 ${fmtInt(state.fullTextSearchResults.length)}件`);
          // Live search should visibly react while a large corpus is still scanning,
          // rather than waiting for all ~4k chats to finish before changing the UI.
          if (processed % 100 === 0 && generation === state.fullTextSearchGeneration) {
            sortFullTextSearchResults();
            renderFullTextSearchResults();
          }
        }
        return true;
      });

      const superseded = generation !== state.fullTextSearchGeneration;
      if (!state.fullTextSearchCancelled && !superseded) {
        sortFullTextSearchResults();
        if (fuzzy) {
          setFullTextActivity(`あいまい検索完了：${fmtInt(state.fullTextSearchResults.length)}件。${fullTextSortLabel()}で表示しています。`);
        } else {
          setFullTextActivity(`検索完了：${fmtInt(state.fullTextSearchResults.length)}件のチャットが一致。${fullTextSortLabel()}で表示しています。`);
        }
      }
    } catch (err) {
      // A superseded live query is an expected control-flow event, not a user-facing error.
      if (generation === state.fullTextSearchGeneration && !state.fullTextSearchCancelled) {
        console.error('[Chat Mass Sorter] Full-text search failed:', err);
        setFullTextActivity(`検索エラー：${err?.message || err}`);
        toast(String(err?.message || err), 'error');
      }
    } finally {
      state.fullTextSearchRunning = false;
      state.fullTextSearchCancelled = false;
      const panelOpen = document.getElementById(`${APP_ID}-fulltext`)?.classList.contains('open');
      if (panelOpen && state.fullTextSearchManualStop && input instanceof HTMLInputElement && input.value.trim()) {
        sortFullTextSearchResults();
        setFullTextActivity(`検索を停止しました。途中結果 ${fmtInt(state.fullTextSearchResults.length)}件。`);
      }
      renderFullTextSearchResults();
      updateFullTextSearchControls();

      // If one or more keystrokes/options changes arrived during this scan, execute
      // exactly one new scan using the latest UI state. Rapid typing is therefore
      // coalesced without ever showing a completed result set for stale text.
      const shouldRerun = state.fullTextSearchPending && !state.fullTextSearchManualStop && generation !== state.fullTextSearchGeneration;
      state.fullTextSearchPending = false;
      if (shouldRerun) {
        const latestGeneration = state.fullTextSearchGeneration;
        queueMicrotask(() => {
          if (!state.fullTextSearchRunning && !state.fullTextTransferRunning && !state.fullTextSearchManualStop) {
            void runFullTextSearch(latestGeneration, { manual: false });
          }
        });
      }
    }
  }

  function closeFullTextExportMenus(except = null) {
    closeAnySingleExportMenus(except);
  }

  function renderExpandedFullTextMessages(result, terms, caseSensitive, kanaSensitive, fuzzy) {
    const doc = state.fullTextExpandedDocs.get(result.id);
    if (!doc) return '';
    const indexes = Array.isArray(result.matchingMessageIndexes) ? result.matchingMessageIndexes : [];
    const rows = [];
    for (let n = 0; n < indexes.length; n++) {
      const messageIndex = indexes[n];
      const msg = doc.messages?.[messageIndex];
      if (!msg) continue;
      const role = msg.role === 'user' ? 'user' : 'assistant';
      const roleLabel = role === 'user' ? '自分' : 'GPT';
      const indexLabel = Number.isFinite(Number(msg.index)) ? `#${fmtInt(Number(msg.index) + 1)}` : `#${fmtInt(messageIndex + 1)}`;
      rows.push(`<div class="cgms-ft-fullmatch"><div class="cgms-ft-fullmatch-head"><span class="cgms-ft-role ${role}">${roleLabel}</span><span>${indexLabel}</span>${fuzzy && result.matchKinds?.length ? `<span class="cgms-ft-matchkind">≈ ${cssEscape(result.matchKinds.join('・'))}</span>` : ''}</div><div class="cgms-ft-fullmatch-text">${highlightSearchSnippet(String(msg.text || ''), terms, caseSensitive, kanaSensitive)}</div></div>`);
    }
    return `<div class="cgms-ft-allmatches"><div class="cgms-ft-allmatches-head">一致メッセージ ${fmtInt(rows.length)}件を全文表示</div>${rows.join('')}</div>`;
  }

  async function toggleExpandedFullTextResult(resultId) {
    const id = String(resultId || '');
    if (!id || state.fullTextSearchRunning || state.fullTextTransferRunning || state.fullTextBulkExpandRunning) return;
    if (state.fullTextExpandedResultIds.has(id)) {
      state.fullTextExpandedResultIds.delete(id);
      renderFullTextSearchResults();
      return;
    }
    if (state.fullTextExpandLoading.has(id)) return;
    const generation = state.fullTextSearchGeneration;
    state.fullTextExpandLoading.add(id);
    renderFullTextSearchResults();
    try {
      const scope = await currentFullTextScope();
      const doc = await getFullTextDocument(scope, id);
      if (generation !== state.fullTextSearchGeneration) return;
      if (!doc) {
        toast('このトークの本文DBが見つかりません。本文DB構築/更新を実行してください。', 'warn');
        return;
      }
      state.fullTextExpandedDocs.set(id, doc);
      state.fullTextExpandedResultIds.add(id);
    } catch (err) {
      if (generation !== state.fullTextSearchGeneration) return;
      console.error('[Chat Mass Sorter] Expand matched messages failed:', err);
      toast(`一致メッセージ表示エラー：${err?.message || err}`, 'error');
    } finally {
      if (generation === state.fullTextSearchGeneration) {
        state.fullTextExpandLoading.delete(id);
        renderFullTextSearchResults();
      }
    }
  }

  function renderFullTextSearchResults() {
    const host = document.getElementById(`${APP_ID}-ft-results`);
    if (!host) return;
    const results = state.fullTextSearchResults || [];
    if (!results.length) {
      host.innerHTML = `<div class="cgms-ft-empty">${state.fullTextSearchRunning ? '検索しています…' : state.fullTextSearchTerms?.length ? '表示できる検索結果はありません。' : '検索結果はここに表示されます。'}</div>`;
      updateFullTextBulkExpandButton();
      return;
    }
    const limit = Math.max(25, Number(state.fullTextRenderLimit || FULLTEXT_RENDER_LIMIT_DEFAULT));
    const shown = results.slice(0, limit);
    const terms = state.fullTextSearchHighlightTerms?.length ? state.fullTextSearchHighlightTerms : (state.fullTextSearchTerms || []);
    const cs = state.fullTextSearchCaseSensitive;
    const kanaSensitive = state.fullTextSearchKanaSensitive;
    const fuzzy = state.fullTextSearchMode === 'fuzzy';
    host.innerHTML = shown.map((r, idx) => {
      const matchCount = r.matchingMessageIndexes?.length || 0;
      const previewCount = r.snippets?.length || 0;
      const expanded = state.fullTextExpandedResultIds.has(r.id) && state.fullTextExpandedDocs.has(r.id);
      const loading = state.fullTextExpandLoading.has(r.id);
      const expandButton = matchCount > previewCount || expanded || loading
        ? `<button type="button" class="cgms-ft-expand-matches" data-ft-expand-all="${cssEscape(r.id)}" ${loading || state.fullTextSearchRunning || state.fullTextBulkExpandRunning ? 'disabled' : ''}>${loading ? '読み込み中…' : expanded ? 'プレビューに戻す' : `一致${fmtInt(matchCount)}件を全部表示`}</button>`
        : '';
      const body = expanded
        ? renderExpandedFullTextMessages(r, terms, cs, kanaSensitive, fuzzy)
        : `<div class="cgms-ft-snippets">${(r.snippets || []).map(s => `<div><span class="cgms-ft-role ${s.role}">${s.role === 'user' ? '自分' : 'GPT'}</span>${fuzzy && s.matchLabel ? `<span class="cgms-ft-matchkind">≈ ${cssEscape(s.matchLabel)}</span>` : ''}${highlightSearchSnippet(s.text, terms, cs, kanaSensitive)}</div>`).join('')}</div>`;
      const previewMeta = !expanded && matchCount > previewCount ? ` · プレビュー ${fmtInt(previewCount)} / ${fmtInt(matchCount)}件` : '';
      return `
      <article class="cgms-ft-result">
        <div class="cgms-ft-result-head">
          <a href="${cssEscape(safeConversationUrl(r.url, r.id))}" class="cgms-ft-title">${idx + 1}. ${cssEscape(r.title || '無題のチャット')}</a>
          <div class="cgms-ft-result-actions">
            <b>${fuzzy ? `関連度 ${fmtInt(Math.round(r.relevanceScore || 0))}` : `${fmtInt(r.hitCount)} hit`}</b>
            ${expandButton}
            <details class="cgms-ft-one-export">
              <summary title="このトーク全文をファイル出力">📄 出力</summary>
              <div class="cgms-ft-one-export-menu">
                <button type="button" data-ft-export-one="${cssEscape(r.id)}" data-ft-export-format="md">Markdown</button>
                <button type="button" data-ft-export-one="${cssEscape(r.id)}" data-ft-export-format="txt">TXT</button>
                <button type="button" data-ft-export-one="${cssEscape(r.id)}" data-ft-export-format="json">JSON</button>
                <button type="button" data-ft-export-one="${cssEscape(r.id)}" data-ft-export-format="csv">CSV</button>
              </div>
            </details>
          </div>
        </div>
        <div class="cgms-ft-meta">${cssEscape(sourceLabel(r))} · ${fmtDate(r.updateTime)} · 一致メッセージ ${fmtInt(matchCount)}件${previewMeta}${fuzzy && r.matchKinds?.length ? ` · ${cssEscape(r.matchKinds.join(' / '))}` : ''}</div>
        ${body}
      </article>`;
    }).join('') + (results.length > limit
        ? `<button class="cgms-more" id="${APP_ID}-ft-more">さらに表示（残り ${fmtInt(results.length - limit)}件）</button>`
        : '');
    // Delegate all per-result export clicks through the results container. The
    // live search re-renders partial results often; one handler avoids creating
    // hundreds of short-lived listeners on every refresh.
    host.onclick = e => {
      const target = e.target;
      if (!(target instanceof Element)) return;
      const expandButton = target.closest('[data-ft-expand-all]');
      if (expandButton instanceof HTMLButtonElement) {
        e.preventDefault();
        e.stopPropagation();
        closeFullTextExportMenus();
        void toggleExpandedFullTextResult(expandButton.dataset.ftExpandAll || '');
        return;
      }
      const button = target.closest('[data-ft-export-one]');
      if (!(button instanceof HTMLButtonElement)) return;
      e.preventDefault();
      e.stopPropagation();
      const id = button.dataset.ftExportOne || '';
      const format = button.dataset.ftExportFormat || 'md';
      const details = button.closest('details');
      if (details instanceof HTMLDetailsElement) details.open = false;
      void exportSingleFullTextChat(id, format);
    };
    const more = document.getElementById(`${APP_ID}-ft-more`);
    if (more) more.onclick = () => {
      state.fullTextRenderLimit = limit + 200;
      renderFullTextSearchResults();
    };
    updateFullTextBulkExpandButton();
  }

  async function buildFullTextDatabase({ force = false, auto = false, metadataOverride = null, continuation = false, retryUnavailable = false } = {}) {
    if (auto && !isAutoSyncEnabled()) return false;
    if (state.fullTextTransferRunning) {
      if (!auto) toast('全文DBのバックアップ/復元中です。完了後に実行してください。', 'warn');
      return false;
    }
    if (state.fullTextSearchRunning) {
      if (!auto) toast('全文検索中です。検索を停止してから本文DBを更新してください。', 'warn');
      return false;
    }
    if (state.running && !continuation) {
      if (!auto) toast('同期/解析が進行中です。完了後に本文DBを更新してください。', 'warn');
      return false;
    }
    if (force && !confirm('保存済み本文も含め、対象チャットの本文をすべて再取得します。数時間かかる場合があります。続行しますか？')) return false;

    // An explicit, standalone DB rebuild is not the continuation of a prior
    // sync. Only the automatic follow-up may extend the latest sync summary.
    if (!auto) state.lastSyncSummary = null;

    state.running = true;
    state.autoWork = auto;
    if (!continuation) state.cancelled = false;
    state.progressDone = 0;
    state.progressTotal = 0;
    updateControls();
    updateProgress();

    const locked = continuation ? Boolean(scanLockRelease) : await acquireScanLock();
    if (!locked) {
      state.autoWork = false;
      state.running = false;
      updateControls();
      updateProgress();
      if (!auto) toast('別タブで同期/解析中です。', 'warn');
      return false;
    }

    state.rateLimit = loadRateLimitState();
    if (state.rateLimit.pauseUntil <= Date.now()) clearRateLimitState();

    try {
      if (!refreshScanLock()) throw new CancelledError();
      await ensureAuthContext(!continuation);
      if (!refreshScanLock()) throw new CancelledError();
      const metadata = Array.isArray(metadataOverride)
        ? metadataOverride.slice()
        : auto ? enabledIndexedMetadata() : (await discoverSmartMetadata(false)).metadata;
      state.metadata = metadata;
      state.rows = metadata.map(metaToPendingRow);
      const scope = await currentFullTextScope();
      if (retryUnavailable && !clearUnavailableForRetry(scope)) return false;
      await reconcileStoredMetadataFromIndex(scope, metadata);
      const stored = await getFullTextMetaMap(scope);
      const needs = force ? metadata : metadata.filter(meta => {
        const row = stored.get(meta.id);
        return !isFullTextMetaCurrent(row, meta) && !unavailableFor(meta, scope);
      });
      const excludedAtStart = unavailableCount(metadata, scope);

      state.progressTotal = needs.length;
      diagnosticLog('info', 'build_start', { details: { requested: needs.length },
        note: auto ? '自動構築を開始' : (force ? '強制再取得を開始' : '差分構築を開始') });
      updateProgress();
      await refreshFullTextDbStatus();
      if (!needs.length) {
        if (auto && state.lastSyncSummary) {
          state.lastSyncSummary.unavailable = excludedAtStart;
          setStatus(formatSyncCompletion(state.lastSyncSummary));
        } else {
          setStatus(`本文DB取得対象は完了しています：${fmtInt(metadata.length - excludedAtStart)}件。`);
        }
        setFullTextActivity('本文DB取得対象は完了しています。');
        return true;
      }

      const buildLabel = auto ? '初回本文DB自動構築' : '本文DB構築';
      setStatus(`${buildLabel}：未保存/更新 ${fmtInt(needs.length)}件を低速取得中（約4秒/件・途中保存あり）…`);
      setFullTextActivity(`${buildLabel}中… 0 / ${fmtInt(needs.length)}`);
      let storageFailures = 0;

      for (const meta of needs) {
        if (!refreshScanLock()) break;
        try {
          const { stats, fullTextSaved } = await fetchAnalyzeAndStore(meta);
          state.cache[meta.id] = stats;
          await appendCheckpoint(stats);
          const idx = state.rows.findIndex(x => x.id === meta.id);
          if (idx >= 0) state.rows[idx] = stats;
          if (!fullTextSaved) storageFailures++;
          if (fullTextSaved && auto && state.lastSyncSummary) {
            // Count distinct successfully fetched conversation bodies across
            // regular sync + automatic full-text repair, without double count.
            state.lastSyncSummary.updatedIds.add(meta.id);
          }
        } catch (err) {
          if (state.cancelled || err instanceof CancelledError) throw err;
          console.warn('[Chat Mass Sorter] Full-text build item failed:', meta.id, err);
          // The earlier fetchAnalyzeAndStore() entry includes the exact failure phase.
          // A 403/404 quarantined by that helper is not a repeated build failure.
          if (!unavailableFor(meta, scope)) storageFailures++;
        }
        state.progressDone++;
        if (state.progressDone % 4 === 0 || state.progressDone === state.progressTotal) {
          if (!await persistAll()) throw new Error('統計キャッシュの保存に失敗しました。診断ログを確認してください。');
          updateProgress();
          renderList();
          setFullTextActivity(`${buildLabel}中… ${fmtInt(state.progressDone)} / ${fmtInt(state.progressTotal)}${storageFailures ? `　保存失敗 ${fmtInt(storageFailures)}` : ''}`);
        }
        if (!state.cancelled && state.progressDone < state.progressTotal) await sleep(DETAIL_REQUEST_SPACING_MS);
      }

      if (!await persistAll()) throw new Error('統計キャッシュの保存に失敗しました。診断ログを確認してください。');
      if (!state.cancelled) {
        // Reconcile index presence without deleting any saved body. Chats that
        // vanished from the latest list remain searchable/backed up locally.
        const validIds = new Set(Object.values(state.index || {}).map(x => x?.id).filter(Boolean));
        if (validIds.size) await pruneFullTextScope(scope, validIds);
      }
      // Re-read what actually committed. A zero-exception pass can still leave a
      // single stale entry if the stored metadata differs from the index.
      const after = await getFullTextMetaMap(scope);
      const remaining = metadata.filter(meta =>
        !isFullTextMetaCurrent(after.get(meta.id), meta) && !unavailableFor(meta, scope));
      const excludedAfter = unavailableCount(metadata, scope);
      if (!state.cancelled && remaining.length) {
        for (const meta of remaining.slice(0, 20)) {
          const storedRow = after.get(meta.id);
          diagnosticLog('warn', 'postbuild_stale_or_missing', { meta,
            note: '構築後もこのチャットが最新扱いになりません。項目ごとの一致状況を確認してください。',
            details: {
              storedExists: Boolean(storedRow),
              versionMatch: storedRow?.versionKey === String(meta.update_time || ''),
              titleMatch: String(storedRow?.title || '') === String(meta.title || '無題のチャット'),
              sourceMatch: String(storedRow?.source || 'normal') === String(meta._source || 'normal'),
              projectMatch: String(storedRow?.projectName || '') === String(meta._projectName || ''),
              urlMatch: String(storedRow?.url || '') === String(buildConversationUrl(meta) || ''),
            }
          });
        }
      }
      diagnosticLog(storageFailures || remaining.length ? 'warn' : 'info', 'build_end', {
        details: { requested: needs.length, processed: state.progressDone,
          failures: storageFailures, remaining: remaining.length, excluded: excludedAfter },
        note: state.cancelled ? '中断（既存データは保持）' : '構築処理終了',
      });
      await refreshFullTextDbStatus();
      if (state.cancelled) {
        setStatus(`本文DB構築を停止しました。処理済み ${fmtInt(state.progressDone)}/${fmtInt(state.progressTotal)}件。保存済み本文は保持しています。`);
        setFullTextActivity('本文DB構築を停止しました。次回は未保存分から再開できます。');
      } else if (remaining.length || storageFailures) {
        setStatus(`本文DB構築：今回の取得/保存エラー ${fmtInt(storageFailures)}件、DB未完了 ${fmtInt(remaining.length)}件。診断ログを確認してください。`);
        setFullTextActivity(`本文DB未完了 ${fmtInt(remaining.length)}件。診断ログを確認してください。`);
      } else {
        if (auto && state.lastSyncSummary) {
          state.lastSyncSummary.unavailable = excludedAfter;
          setStatus(formatSyncCompletion(state.lastSyncSummary));
        } else {
          setStatus(`本文DB取得対象は完了：${fmtInt(state.progressDone)}件を処理。`);
        }
        setFullTextActivity('本文DB取得対象は完了しました。');
        if (!auto) toast('全文検索DBを更新しました。');
      }
      return !state.cancelled;
    } catch (err) {
      if (state.cancelled || err instanceof CancelledError) {
        if (!await persistAll()) throw new Error('統計キャッシュの保存に失敗しました。診断ログを確認してください。');
        setStatus('本文DB構築を停止しました。取得済み地点は保存されています。');
      } else {
        console.error('[Chat Mass Sorter] Full-text DB build failed:', err);
        diagnosticLog('error', 'build_global', { err });
        setStatus(`本文DBエラー：${err?.message || err}。診断ログも確認してください。`);
        setFullTextActivity(`本文DBエラー：${err?.message || err}`);
        toast(String(err?.message || err), 'error');
      }
    } finally {
      if (!continuation) {
        releaseScanLock();
        state.running = false;
        state.autoWork = false;
        updateControls();
        updateProgress();
        renderList();
      }
      await refreshFullTextDbStatus().catch(() => {});
    }
  }

  function scheduleStartupFullTextBootstrap(delayMs = 1800) {
    if (!isAutoSyncEnabled() || startupFullTextBootstrapTimer) return;
    const generation = autoSyncGeneration;
    startupFullTextBootstrapTimer = window.setTimeout(() => {
      startupFullTextBootstrapTimer = 0;
      if (generation !== autoSyncGeneration || !isAutoSyncEnabled()) return;
      if (state.running || state.fullTextTransferRunning || state.fullTextSearchRunning) {
        scheduleStartupFullTextBootstrap(2200);
        return;
      }
      // Lock acquisition precedes authentication, index refresh and all DB writes.
      void buildFullTextDatabase({ auto: true }).catch(err => {
        diagnosticLog('error', 'startup_bootstrap', { err });
      });
    }, Math.max(250, Number(delayMs) || 0));
  }

  async function exportFullTextCsv() {
    try {
      const scope = await currentFullTextScope();
      const metas = await getFullTextMeta(scope);
      if (!metas.length) return toast('本文DBが空です。先に構築してください。', 'warn');
      setFullTextActivity(`全文CSVを作成中… 0 / ${fmtInt(metas.length)}`);
      const parts = ['\ufeff', ['conversation_id','title','url','source','project_name','conversation_created_at','conversation_updated_at','message_index','message_id','role','message_created_at','text'].map(csvCell).join(',') + '\r\n'];
      let docs = 0;
      let rows = 0;
      await iterateFullTextDocs(scope, doc => {
        docs++;
        const absUrl = doc.url ? new URL(doc.url, location.origin).href : '';
        for (const msg of doc.messages) {
          parts.push([
            doc.id, doc.title, absUrl, doc.source, doc.projectName || '', fmtIso(doc.createTime), fmtIso(doc.updateTime),
            msg.index, msg.id || '', msg.role, fmtIso(msg.createTime), msg.text,
          ].map(csvCell).join(',') + '\r\n');
          rows++;
        }
        if (docs % 25 === 0) setFullTextActivity(`全文CSVを作成中… ${fmtInt(docs)} / ${fmtInt(metas.length)}　${fmtInt(rows)}メッセージ`);
        return true;
      });
      downloadBlobParts(`chatgpt_fulltext_messages_${filenameStamp()}.csv`, parts, 'text/csv;charset=utf-8');
      setFullTextActivity(`全文CSVを書き出しました：${fmtInt(docs)}チャット / ${fmtInt(rows)}メッセージ。`);
      toast('全文CSVを書き出しました。');
    } catch (err) {
      console.error('[Chat Mass Sorter] Full-text CSV export failed:', err);
      setFullTextActivity(`CSV出力エラー：${err?.message || err}`);
      toast(String(err?.message || err), 'error');
    }
  }

  async function exportFullTextJsonl() {
    try {
      const scope = await currentFullTextScope();
      const metas = await getFullTextMeta(scope);
      if (!metas.length) return toast('本文DBが空です。先に構築してください。', 'warn');
      setFullTextActivity(`全文JSONLを作成中… 0 / ${fmtInt(metas.length)}`);
      const parts = [];
      let docs = 0;
      await iterateFullTextDocs(scope, doc => {
        docs++;
        const out = {
          id: doc.id,
          title: doc.title,
          url: doc.url ? new URL(doc.url, location.origin).href : '',
          source: doc.source,
          project_name: doc.projectName || null,
          created_at: fmtIso(doc.createTime),
          updated_at: fmtIso(doc.updateTime),
          messages: doc.messages.map(msg => ({
            index: msg.index,
            id: msg.id || '',
            role: msg.role,
            created_at: fmtIso(msg.createTime),
            text: msg.text,
          })),
        };
        parts.push(JSON.stringify(out) + '\n');
        if (docs % 25 === 0) setFullTextActivity(`全文JSONLを作成中… ${fmtInt(docs)} / ${fmtInt(metas.length)}`);
        return true;
      });
      downloadBlobParts(`chatgpt_fulltext_${filenameStamp()}.jsonl`, parts, 'application/x-ndjson;charset=utf-8');
      setFullTextActivity(`全文JSONLを書き出しました：${fmtInt(docs)}チャット。`);
      toast('全文JSONLを書き出しました。');
    } catch (err) {
      console.error('[Chat Mass Sorter] Full-text JSONL export failed:', err);
      setFullTextActivity(`JSONL出力エラー：${err?.message || err}`);
      toast(String(err?.message || err), 'error');
    }
  }

  function safeDownloadBasename(value, fallback = 'chat') {
    let name = String(value || '').trim();
    try { name = name.normalize('NFKC'); } catch (_) {}
    name = name
      .replace(/[\\/:*?"<>|\u0000-\u001f]/g, '_')
      .replace(/\s+/g, ' ')
      .replace(/[. ]+$/g, '')
      .trim();
    if (!name) name = fallback;
    return name.slice(0, 120);
  }

  function buildSingleChatExport(doc, format) {
    const absUrl = new URL(safeConversationUrl(doc.url, doc.id), location.origin).href;
    const title = String(doc.title || '無題のチャット');
    const messages = Array.isArray(doc.messages) ? doc.messages : [];
    if (format === 'json') {
      return {
        ext: 'json',
        mime: 'application/json;charset=utf-8',
        text: JSON.stringify({
          id: doc.id,
          title,
          url: absUrl,
          source: doc.source || 'normal',
          project_name: doc.projectName || null,
          created_at: fmtIso(doc.createTime),
          updated_at: fmtIso(doc.updateTime),
          messages: messages.map(msg => ({
            index: msg.index,
            id: msg.id || '',
            role: msg.role,
            created_at: fmtIso(msg.createTime),
            text: msg.text,
          })),
        }, null, 2),
      };
    }
    if (format === 'csv') {
      const lines = [[
        'conversation_id','title','url','source','project_name','conversation_created_at','conversation_updated_at',
        'message_index','message_id','role','message_created_at','text'
      ].map(csvCell).join(',')];
      for (const msg of messages) {
        lines.push([
          doc.id, title, absUrl, doc.source || 'normal', doc.projectName || '', fmtIso(doc.createTime), fmtIso(doc.updateTime),
          msg.index, msg.id || '', msg.role, fmtIso(msg.createTime), msg.text,
        ].map(csvCell).join(','));
      }
      return { ext: 'csv', mime: 'text/csv;charset=utf-8', text: '\ufeff' + lines.join('\r\n') };
    }
    if (format === 'txt') {
      const head = [
        title,
        `URL: ${absUrl}`,
        `作成: ${fmtIso(doc.createTime)}`,
        `更新: ${fmtIso(doc.updateTime)}`,
        '',
      ];
      for (const msg of messages) {
        head.push(`===== ${msg.role === 'user' ? '自分' : 'ChatGPT'} =====`);
        head.push(String(msg.text || ''));
        head.push('');
      }
      return { ext: 'txt', mime: 'text/plain;charset=utf-8', text: head.join('\n') };
    }

    // Markdown is the default because it is easy to read as-is and easy to feed
    // back into ChatGPT or other analysis tools without losing speaker boundaries.
    const md = [
      `# ${title}`,
      '',
      `- URL: ${absUrl}`,
      `- 作成: ${fmtIso(doc.createTime) || '-'}`,
      `- 更新: ${fmtIso(doc.updateTime) || '-'}`,
      '',
      '---',
      '',
    ];
    for (const msg of messages) {
      md.push(`## ${msg.role === 'user' ? '自分' : 'ChatGPT'}`);
      md.push('');
      md.push(String(msg.text || ''));
      md.push('');
    }
    return { ext: 'md', mime: 'text/markdown;charset=utf-8', text: md.join('\n') };
  }

  function singleChatExportMenu({ current = false, id = '' } = {}) {
    const attrs = current
      ? 'data-cgms-export-current="true"'
      : `data-cgms-export-id="${cssEscape(String(id))}"`;
    return `<details class="cgms-ft-one-export cgms-list-export">
      <summary title="このトークの自分とGPTの全文をファイル出力">📄 出力</summary>
      <div class="cgms-ft-one-export-menu">
        <button type="button" ${attrs} data-cgms-export-format="md">Markdown</button>
        <button type="button" ${attrs} data-cgms-export-format="txt">TXT</button>
        <button type="button" ${attrs} data-cgms-export-format="json">JSON</button>
        <button type="button" ${attrs} data-cgms-export-format="csv">CSV</button>
      </div>
    </details>`;
  }

  // The current conversation is determined at click time, not at buildUI time.
  // ChatGPT navigates between /c/... and /g/<GPT-or-project>/c/... without a full reload.
  function currentPageConversationId(pathname = location.pathname) {
    const match = String(pathname).match(/^\/(?:g\/[^/]+\/)?c\/([^/]+)\/?$/);
    if (!match) return null;
    try {
      const id = decodeURIComponent(match[1]);
      return isSafeConversationId(id) ? id : null;
    } catch (_) {
      return null;
    }
  }

  function closeAnySingleExportMenus(except = null) {
    document.querySelectorAll(
      `#${APP_ID}-panel details.cgms-ft-one-export[open], #${APP_ID}-fulltext details.cgms-ft-one-export[open]`
    ).forEach(el => {
      if (el instanceof HTMLDetailsElement && el !== except) el.open = false;
    });
  }

  async function exportSingleFullTextChat(conversationId, format = 'md') {
    const id = String(conversationId || '');
    if (!id) return;
    try {
      const scope = await currentFullTextScope();
      const doc = await getFullTextDocument(scope, id);
      if (!doc) return toast('このトークはまだ全文DBに保存されていません。本文検索の「本文DB構築/更新」で取得後に出力してください。', 'warn');
      const normalizedFormat = ['md', 'txt', 'json', 'csv'].includes(format) ? format : 'md';
      const built = buildSingleChatExport(doc, normalizedFormat);
      const base = safeDownloadBasename(doc.title, `chat_${id.slice(0, 8)}`);
      downloadTextFile(`${base}_${id.slice(0, 8)}.${built.ext}`, built.text, built.mime);
      toast(`「${String(doc.title || '無題のチャット').slice(0, 40)}」を ${built.ext.toUpperCase()} で書き出しました。`);
    } catch (err) {
      console.error('[Chat Mass Sorter] Single chat export failed:', err);
      toast(`トーク出力エラー：${err?.message || err}`, 'error');
    }
  }

  async function exportFullTextSearchResultsCsv() {
    const results = state.fullTextSearchResults || [];
    if (!results.length) return toast('出力できる検索結果がありません。', 'warn');
    try {
      const scope = await currentFullTextScope();
      const parts = ['﻿', ['conversation_id','title','url','source','project_name','conversation_updated_at','search_mode','chat_hit_count','relevance_score','match_types','message_index','role','message_created_at','message_text'].map(csvCell).join(',') + '\r\n'];
      let rows = 0;
      for (let ri = 0; ri < results.length; ri++) {
        const r = results[ri];
        const doc = await getFullTextDocument(scope, r.id);
        if (!doc) continue;
        const absUrl = doc.url ? new URL(doc.url, location.origin).href : '';
        for (const index of r.matchingMessageIndexes || []) {
          const msg = doc.messages[index];
          if (!msg) continue;
          parts.push([doc.id, doc.title, absUrl, doc.source, doc.projectName || '', fmtIso(doc.updateTime), state.fullTextSearchMode || 'literal', r.hitCount, Math.round(r.relevanceScore || r.hitCount || 0), (r.matchKinds || []).join(' / '), msg.index, msg.role, fmtIso(msg.createTime), msg.text].map(csvCell).join(',') + '\r\n');
          rows++;
        }
        if (ri % 25 === 0) setFullTextActivity(`検索結果CSVを作成中… ${fmtInt(ri + 1)} / ${fmtInt(results.length)}`);
      }
      downloadBlobParts(`chatgpt_fulltext_search_${filenameStamp()}.csv`, parts, 'text/csv;charset=utf-8');
      setFullTextActivity(`検索結果CSVを書き出しました：${fmtInt(results.length)}チャット / ${fmtInt(rows)}一致メッセージ。`);
      toast('検索結果CSVを書き出しました。');
    } catch (err) {
      console.error('[Chat Mass Sorter] Search result export failed:', err);
      setFullTextActivity(`検索結果出力エラー：${err?.message || err}`);
      toast(String(err?.message || err), 'error');
    }
  }

  async function clearFullTextDatabase() {
    if (state.fullTextTransferRunning) return toast('全文DBのバックアップ/復元中は削除できません。', 'warn');
    if (state.fullTextSearchRunning) return toast('全文検索中は全文DBを削除できません。検索を停止してください。', 'warn');
    if (state.running) return toast('同期/本文取得中は全文DBを削除できません。', 'warn');
    if (!confirm('このアカウント/ワークスペース用にローカル保存した全文検索DBと過去版履歴を削除しますか？ これは明示的な完全削除です。ChatGPT本体の会話は削除されません。')) return;
    state.fullTextTransferRunning = true;
    updateControls();
    let locked = false;
    try {
      locked = await acquireScanLock();
      if (!locked) return toast('別タブで取得/復元中、または排他制御が利用できません。', 'warn');
      const scope = await currentFullTextScope();
      const deleted = await deleteFullTextScope(scope);
      state.fullTextSearchResults = [];
      renderFullTextSearchResults();
      await refreshFullTextDbStatus();
      setFullTextActivity(`全文DBを削除しました：${fmtInt(deleted)}件。`);
      toast('全文検索DBを削除しました。');
    } catch (err) {
      toast(String(err?.message || err), 'error');
    } finally {
      if (locked) releaseScanLock();
      state.fullTextTransferRunning = false;
      updateControls();
    }
  }

  function openFullTextPanel({ diagnostics = false } = {}) {
    const overlay = document.getElementById(`${APP_ID}-fulltext`);
    if (!overlay) return;
    // The search view and diagnostic view share one overlay, but they must NOT
    // share the expandable log's open state. <details> normally retains its
    // state across closing and reopening its parent dialog.
    const details = document.getElementById(`${APP_ID}-ft-diagnostics`);
    if (details instanceof HTMLDetailsElement) details.open = diagnostics;
    // Expand diagnostics into the available dialog height; its header becomes
    // a dedicated scroll container rather than growing beyond the viewport.
    overlay.classList.toggle('diagnostics-view', diagnostics);
    const scrollHead = overlay.querySelector('.cgms-ft-head');
    if (scrollHead instanceof HTMLElement) scrollHead.scrollTop = 0;
    state.fullTextSearchManualStop = false;
    overlay.classList.add('open');
    if (diagnostics) {
      refreshDiagnosticPreview();
      void populateRecapDiagnosticSuggestions();
    }
    refreshFullTextDbStatus();
    if (!diagnostics) {
      setTimeout(() => {
        if (overlay.classList.contains('open') && !(details instanceof HTMLDetailsElement && details.open)) {
          document.getElementById(`${APP_ID}-ft-query`)?.focus();
        }
      }, 20);
    }
  }

  function closeFullTextPanel() {
    // Closing the panel is a real cancellation boundary. Any pending live-search
    // generation is invalidated, every per-result export menu is closed, and the
    // query/results are cleared so reopening always starts from a clean search box.
    state.fullTextSearchGeneration++;
    state.fullTextSearchPending = false;
    state.fullTextSearchManualStop = true;
    if (state.fullTextSearchRunning) state.fullTextSearchCancelled = true;
    closeFullTextExportMenus();
    const input = document.getElementById(`${APP_ID}-ft-query`);
    if (input instanceof HTMLInputElement) input.value = '';
    updateFullTextQueryResetButton();
    state.fullTextSearchResults = [];
    state.fullTextSearchTerms = [];
    state.fullTextSearchHighlightTerms = [];
    state.fullTextRenderLimit = FULLTEXT_RENDER_LIMIT_DEFAULT;
    resetFullTextExpandedResults();
    renderFullTextSearchResults();
    setFullTextActivity('検索語を入力すると、その場で検索結果を更新します。');
    updateFullTextSearchControls();
    const details = document.getElementById(`${APP_ID}-ft-diagnostics`);
    if (details instanceof HTMLDetailsElement) details.open = false;
    document.getElementById(`${APP_ID}-fulltext`)?.classList.remove('open', 'diagnostics-view');
  }

  function exportCsv() {
    if (!state.rows.length) {
      toast('CSVに出力できる取得結果がまだありません', 'warn');
      return;
    }

    const rows = [...state.rows].sort((a, b) => (Number(b.massRaw ?? -1) - Number(a.massRaw ?? -1)));
    const headers = [
      'id', 'title', 'url', 'source', 'project_name', 'status', 'cached',
      'created_at', 'updated_at', 'scanned_at', 'mass_raw',
      'total_chars', 'user_chars', 'assistant_chars',
      'visible_messages', 'user_messages', 'assistant_messages', 'turns',
      'attachments', 'code_blocks', 'artifact_count', 'tool_nodes',
      'longest_message', 'error'
    ];

    const lines = [headers.map(csvCell).join(',')];
    for (const r of rows) {
      const failed = r.massRaw === -1 || Boolean(r.error);
      const scanned = Number.isFinite(r.massRaw) && r.massRaw >= 0;
      const status = scanned ? 'scanned' : failed ? 'failed' : 'pending';
      const absUrl = r.url ? new URL(r.url, location.origin).href : '';
      const values = [
        r.id || '', r.title || '', absUrl, r.source || '', r.projectName || '', status,
        (state.cache?.[r.id] && state.cache[r.id].versionKey === r.versionKey) ? 'yes' : 'no', fmtIso(r.createTime), fmtIso(r.updateTime), fmtIso(r.scannedAt),
        scanned ? r.massRaw : '',
        scanned ? r.totalChars : '', scanned ? r.userChars : '', scanned ? r.assistantChars : '',
        scanned ? r.visibleMessages : '', scanned ? r.userMessages : '', scanned ? r.assistantMessages : '',
        scanned ? r.turns : '', scanned ? r.attachments : '', scanned ? r.codeBlocks : '',
        scanned ? r.artifactCount : '', scanned ? r.toolNodes : '', scanned ? r.longestMessage : '',
        r.error || ''
      ];
      lines.push(values.map(csvCell).join(','));
    }

    const stamp = filenameStamp();
    // UTF-8 BOM keeps Japanese titles readable in Excel while remaining easy for ChatGPT/Python to ingest.
    downloadTextFile(`chatgpt_mass_sorter_${stamp}.csv`, '\ufeff' + lines.join('\r\n'), 'text/csv;charset=utf-8');
    const scannedCount = rows.filter(r => Number.isFinite(r.massRaw) && r.massRaw >= 0).length;
    toast(`CSVを書き出しました：${fmtInt(rows.length)}件（解析済み ${fmtInt(scannedCount)}件）`);
  }

  function normalizeTime(v) {
    if (!v) return 0;
    if (typeof v === 'number') return v > 10_000_000_000 ? v : v * 1000;
    const t = Date.parse(v);
    return Number.isFinite(t) ? t : 0;
  }

  function cssEscape(s) {
    return String(s).replace(/[&<>'"]/g, c => ({
      '&': '&amp;', '<': '&lt;', '>': '&gt;', "'": '&#39;', '"': '&quot;'
    })[c]);
  }

  async function getSession(force = false) {
    if (!force && state.token) return { token: state.token };
    const res = await fetch(new URL('/api/auth/session', location.origin).href, { credentials: 'include', cache: 'no-store' });
    if (!res.ok) throw new Error(`ログイン情報の取得に失敗しました (${res.status})`);
    const s = await res.json();
    const token = s?.accessToken;
    if (!token) throw new Error('ChatGPTのアクセストークンを取得できませんでした。ページを再読み込みして再試行してください。');
    state.token = token;
    // Scope the local full-text corpus by login identity. Prefer the stable user id;
    // email is only a fallback and never leaves this browser's IndexedDB.
    state.userScope = String(s?.user?.id || s?.user?.email || s?.account?.id || 'default-user');
    if (force) {
      state.accountId = null;
      state.authContextReady = false;
    }
    return { token: state.token };
  }

  function getCookie(key) {
    const m = document.cookie.match(new RegExp(`(^|;)\\s*${key}\\s*=\\s*([^;]+)`));
    return m?.pop() || '';
  }

  async function resolveCurrentAccountId(force = false) {
    await getSession(force);
    if (!force && state.authContextReady) return state.accountId;

    // Match the known-good Exporter exactly: only send Chatgpt-Account-Id when
    // ChatGPT itself has selected a workspace via the _account cookie.
    // Do not guess an account id from /api/auth/session for personal workspaces.
    state.accountId = null;
    state.authContextReady = true;
    const workspaceId = getCookie('_account');
    if (!workspaceId) return null;

    try {
      const response = await fetch(new URL('/backend-api/accounts/check/v4-2023-04-27', location.origin).href, {
        credentials: 'include',
        cache: 'no-store',
        headers: {
          Authorization: `Bearer ${state.token}`,
          'X-Authorization': `Bearer ${state.token}`,
        },
      });
      if (!response.ok) {
        console.warn(`[Chat Mass Sorter] accounts/check failed (${response.status}); continuing without Chatgpt-Account-Id`);
        return null;
      }
      const data = await response.json();
      const account = data?.accounts?.[workspaceId];
      state.accountId = account?.account?.account_id || null;
      return state.accountId;
    } catch (err) {
      console.warn('[Chat Mass Sorter] accounts/check failed; continuing without Chatgpt-Account-Id', err);
      return null;
    }
  }

  async function ensureAuthContext(force = false) {
    await getSession(force);
    await resolveCurrentAccountId(force);
  }

  function authHeaders() {
    const h = {
      Authorization: `Bearer ${state.token}`,
      'X-Authorization': `Bearer ${state.token}`,
    };
    if (state.accountId) h['Chatgpt-Account-Id'] = state.accountId;
    return h;
  }

  class RateLimitError extends Error {
    constructor(retryAfterHeader) {
      super('Too Many Requests (429)');
      this.name = 'RateLimitError';
      this.retryAfterMs = parseRetryAfterMs(retryAfterHeader);
    }
  }

  class CancelledError extends Error {
    constructor() {
      super('ユーザー操作により停止しました');
      this.name = 'CancelledError';
    }
  }

  const RATE_LIMIT_HEADERS = [
    'retry-after',
    'x-ratelimit-limit-requests',
    'x-ratelimit-remaining-requests',
    'x-ratelimit-reset-requests',
    'x-ratelimit-limit-tokens',
    'x-ratelimit-remaining-tokens',
    'x-ratelimit-reset-tokens',
  ];

  function parseRetryAfterMs(value) {
    if (value == null || value === '') return 30_000;
    const secs = Number.parseFloat(value);
    if (Number.isFinite(secs) && secs > 0) return Math.ceil(secs * 1000);
    const dateMs = Date.parse(value);
    if (Number.isFinite(dateMs)) return Math.max(1000, dateMs - Date.now());
    return 30_000;
  }

  function logRateLimitHeaders(response) {
    const found = {};
    for (const name of RATE_LIMIT_HEADERS) {
      const value = response.headers.get(name);
      if (value != null) found[name] = value;
    }
    if (Object.keys(found).length) {
      console.info('[Chat Mass Sorter] Rate-limit headers:', found);
    }
  }

  async function waitForGlobalRateLimit() {
    while (!state.cancelled && refreshScanLock()) {
      const remaining = state.rateLimit.pauseUntil - Date.now();
      if (remaining <= 0) {
        // Do not reset the local apiFetch() retry tier here; only clear the persisted
        // wall-clock pause. If the same request immediately gets another 429, apiFetch
        // escalates from 5 -> 15 -> 30 minutes as intended.
        state.rateLimit.pauseUntil = 0;
        saveRateLimitState();
        return;
      }
      setRateLimitStatus(state.rateLimit.currentPath, Math.ceil(remaining / 1000));
      await sleep(Math.min(1000, remaining));
    }
    throw new CancelledError();
  }

  async function apiFetch(path, options = {}) {
    const requestedMethod = String(options.method || 'GET').toUpperCase();
    if (requestedMethod !== 'GET' && requestedMethod !== 'HEAD') {
      throw new Error(`安全のため読み取り以外のHTTPメソッドを拒否しました: ${requestedMethod}`);
    }

    let authRetries = 0;
    let transientRetries = 0;
    let rateRetries = state.rateLimit.currentPath === path
      ? Math.max(0, Number(state.rateLimit.consecutive429 || 0))
      : 0;

    while (!state.cancelled) {
      await waitForGlobalRateLimit();
      if (!refreshScanLock()) throw new CancelledError();
      await ensureAuthContext(false);
      if (!refreshScanLock()) throw new CancelledError();
      const headers = { ...authHeaders(), ...(options.headers || {}) };
      let res;

      try {
        res = await fetch(new URL(path, location.origin).href, {
          credentials: 'include',
          cache: 'no-store',
          ...options,
          method: requestedMethod,
          headers,
        });
      } catch (err) {
        transientRetries++;
        if (transientRetries > MAX_TRANSIENT_RETRIES) throw err;
        const waitMs = Math.min(30_000, 1200 * (2 ** (transientRetries - 1)));
        console.warn(`[Chat Mass Sorter] Network error. Retry ${transientRetries}/${MAX_TRANSIENT_RETRIES} in ${waitMs}ms`, err);
        await sleep(waitMs);
        continue;
      }

      logRateLimitHeaders(res);

      if (res.status === 401 && authRetries < 1) {
        authRetries++;
        await ensureAuthContext(true);
        continue;
      }

      if (res.status === 429) {
        const error = new RateLimitError(res.headers.get('retry-after'));
        rateRetries++;
        state.rateLimit.consecutive429 = rateRetries;
        state.rateLimit.currentPath = path;

        const tier = RATE_LIMIT_PAUSE_STEPS_MS[Math.min(rateRetries - 1, RATE_LIMIT_PAUSE_STEPS_MS.length - 1)];
        const pauseMs = Math.max(error.retryAfterMs, tier);
        state.rateLimit.pauseUntil = Math.max(state.rateLimit.pauseUntil, Date.now() + pauseMs);
        saveRateLimitState();
        console.warn(`[Chat Mass Sorter] Rate limited (429) at ${path}. Long-haul pause ${Math.round(pauseMs / 60000)} min (429 #${rateRetries}; retry continues indefinitely until Stop)`, {
          retryAfter: res.headers.get('retry-after'),
          accountHeader: Boolean(state.accountId),
        });
        await waitForGlobalRateLimit();
        continue;
      }

      if (res.status >= 500 && transientRetries < MAX_TRANSIENT_RETRIES) {
        transientRetries++;
        const waitMs = Math.min(30_000, 1200 * (2 ** (transientRetries - 1)));
        console.warn(`[Chat Mass Sorter] HTTP ${res.status}. Retry ${transientRetries}/${MAX_TRANSIENT_RETRIES} in ${waitMs}ms`);
        await sleep(waitMs);
        continue;
      }

      if (!res.ok) {
        const body = await res.text().catch(() => '');
        const httpError = Object.assign(new Error(`${path} → HTTP ${res.status}${body ? `: ${body.slice(0, 180)}` : ''}`), { httpStatus: res.status });
        throw httpError;
      }

      // Any successful API response proves the current cooldown has cleared.
      clearRateLimitState();
      return res;
    }

    throw new CancelledError();
  }

  async function fetchNormalConversations(isArchived = false) {
    const all = [];
    let offset = 0;
    while (!state.cancelled) {
      const qs = new URLSearchParams({
        offset: String(offset),
        limit: String(PAGE_SIZE),
        order: 'updated',
        is_archived: String(Boolean(isArchived)),
      });
      const res = await apiFetch(`/backend-api/conversations?${qs}`);
      const data = await res.json();
      const items = Array.isArray(data?.items) ? data.items : [];
      all.push(...items.map(x => ({ ...x, _source: isArchived ? 'archived' : 'normal' })));
      if (items.length < PAGE_SIZE || all.length >= Number(data?.total || Infinity)) break;
      offset += items.length;
      await sleep(REQUEST_SPACING_MS);
    }
    return all;
  }

  function compactMeta(item, source = null, projectName = null) {
    if (!item?.id) return null;
    return {
      id: item.id,
      title: item.title || '無題のチャット',
      update_time: item.update_time || null,
      create_time: item.create_time || null,
      gizmo_id: item.gizmo_id || null,
      conversation_template_id: item.conversation_template_id || null,
      _source: source || item._source || 'normal',
      _projectName: projectName || item._projectName || null,
    };
  }

  function metadataChanged(meta) {
    const old = state.index?.[meta.id];
    if (!old) return true;
    // update_time is the important cursor signal. Source labels can legitimately
    // differ between the normal list and Project list for the same conversation.
    return String(old.update_time || '') !== String(meta.update_time || '');
  }

  async function fetchNormalDelta(isArchived = false) {
    const all = [];
    let offset = 0;
    const cutoff = Math.max(0, Number(state.sync.lastSyncAt || 0) - DELTA_OVERLAP_MS);
    while (!state.cancelled) {
      const qs = new URLSearchParams({
        offset: String(offset),
        limit: String(PAGE_SIZE),
        order: 'updated',
        is_archived: String(Boolean(isArchived)),
      });
      const res = await apiFetch(`/backend-api/conversations?${qs}`);
      const data = await res.json();
      const items = (Array.isArray(data?.items) ? data.items : []).map(x => ({ ...x, _source: isArchived ? 'archived' : 'normal' }));
      all.push(...items);
      if (items.length < PAGE_SIZE) break;

      const pageHasChange = items.some(metadataChanged);
      const oldest = Math.min(...items.map(x => normalizeTime(x.update_time) || Infinity));
      // Conversations are returned newest-first. Once a whole page is unchanged and
      // older than the previous sync (with overlap), older pages cannot contain a
      // newly updated conversation for this sync window.
      if (cutoff && oldest <= cutoff && !pageHasChange) break;
      offset += items.length;
      await sleep(REQUEST_SPACING_MS);
    }
    return all;
  }

  async function fetchProjects() {
    const projects = [];
    let cursor = null;
    let first = true;
    while (!state.cancelled) {
      const qs = new URLSearchParams({ owned_only: 'true', conversations_per_gizmo: '0' });
      if (!first && cursor) qs.set('cursor', cursor);
      const res = await apiFetch(`/backend-api/gizmos/snorlax/sidebar?${qs}`);
      const data = await res.json();
      const items = Array.isArray(data?.items) ? data.items : [];
      for (const item of items) {
        const g = item?.gizmo?.gizmo || item?.gizmo;
        if (g?.id?.startsWith('g-p-')) {
          projects.push({ id: g.id, name: g?.display?.name || g?.name || '名称未設定プロジェクト' });
        }
      }
      cursor = data?.cursor || null;
      first = false;
      if (!cursor) break;
      await sleep(REQUEST_SPACING_MS);
    }
    return projects;
  }

  async function fetchProjectConversations(project) {
    const all = [];
    let cursor = '0';
    while (!state.cancelled) {
      const qs = new URLSearchParams({ cursor: String(cursor) });
      const res = await apiFetch(`/backend-api/gizmos/${encodeURIComponent(project.id)}/conversations?${qs}`);
      const data = await res.json();
      const items = Array.isArray(data?.items) ? data.items : [];
      all.push(...items.map(x => ({
        ...x,
        gizmo_id: x?.gizmo_id || project.id,
        _source: 'project',
        _projectName: project.name,
      })));
      cursor = data?.cursor || null;
      if (!cursor) break;
      await sleep(REQUEST_SPACING_MS);
    }
    return all;
  }

  async function fetchProjectDelta(project) {
    const all = [];
    let cursor = '0';
    const cutoff = Math.max(0, Number(state.sync.lastSyncAt || 0) - DELTA_OVERLAP_MS);
    while (!state.cancelled) {
      const qs = new URLSearchParams({ cursor: String(cursor) });
      const res = await apiFetch(`/backend-api/gizmos/${encodeURIComponent(project.id)}/conversations?${qs}`);
      const data = await res.json();
      const items = (Array.isArray(data?.items) ? data.items : []).map(x => ({
        ...x,
        gizmo_id: x?.gizmo_id || project.id,
        _source: 'project',
        _projectName: project.name,
      }));
      all.push(...items);
      const nextCursor = data?.cursor || null;
      if (!nextCursor) break;

      const pageHasChange = items.some(metadataChanged);
      const oldest = items.length ? Math.min(...items.map(x => normalizeTime(x.update_time) || Infinity)) : 0;
      if (cutoff && oldest && oldest <= cutoff && !pageHasChange) break;
      cursor = nextCursor;
      await sleep(REQUEST_SPACING_MS);
    }
    return all;
  }

  function mergeIndexedRecord(old, incoming) {
    const now = Date.now();
    const titleHistory = mergeTitleHistory(old?._titleHistory, old?.title, incoming?.title);
    return {
      ...(old || {}),
      ...incoming,
      _titleHistory: titleHistory,
      _availability: 'available',
      _lastSeenAt: now,
      _missingSince: null,
    };
  }

  function replaceIndexSource(source, items) {
    const keep = new Set(items.map(x => x.id));
    const now = Date.now();
    // Preservation-first: absence from a fresh server list is metadata, not a
    // deletion command. Keep the old index row/title history and mark it missing.
    for (const [id, old] of Object.entries(state.index || {})) {
      if (old?._source === source && !keep.has(id)) {
        state.index[id] = {
          ...old,
          _availability: 'not_listed',
          _missingSince: old._missingSince || now,
        };
      }
    }
    for (const item of items) {
      const c = compactMeta(item);
      if (!c) continue;
      state.index[c.id] = mergeIndexedRecord(state.index[c.id], c);
    }
  }

  function mergeIndex(items) {
    for (const item of items) {
      const c = compactMeta(item);
      if (!c) continue;
      state.index[c.id] = mergeIndexedRecord(state.index[c.id], c);
    }
  }

  function isSourceEnabled(meta) {
    const source = meta?._source || meta?.source || 'normal';
    if (source === 'project' && !state.settings.includeProjects) return false;
    if (source === 'archived' && !state.settings.includeArchived) return false;
    return true;
  }

  function enabledIndexedMetadata() {
    return Object.values(state.index || {}).filter(isSourceEnabled);
  }

  function rebuildRowsFromIndex() {
    const hasIndex = Object.keys(state.index || {}).length > 0;
    if (hasIndex) {
      state.metadata = enabledIndexedMetadata();
      state.rows = state.metadata.map(metaToPendingRow);
    } else {
      state.metadata = [];
      state.rows = Object.values(state.cache || {}).filter(x => x?.id && isSourceEnabled(x));
    }
    renderList();
  }

  async function discoverSmartMetadata(fullReconcile = false) {
    const touched = [];
    let syncIncomplete = false;
    const previousLastSyncAt = Number(state.sync.lastSyncAt || 0);

    if (fullReconcile || !state.sync.normalBaseline) {
      setStatus(state.sync.normalBaseline ? '通常チャットを完全照合中…' : '初回：通常チャット全件の索引を作成中…');
      const items = await fetchNormalConversations(false);
      if (state.cancelled) mergeIndex(items); else replaceIndexSource('normal', items);
      touched.push(...items);
      if (!state.cancelled) state.sync.normalBaseline = true;
    } else {
      setStatus('通常チャットの差分を確認中…');
      const items = await fetchNormalDelta(false);
      mergeIndex(items);
      touched.push(...items);
    }

    if (state.settings.includeArchived && !state.cancelled) {
      if (fullReconcile || !state.sync.archivedBaseline) {
        setStatus(state.sync.archivedBaseline ? 'アーカイブを完全照合中…' : '初回：アーカイブ全件の索引を作成中…');
        const items = await fetchNormalConversations(true);
        if (state.cancelled) mergeIndex(items); else replaceIndexSource('archived', items);
        touched.push(...items);
        if (!state.cancelled) state.sync.archivedBaseline = true;
      } else {
        setStatus('アーカイブの差分を確認中…');
        const items = await fetchNormalDelta(true);
        mergeIndex(items);
        touched.push(...items);
      }
    }

    if (state.settings.includeProjects && !state.cancelled) {
      setStatus('Project一覧を確認中…');
      try {
        const projects = await fetchProjects();
        const allProjectItems = [];
        let projectFetchFailed = false;
        let idx = 0;
        for (const project of projects) {
          if (state.cancelled) break;
          idx++;
          const hasBaseline = Boolean(state.sync.projectBaselines?.[project.id]);
          const fullThisProject = fullReconcile || !hasBaseline;
          setStatus(`${fullThisProject ? 'Project索引作成' : 'Project差分確認'} ${idx}/${projects.length}：${project.name}`);
          try {
            const items = fullThisProject
              ? await fetchProjectConversations(project)
              : await fetchProjectDelta(project);
            allProjectItems.push(...items);
            touched.push(...items);
            if (!state.sync.projectBaselines) state.sync.projectBaselines = {};
            if (!state.cancelled) state.sync.projectBaselines[project.id] = true;
          } catch (err) {
            projectFetchFailed = true;
            syncIncomplete = true;
            console.warn('[Chat Mass Sorter] project fetch failed:', project, err);
          }
        }
        if (fullReconcile && !state.cancelled && !projectFetchFailed) {
          // A completed full reconciliation can safely remove stale Project rows.
          replaceIndexSource('project', allProjectItems);
          const live = new Set(projects.map(p => p.id));
          for (const id of Object.keys(state.sync.projectBaselines || {})) {
            if (!live.has(id)) delete state.sync.projectBaselines[id];
          }
        } else {
          mergeIndex(allProjectItems);
        }
      } catch (err) {
        syncIncomplete = true;
        console.warn('[Chat Mass Sorter] project discovery failed:', err);
        toast('Project差分の取得に失敗しました。通常チャットの同期は続行します。', 'warn');
      }
    }

    const shouldAdvanceSyncCursor = !state.cancelled && !syncIncomplete;
    state.sync.lastSyncAt = shouldAdvanceSyncCursor ? Date.now() : previousLastSyncAt;
    const committed = await persistAll();
    if (!committed) {
      state.sync.lastSyncAt = previousLastSyncAt;
      // Stop BEFORE repeating body retrieval. A retry is only useful when the
      // durable index/cursor can actually be committed, never when storage failed.
      throw new Error('統計DBへの保存に失敗しました。本文の再取得は実行していません。診断ログを確認してください。');
    }
    if (syncIncomplete) {
      console.warn('[Chat Mass Sorter] Project discovery incomplete; cursor retained for next attempt.');
    }
    return { metadata: enabledIndexedMetadata(), touched };
  }

  async function discoverAllMetadata() {
    setStatus('チャット一覧を取得中…');
    const chunks = [await fetchNormalConversations(false)];
    if (state.settings.includeArchived && !state.cancelled) {
      setStatus('アーカイブ済みチャットも取得中…');
      chunks.push(await fetchNormalConversations(true));
    }

    if (state.settings.includeProjects && !state.cancelled) {
      setStatus('プロジェクト一覧を取得中…');
      try {
        const projects = await fetchProjects();
        let idx = 0;
        for (const project of projects) {
          if (state.cancelled) break;
          idx++;
          setStatus(`プロジェクトを取得中… ${idx}/${projects.length}：${project.name}`);
          try {
            chunks.push(await fetchProjectConversations(project));
          } catch (err) {
            console.warn('[Chat Mass Sorter] project fetch failed:', project, err);
          }
        }
      } catch (err) {
        console.warn('[Chat Mass Sorter] project discovery failed:', err);
        toast('プロジェクト一覧の取得に失敗したため、通常チャットのみ続行します。', 'warn');
      }
    }

    const dedup = new Map();
    for (const item of chunks.flat()) {
      if (!item?.id) continue;
      const prev = dedup.get(item.id);
      if (!prev || normalizeTime(item.update_time) >= normalizeTime(prev.update_time)) {
        dedup.set(item.id, { ...prev, ...item });
      }
    }
    return [...dedup.values()];
  }

  function buildConversationUrl(meta) {
    const id = meta.id;
    const gid = meta.gizmo_id || meta.conversation_template_id || meta.gizmoId;
    if (typeof gid === 'string' && gid.startsWith('g-p-')) {
      return `/g/${gid}/c/${id}`;
    }
    return `/c/${id}`;
  }

  function activeBranch(conv) {
    const mapping = conv?.mapping || {};
    let nodeId = conv?.current_node;
    const out = [];
    const seen = new Set();

    if (nodeId && mapping[nodeId]) {
      while (nodeId && mapping[nodeId] && !seen.has(nodeId)) {
        seen.add(nodeId);
        const node = mapping[nodeId];
        out.push(node);
        nodeId = node?.parent || null;
      }
      out.reverse();
      return out;
    }

    return Object.values(mapping)
      .filter(Boolean)
      .sort((a, b) => normalizeTime(a?.message?.create_time) - normalizeTime(b?.message?.create_time));
  }

  function isHiddenMessage(msg) {
    const md = msg?.metadata || {};
    const ct = String(msg?.content?.content_type || '').toLowerCase();
    if (md?.is_visually_hidden_from_conversation) return true;
    if (md?.is_hidden) return true;
    if (['thoughts', 'reasoning', 'reasoning_recap'].includes(ct)) return true;
    return false;
  }

  function visibleTextFromContent(content) {
    if (!content) return '';
    const chunks = [];
    if (typeof content.text === 'string') chunks.push(content.text);
    if (typeof content.result === 'string' && content.content_type === 'code') chunks.push(content.result);
    const parts = Array.isArray(content.parts) ? content.parts : [];
    for (const part of parts) {
      if (typeof part === 'string') {
        chunks.push(part);
        continue;
      }
      if (!part || typeof part !== 'object') continue;
      if (typeof part.text === 'string') chunks.push(part.text);
      else if (typeof part.content === 'string') chunks.push(part.content);
      else if (typeof part.caption === 'string') chunks.push(part.caption);
    }
    return chunks.join('\n');
  }

  function collectFileRefs(obj, refs, depth = 0) {
    if (!obj || depth > 5) return;
    if (typeof obj === 'string') {
      const re = /(?:file-service|sediment):\/\/(file[-_][A-Za-z0-9_-]+)|\b(file-[A-Za-z0-9_-]{8,})\b/g;
      let m;
      while ((m = re.exec(obj))) refs.add(m[1] || m[2]);
      return;
    }
    if (Array.isArray(obj)) {
      for (const x of obj) collectFileRefs(x, refs, depth + 1);
      return;
    }
    if (typeof obj !== 'object') return;

    for (const [k, v] of Object.entries(obj)) {
      const key = k.toLowerCase();
      if ((key === 'file_id' || key === 'asset_pointer' || key === 'fileid') && typeof v === 'string') {
        refs.add(v.replace(/^.*:\/\//, ''));
      } else if (['attachments', 'files', 'content_references', 'parts'].includes(key)) {
        collectFileRefs(v, refs, depth + 1);
      }
    }
  }

  function analyzeConversation(conv, meta) {
    const branch = activeBranch(conv);
    let totalChars = 0;
    let userChars = 0;
    let assistantChars = 0;
    let userMessages = 0;
    let assistantMessages = 0;
    let toolNodes = 0;
    let codeBlocks = 0;
    let artifactCount = 0;
    let longestMessage = 0;
    let userTurnCount = 0;
    let lastVisibleRole = null;
    const fileRefs = new Set();

    for (const node of branch) {
      const msg = node?.message;
      if (!msg) continue;
      const role = msg?.author?.role || '';
      const hidden = isHiddenMessage(msg);
      collectFileRefs(msg?.metadata, fileRefs);
      collectFileRefs(msg?.content, fileRefs);

      if (role === 'tool' || role === 'function') {
        toolNodes++;
        continue;
      }
      if (hidden || (role !== 'user' && role !== 'assistant')) continue;

      const text = visibleTextFromContent(msg.content);
      const len = text.length;
      totalChars += len;
      longestMessage = Math.max(longestMessage, len);
      codeBlocks += (text.match(/```/g)?.length || 0) / 2;
      codeBlocks += msg?.content?.content_type === 'code' ? 1 : 0;
      artifactCount += (text.match(/sandbox:\/\/mnt\/data|sandbox:\/mnt\/data|:::writing\b|:::artifact\b/gi)?.length || 0);

      if (role === 'user') {
        userMessages++;
        userChars += len;
        if (lastVisibleRole !== 'user') userTurnCount++;
      } else {
        assistantMessages++;
        assistantChars += len;
      }
      lastVisibleRole = role;
    }

    const visibleMessages = userMessages + assistantMessages;
    const turns = Math.min(userTurnCount, Math.max(userMessages, assistantMessages));
    const attachments = fileRefs.size;
    codeBlocks = Math.round(codeBlocks);

    // "Mass" is intentionally not just character count. Long back-and-forth chats,
    // file-heavy work, coding, and generated artifacts receive additional weight.
    const massRaw =
      totalChars +
      visibleMessages * 350 +
      turns * 900 +
      attachments * 1800 +
      artifactCount * 2200 +
      codeBlocks * 600 +
      toolNodes * 250;

    return {
      id: meta.id,
      title: meta.title || conv?.title || '無題のチャット',
      updateTime: normalizeTime(meta.update_time || conv?.update_time || conv?.create_time),
      createTime: normalizeTime(meta.create_time || conv?.create_time),
      source: meta._source || 'normal',
      projectName: meta._projectName || null,
      gizmoId: meta.gizmo_id || meta.conversation_template_id || null,
      url: buildConversationUrl(meta),
      totalChars,
      userChars,
      assistantChars,
      visibleMessages,
      userMessages,
      assistantMessages,
      turns,
      attachments,
      codeBlocks,
      artifactCount,
      toolNodes,
      longestMessage,
      massRaw,
      scannedAt: Date.now(),
      versionKey: String(meta.update_time || ''),
      error: null,
    };
  }

  function metaToPendingRow(meta) {
    const key = String(meta.update_time || '');
    const cached = state.cache?.[meta.id];
    if (cached && cached.versionKey === key) {
      return {
        ...cached,
        title: meta.title || cached.title,
        updateTime: normalizeTime(meta.update_time) || cached.updateTime,
        createTime: normalizeTime(meta.create_time) || cached.createTime,
        source: meta._source || cached.source || 'normal',
        projectName: meta._projectName || cached.projectName || null,
        gizmoId: meta.gizmo_id || meta.conversation_template_id || cached.gizmoId || null,
        url: buildConversationUrl(meta),
        _cached: true,
      };
    }
    return {
      id: meta.id,
      title: meta.title || '無題のチャット',
      updateTime: normalizeTime(meta.update_time),
      createTime: normalizeTime(meta.create_time),
      source: meta._source || 'normal',
      projectName: meta._projectName || null,
      gizmoId: meta.gizmo_id || meta.conversation_template_id || null,
      url: buildConversationUrl(meta),
      massRaw: null,
      totalChars: null,
      visibleMessages: null,
      turns: null,
      attachments: null,
      codeBlocks: null,
      artifactCount: null,
      toolNodes: null,
      versionKey: key,
      _cached: false,
      error: null,
    };
  }


  async function fetchAnalyzeAndStore(meta) {
    let phase = 'detail_fetch';
    let stats;
    let conv;
    try {
      const res = await apiFetch(`/backend-api/conversation/${encodeURIComponent(meta.id)}`);
      phase = 'detail_json';
      conv = await res.json();
      phase = 'statistics_analyze';
      stats = analyzeConversation(conv, meta);
    } catch (err) {
      if (!(err instanceof CancelledError) && !state.cancelled) {
        const status = Number(err?.httpStatus || 0);
        if (phase === 'detail_fetch' && (status === 403 || status === 404)) {
          try {
            const scope = await currentFullTextScope();
            markUnavailable(meta, scope, status);
            await recordObservedMetadata(meta, scope, { availability: 'unavailable', httpStatus: status }).catch(observeErr => {
              diagnosticLog('warn', 'unavailable_metadata_record_failed', { meta, err: observeErr });
            });
            diagnosticLog('warn', 'detail_access_unavailable', { meta, status,
              note: 'このアカウントでは本文を取得できません。索引と既存本文は保持し、自動再試行のみ一時除外します。' });
          } catch (scopeErr) {
            diagnosticLog('warn', 'unavailable_scope_failed', { meta, err: scopeErr });
          }
        }
        diagnosticLog('error', phase, { meta, err });
      }
      throw err;
    }

    let fullTextSaved = false;
    phase = 'scope_resolve';
    try {
      const scope = await currentFullTextScope();
      phase = 'text_extract';
      const doc = buildFullTextDocument(conv, meta, scope);
      phase = 'indexeddb_write';
      await putFullTextDocument(doc);
      // Optional sidecar metadata; failure must never mark the established
      // full-text body/statistics as unsuccessful or trigger duplicate retrieval.
      try {
        await mergeAuxiliaryRecord(extractAuxiliaryConversation(conv, meta, scope));
      } catch (auxErr) {
        diagnosticLog('warn', 'aux_metadata_save', { meta, err: auxErr });
      }
      clearUnavailableEntry(meta, scope);
      fullTextSaved = true;
    } catch (err) {
      // A failed optional full-text write must not destroy already-computed statistics.
      console.warn('[Chat Mass Sorter] Full-text save failed:', meta.id, err);
      diagnosticLog('error', phase, { meta, err });
      if (!state.fullTextSaveWarningShown) {
        state.fullTextSaveWarningShown = true;
        toast(`全文DBへの保存に失敗しました（${phase}）。診断ログで対象トークと原因を確認してください。`, 'warn');
      }
    }
    return { stats, fullTextSaved };
  }

  async function scanOne(meta, force = false) {
    const versionKey = String(meta.update_time || '');
    const cached = state.cache?.[meta.id];
    if (!force && cached && cached.versionKey === versionKey) return metaToPendingRow(meta);

    let stats;
    try {
      ({ stats } = await fetchAnalyzeAndStore(meta));
    } catch (err) {
      if (state.cancelled || err instanceof CancelledError) throw err;
      console.warn('[Chat Mass Sorter] detail fetch failed:', meta.id, err);
      return {
        ...metaToPendingRow(meta),
        error: String(err?.message || err),
        massRaw: -1,
      };
    }
    state.cache[meta.id] = stats;
    // A storage error is NOT an API fetch failure and must stop the scan,
    // rather than causing the same successful request to repeat every launch.
    await appendCheckpoint(stats);
    return stats;
  }

  async function runPool(items, worker, concurrency) {
    let next = 0;
    const runners = Array.from({ length: concurrency }, async () => {
      while (!state.cancelled) {
        const i = next++;
        if (i >= items.length) break;
        await worker(items[i], i);
        // Detail endpoint is the rate-limited bottleneck, so deliberately crawl it.
        if (!state.cancelled) await sleep(DETAIL_REQUEST_SPACING_MS);
      }
    });
    await Promise.all(runners);
  }

  function formatSyncCompletion(summary) {
    const label = summary.fullReconcile ? '完全照合' : '同期';
    const failures = summary.failedBodies
      ? ` 取得失敗 ${fmtInt(summary.failedBodies)}件。` : '';
    // 403/404 exclusions remain available in the diagnostic view and manual-retry
    // action, but are deliberately not part of the ordinary completion banner.
    return `${label}完了：${fmtInt(summary.total)}件。新規/更新本文 ${fmtInt(summary.updatedIds.size)}件。${failures}`;
  }

  async function startScan({ forceDetails = false, fullReconcile = false, auto = false } = {}) {
    if (auto && !isAutoSyncEnabled()) return;
    if (state.running || state.fullTextTransferRunning || (auto && state.fullTextSearchRunning)) return false;
    state.lastSyncSummary = null;
    state.running = true;
    state.autoWork = auto;
    state.cancelled = false;
    state.progressDone = 0;
    state.progressTotal = 0;
    updateControls();
    updateProgress();

    const lockAcquired = await acquireScanLock();
    if (!lockAcquired) {
      state.autoWork = false;
      state.running = false;
      updateControls();
      updateProgress();
      setStatus(navigator.locks ? '別のChatGPTタブで同期/解析が進行中、または排他制御を取得できません。このタブでは重複取得しません。' : 'Web Locksが利用できないため取得を開始しません。');
      if (!auto) toast('別タブで取得中、または排他制御を利用できません。', 'warn');
      return false;
    }

    // Another tab may have entered a 429 cooldown after this tab was opened.
    // Refresh persisted rate state only after winning the scan lock.
    state.rateLimit = loadRateLimitState();

    // Preserve an unexpired 429 cooldown across Stop/reload/restart. This avoids
    // immediately hammering the same endpoint again after the browser is reopened.
    if (state.rateLimit.pauseUntil <= Date.now()) clearRateLimitState();

    try {
      if (!refreshScanLock()) throw new CancelledError();
      await ensureAuthContext(true);
      if (!refreshScanLock()) throw new CancelledError();
      const { metadata } = await discoverSmartMetadata(fullReconcile);
      state.metadata = metadata;
      state.rows = metadata.map(metaToPendingRow);

      const scanScope = await currentFullTextScope();
      const needsScan = forceDetails
        ? metadata
        : metadata.filter(m => {
            if (unavailableFor(m, scanScope)) return false;
            const c = state.cache?.[m.id];
            return !(c && c.versionKey === String(m.update_time || ''));
          });

      state.progressTotal = needsScan.length;
      state.progressDone = 0;
      updateProgress();
      renderList();

      const modeText = fullReconcile ? '完全照合' : '差分同期';
      const updatedIds = new Set();
      let failedBodies = 0;
      if (!needsScan.length) {
        setStatus(`${modeText}：${fmtInt(metadata.length)}件の索引を確認。新規/更新本文はありません。`);
      } else {
        setStatus(`${modeText}：${metadata.length}件の索引を確認。新規/更新 ${needsScan.length}件を低速本文解析中（約4秒/件・途中保存あり）…`);
        await runPool(needsScan, async meta => {
          const result = await scanOne(meta, forceDetails);
          if (result.error) {
            // A 403/404 newly quarantined during an explicit recheck is kept in
            // diagnostics, not shown as an ordinary retryable sync failure.
            if (!unavailableFor(meta, scanScope)) failedBodies++;
          } else updatedIds.add(meta.id);
          const idx = state.rows.findIndex(x => x.id === meta.id);
          if (idx >= 0) state.rows[idx] = result;
          state.progressDone++;
          if (state.progressDone % 4 === 0 || state.progressDone === state.progressTotal) {
            if (!await persistAll()) throw new Error('統計キャッシュの保存に失敗しました。診断ログを確認してください。');
            updateProgress();
            renderList();
          }
        }, DETAIL_CONCURRENCY);
      }

      if (state.cancelled) {
        if (!await persistAll()) throw new Error('統計キャッシュの保存に失敗しました。診断ログを確認してください。');
        setStatus(`停止しました。解析済み ${state.progressDone}/${state.progressTotal}件は保存済みです。`);
      } else {
        if (!await persistAll()) throw new Error('統計キャッシュの保存に失敗しました。診断ログを確認してください。');
        state.lastSyncSummary = {
          total: state.rows.length,
          updatedIds,
          failedBodies,
          unavailable: unavailableCount(metadata, scanScope),
          fullReconcile,
        };
        setStatus(formatSyncCompletion(state.lastSyncSummary));
        if (!auto && state.progressDone > 0) toast(`新規/更新 ${state.progressDone}件を反映しました。`);
        // Keep the same exclusive lock through the automatic full-text repair.
        // No other tab can enter between the statistics and body stages.
        if (isAutoSyncEnabled() && !state.cancelled) {
          if (state.fullTextSearchRunning || state.fullTextTransferRunning) {
            scheduleStartupFullTextBootstrap(1600);
          } else {
            await buildFullTextDatabase({ auto: true, metadataOverride: metadata, continuation: true });
          }
        }
      }
    } catch (err) {
      if (state.cancelled || err instanceof CancelledError) {
        if (!await persistAll()) throw new Error('統計キャッシュの保存に失敗しました。診断ログを確認してください。');
        setStatus('停止しました。取得済み・解析済みのデータは保存しました。');
      } else {
        console.error('[Chat Mass Sorter]', err);
        setStatus(`エラー：${err?.message || err}`);
        if (!auto) toast(String(err?.message || err), 'error');
      }
    } finally {
      releaseScanLock();
      state.running = false;
      updateControls();
      updateProgress();
      renderList();
      state.autoWork = false;
    }
    return true;
  }

  function stopScan() {
    cancelScheduledAutoWork();
    state.cancelled = true;
    // Keep any active cooldown persisted. The next run can safely resume after it.
    if (scanLockRelease && state.rateLimit.pauseUntil > Date.now()) saveRateLimitState();
    setStatus('停止要求を受け付けました。解析済み地点は保存済みです。進行中の取得が終わり次第止まります…');
    updateControls();
  }

  async function clearCache() {
    if (state.running || state.fullTextTransferRunning) {
      toast('同期/解析中は統計キャッシュを削除できません。先に停止してください。', 'warn');
      return;
    }
    if (!confirm('物量スコア等の統計キャッシュを削除しますか？ 全文検索DBとChatGPT本体の会話は削除されません。')) return;
    state.fullTextTransferRunning = true;
    updateControls();
    let locked = false;
    try {
      locked = await acquireScanLock();
      if (!locked) return toast('別タブで取得/復元中、または排他制御が利用できません。', 'warn');
      localStorage.removeItem(CACHE_KEY);
      localStorage.removeItem(CHECKPOINT_KEY);
      state.cache = {};
      if (!await persistAll()) throw new Error('統計DBの変更を保存できませんでした。診断ログを確認してください。');
      rebuildRowsFromIndex();
      setStatus('統計キャッシュを削除しました。全文検索DBは残っています。');
    } catch (err) { toast(String(err?.message || err), 'error'); }
    finally {
      if (locked) releaseScanLock();
      state.fullTextTransferRunning = false;
      updateControls();
    }
  }

  function sourceLabel(row) {
    if (row.source === 'project') return row.projectName ? `📁 ${row.projectName}` : '📁 Project';
    if (row.source === 'archived') return '🗄 アーカイブ';
    return '💬 通常';
  }

  function sortValue(row, key) {
    switch (key) {
      case 'chars': return row.totalChars ?? -1;
      case 'messages': return row.visibleMessages ?? -1;
      case 'turns': return row.turns ?? -1;
      case 'attachments': return row.attachments ?? -1;
      case 'artifacts': return (row.artifactCount ?? 0) + (row.codeBlocks ?? 0) + (row.attachments ?? 0);
      case 'updated': return row.updateTime ?? 0;
      case 'created': return row.createTime ?? 0;
      case 'mass':
      default: return row.massRaw ?? -1;
    }
  }

  function filteredSortedRows() {
    let rows = [...state.rows];
    const q = state.currentFilter.trim().toLowerCase();
    if (q) {
      rows = rows.filter(r =>
        String(r.title || '').toLowerCase().includes(q) ||
        String(r.projectName || '').toLowerCase().includes(q)
      );
    }
    if (state.onlyScanned) rows = rows.filter(r => Number.isFinite(r.massRaw) && r.massRaw >= 0);
    if (state.sourceFilter !== 'all') rows = rows.filter(r => r.source === state.sourceFilter);

    const dir = state.settings.direction === 'asc' ? 1 : -1;
    const key = state.settings.sort;
    rows.sort((a, b) => {
      const av = sortValue(a, key);
      const bv = sortValue(b, key);
      if (av !== bv) return (av - bv) * dir;
      return (b.updateTime || 0) - (a.updateTime || 0);
    });
    return rows;
  }

  function renderList() {
    const list = document.getElementById(`${APP_ID}-list`);
    if (!list) return;
    const rows = filteredSortedRows();
    const limit = Math.max(25, Number(state.settings.renderLimit || RENDER_LIMIT_DEFAULT));
    const shown = rows.slice(0, limit);
    const scannedCount = state.rows.filter(r => Number.isFinite(r.massRaw) && r.massRaw >= 0).length;
    const summary = document.getElementById(`${APP_ID}-summary`);
    if (summary) summary.textContent = `${fmtInt(rows.length)}件表示 / ${fmtInt(state.rows.length)}件取得 / ${fmtInt(scannedCount)}件解析済み`;

    if (!state.rows.length) {
      list.innerHTML = `<div class="cgms-empty">「全チャットを解析」を押すと、履歴を集計して物量順に並べます。</div>`;
      return;
    }

    if (!shown.length) {
      list.innerHTML = `<div class="cgms-empty">条件に一致するチャットがありません。</div>`;
      return;
    }

    list.innerHTML = shown.map((r, i) => {
      const pending = r.massRaw == null;
      const failed = r.massRaw === -1 || r.error;
      const rank = i + 1;
      const score = pending ? '未解析' : failed ? '取得失敗' : fmtCompact(r.massRaw);
      const metric = pending || failed
        ? ''
        : `${fmtCompact(r.totalChars)}字 · ${fmtInt(r.visibleMessages)}msg · ${fmtInt(r.turns)}往復 · 📎${fmtInt(r.attachments)} · ⌘${fmtInt((r.codeBlocks || 0) + (r.artifactCount || 0))}`;
      const tip = failed
        ? cssEscape(r.error || '取得失敗')
        : `総文字数 ${fmtInt(r.totalChars)} / メッセージ ${fmtInt(r.visibleMessages)} / 往復 ${fmtInt(r.turns)} / 添付 ${fmtInt(r.attachments)} / コード ${fmtInt(r.codeBlocks)} / 成果物 ${fmtInt(r.artifactCount)} / tool ${fmtInt(r.toolNodes)}`;
      return `
        <div class="cgms-row ${pending ? 'is-pending' : ''} ${failed ? 'is-error' : ''}">
          <a class="cgms-row-link" href="${cssEscape(safeConversationUrl(r.url, r.id, r.gizmoId || null))}" title="${tip}">
            <div class="cgms-rank">${rank}</div>
            <div class="cgms-main">
              <div class="cgms-title">${cssEscape(r.title)}</div>
              <div class="cgms-sub"><span>${cssEscape(sourceLabel(r))}</span><span>${fmtDate(r.updateTime)}</span></div>
              ${metric ? `<div class="cgms-metrics">${metric}</div>` : ''}
            </div>
            <div class="cgms-score"><b>${score}</b><small>${state.settings.sort === 'mass' ? 'mass' : ''}</small></div>
          </a>
          ${singleChatExportMenu({ id: r.id })}
        </div>`;
    }).join('') + (rows.length > limit
      ? `<button class="cgms-more" id="${APP_ID}-more">さらに表示（残り ${fmtInt(rows.length - limit)}件）</button>`
      : '');

    const more = document.getElementById(`${APP_ID}-more`);
    if (more) more.onclick = () => {
      state.settings.renderLimit = Number(state.settings.renderLimit || limit) + 250;
      saveSettings('renderLimit');
      renderList();
    };
  }

  function updateProgress() {
    const bar = document.getElementById(`${APP_ID}-bar`);
    const text = document.getElementById(`${APP_ID}-progress-text`);
    if (!bar || !text) return;
    if (!state.running) {
      // A finished/failed/stopped job leaves the final status text intact but
      // returns the bar and the numerical progress counter to the idle state.
      bar.style.width = '0%';
      text.textContent = '';
      return;
    }
    const total = state.progressTotal || 0;
    const done = state.progressDone || 0;
    const pct = total ? Math.min(100, Math.round(done / total * 100)) : (state.running ? 2 : 0);
    bar.style.width = `${pct}%`;
    text.textContent = total ? `${fmtInt(done)} / ${fmtInt(total)}` : '';
  }

  function updateControls() {
    const scan = document.getElementById(`${APP_ID}-scan`);
    const reconcile = document.getElementById(`${APP_ID}-reconcile`);
    const force = document.getElementById(`${APP_ID}-force`);
    const stop = document.getElementById(`${APP_ID}-stop`);
    const projects = document.getElementById(`${APP_ID}-projects`);
    const archived = document.getElementById(`${APP_ID}-archived`);
    const clear = document.getElementById(`${APP_ID}-clear`);
    const ftBuild = document.getElementById(`${APP_ID}-ft-build`);
    const ftRebuild = document.getElementById(`${APP_ID}-ft-rebuild`);
    const ftClear = document.getElementById(`${APP_ID}-ft-clear`);
    if (scan instanceof HTMLButtonElement) scan.disabled = state.running || state.fullTextTransferRunning;
    if (reconcile instanceof HTMLButtonElement) reconcile.disabled = state.running || state.fullTextTransferRunning;
    if (force instanceof HTMLButtonElement) force.disabled = state.running || state.fullTextTransferRunning;
    for (const control of [projects, archived]) {
      if (!(control instanceof HTMLInputElement)) continue;
      control.disabled = state.running;
      const label = control.closest('label');
      if (label) label.title = state.running ? '同期中は変更できません。停止または完了後に変更してください。' : '';
    }
    if (clear instanceof HTMLButtonElement) clear.disabled = state.running || state.fullTextTransferRunning;
    if (ftBuild instanceof HTMLButtonElement) ftBuild.disabled = state.running;
    if (ftRebuild instanceof HTMLButtonElement) ftRebuild.disabled = state.running;
    if (ftClear instanceof HTMLButtonElement) ftClear.disabled = state.running || state.fullTextSearchRunning;
    if (stop instanceof HTMLButtonElement) stop.disabled = !state.running || state.cancelled;
    updateFullTextSearchControls();
  }

  function setStatus(text) {
    const el = document.getElementById(`${APP_ID}-status`);
    if (el) el.textContent = text;
    document.getElementById(`${APP_ID}-api-copy-popover`)?.remove();
  }

  function formatWaitTime(totalSecs) {
    const secs = Math.max(0, Math.ceil(Number(totalSecs || 0)));
    if (secs < 60) return `${secs}秒`;
    const hours = Math.floor(secs / 3600);
    const minutes = Math.floor((secs % 3600) / 60);
    const seconds = secs % 60;
    if (hours > 0) return `${hours}時間${String(minutes).padStart(2, '0')}分${String(seconds).padStart(2, '0')}秒`;
    return `${minutes}分${String(seconds).padStart(2, '0')}秒`;
  }

  function setRateLimitStatus(path, secs) {
    const el = document.getElementById(`${APP_ID}-status`);
    if (!el) return;

    el.replaceChildren();
    const attempt = Math.max(1, Number(state.rateLimit.consecutive429 || 1));
    el.append(document.createTextNode(`429 レート制限中 #${attempt}`));

    if (path) {
      el.append(document.createTextNode(' ('));
      const api = document.createElement('span');
      api.className = 'cgms-api-path';
      api.textContent = path;
      api.title = 'クリックするとコピーボタンを表示します';
      api.tabIndex = 0;
      api.setAttribute('role', 'button');
      api.setAttribute('aria-label', `APIパス ${path}。クリックするとコピーボタンを表示`);
      const openCopyButton = (event) => {
        event.preventDefault();
        event.stopPropagation();
        const x = Number.isFinite(event.clientX) && event.clientX > 0
          ? event.clientX
          : Math.min(window.innerWidth - 16, api.getBoundingClientRect().right);
        const y = Number.isFinite(event.clientY) && event.clientY > 0
          ? event.clientY
          : api.getBoundingClientRect().bottom;
        showApiCopyButton(path, x, y);
      };
      api.addEventListener('click', openCopyButton);
      api.addEventListener('keydown', (event) => {
        if (event.key === 'Enter' || event.key === ' ') openCopyButton(event);
      });
      el.append(api);
      el.append(document.createTextNode(')'));
    }

    el.append(document.createTextNode(`:あと約${formatWaitTime(secs)}待機して自動再試行します…`));
  }

  async function copyTextToClipboard(text) {
    try {
      if (navigator.clipboard && window.isSecureContext) {
        await navigator.clipboard.writeText(text);
        return true;
      }
    } catch (_) {
      // Fall through to the textarea fallback below.
    }

    const textarea = document.createElement('textarea');
    textarea.value = text;
    textarea.setAttribute('readonly', '');
    textarea.style.position = 'fixed';
    textarea.style.left = '-9999px';
    textarea.style.top = '0';
    textarea.style.opacity = '0';
    document.body.appendChild(textarea);
    textarea.focus();
    textarea.select();
    let ok = false;
    try {
      ok = document.execCommand('copy');
    } catch (_) {
      ok = false;
    }
    textarea.remove();
    return ok;
  }

  function showApiCopyButton(path, clientX, clientY) {
    document.getElementById(`${APP_ID}-api-copy-popover`)?.remove();

    const pop = document.createElement('button');
    pop.id = `${APP_ID}-api-copy-popover`;
    pop.type = 'button';
    pop.className = 'cgms-api-copy-popover';
    pop.textContent = '📋 APIをコピー';
    pop.title = path;
    pop.addEventListener('click', async (event) => {
      event.preventDefault();
      event.stopPropagation();
      const ok = await copyTextToClipboard(path);
      if (ok) {
        toast('APIパスをコピーしました');
        pop.textContent = '✓ コピーしました';
        setTimeout(() => pop.remove(), 650);
      } else {
        toast('APIパスをコピーできませんでした', 'error');
        pop.remove();
      }
    });

    document.body.appendChild(pop);

    const margin = 8;
    const rect = pop.getBoundingClientRect();
    const left = Math.max(margin, Math.min(clientX + 8, window.innerWidth - rect.width - margin));
    const preferredTop = clientY + 10;
    const top = preferredTop + rect.height + margin <= window.innerHeight
      ? preferredTop
      : Math.max(margin, clientY - rect.height - 10);
    pop.style.left = `${Math.round(left)}px`;
    pop.style.top = `${Math.round(top)}px`;

    setTimeout(() => pop.remove(), 6000);
  }

  function toast(message, type = 'info') {
    let host = document.getElementById(`${APP_ID}-toast-host`);
    if (!host) {
      host = document.createElement('div');
      host.id = `${APP_ID}-toast-host`;
      document.body.appendChild(host);
    }
    const el = document.createElement('div');
    el.className = `cgms-toast ${type}`;
    el.textContent = message;
    host.appendChild(el);
    setTimeout(() => el.classList.add('show'), 10);
    setTimeout(() => {
      el.classList.remove('show');
      setTimeout(() => el.remove(), 250);
    }, 4500);
  }

  function clamp(n, min, max) {
    return Math.min(max, Math.max(min, Number(n) || 0));
  }

  function fabGeometry(width, height) {
    const edge = 4;
    const viewportWidth = Math.max(1, window.innerWidth || document.documentElement.clientWidth || 1);
    const viewportHeight = Math.max(1, window.innerHeight || document.documentElement.clientHeight || 1);
    return {
      edge,
      viewportWidth,
      viewportHeight,
      spanX: Math.max(0, viewportWidth - width - edge * 2),
      spanY: Math.max(0, viewportHeight - height - edge * 2),
    };
  }

  function fabRatioFromPosition(pos, span, edge) {
    if (!(span > 0)) return 0;
    return clamp((Number(pos) - edge) / span, 0, 1);
  }

  function resolvedFabSettings(raw = state.settings.fab) {
    const viewportWidth = Math.max(1, window.innerWidth || document.documentElement.clientWidth || 1);
    const width = clamp(raw?.width ?? 110, 70, Math.min(360, Math.max(70, viewportWidth - 8)));
    const height = clamp(raw?.height ?? 40, 28, 100);
    const fontSize = clamp(raw?.fontSize ?? 13, 9, 28);
    const g = fabGeometry(width, height);

    // v1.2.8 stores the position as a ratio inside the usable viewport, rather
    // than only as raw CSS pixels. Browser zoom changes window.innerWidth /
    // innerHeight in CSS pixels; a fixed left/top value therefore drifts inward.
    // The ratio keeps the button in the same visual place when zooming/resizing.
    let xRatio;
    if (raw?.xRatio != null && Number.isFinite(Number(raw.xRatio))) {
      xRatio = clamp(Number(raw.xRatio), 0, 1);
    } else if (raw?.x != null && Number.isFinite(Number(raw.x))) {
      xRatio = fabRatioFromPosition(raw.x, g.spanX, g.edge);
    } else {
      const defaultX = Math.max(g.edge, g.viewportWidth - width - 18);
      xRatio = fabRatioFromPosition(defaultX, g.spanX, g.edge);
    }

    let yRatio;
    if (raw?.yRatio != null && Number.isFinite(Number(raw.yRatio))) {
      yRatio = clamp(Number(raw.yRatio), 0, 1);
    } else if (raw?.y != null && Number.isFinite(Number(raw.y))) {
      yRatio = fabRatioFromPosition(raw.y, g.spanY, g.edge);
    } else {
      const defaultY = Math.max(g.edge, g.viewportHeight - height - 18);
      yRatio = fabRatioFromPosition(defaultY, g.spanY, g.edge);
    }

    const x = Math.round(g.edge + g.spanX * xRatio);
    const y = Math.round(g.edge + g.spanY * yRatio);
    return {
      x, y, xRatio, yRatio, width, height, fontSize,
      label: String(raw?.label || '📚 物量順').slice(0, 40),
    };
  }

  function applyFabSettings(raw = state.settings.fab) {
    const fab = document.getElementById(`${APP_ID}-fab`);
    if (!fab) return;
    const v = resolvedFabSettings(raw);
    fab.style.left = `${v.x}px`;
    fab.style.top = `${v.y}px`;
    fab.style.right = 'auto';
    fab.style.bottom = 'auto';
    fab.style.width = `${v.width}px`;
    fab.style.height = `${v.height}px`;
    fab.style.fontSize = `${v.fontSize}px`;
    fab.textContent = v.label;
  }

  function syncFabEditorInputs() {
    if (!state.fabDraft) return;
    const v = resolvedFabSettings(state.fabDraft);
    for (const [key, value] of Object.entries(v)) {
      const el = document.getElementById(`${APP_ID}-fab-${key}`);
      if (el instanceof HTMLInputElement && document.activeElement !== el) el.value = String(value);
    }
  }

  function setFabDraft(patch) {
    const current = state.fabDraft || resolvedFabSettings();
    const next = { ...current, ...patch };

    // X/Y edits and dragging are still expressed in pixels in the editor, but
    // immediately convert them to viewport-relative coordinates for persistence.
    const width = clamp(next?.width ?? 110, 70, Math.min(360, Math.max(70, (window.innerWidth || 1) - 8)));
    const height = clamp(next?.height ?? 40, 28, 100);
    const g = fabGeometry(width, height);
    if (Object.prototype.hasOwnProperty.call(patch, 'x')) {
      next.xRatio = fabRatioFromPosition(patch.x, g.spanX, g.edge);
    }
    if (Object.prototype.hasOwnProperty.call(patch, 'y')) {
      next.yRatio = fabRatioFromPosition(patch.y, g.spanY, g.edge);
    }

    const r = resolvedFabSettings(next);
    state.fabDraft = { ...next, ...r };
    applyFabSettings(state.fabDraft);
    syncFabEditorInputs();
  }

  function openFabEditor() {
    const editor = document.getElementById(`${APP_ID}-editor`);
    const fab = document.getElementById(`${APP_ID}-fab`);
    if (!editor || !fab) return;
    state.fabEditOriginal = { ...state.settings.fab };
    state.fabDraft = resolvedFabSettings(state.settings.fab);
    editor.classList.add('open');
    fab.classList.add('editing');
    applyFabSettings(state.fabDraft);
    syncFabEditorInputs();
  }

  function closeFabEditor(save) {
    const editor = document.getElementById(`${APP_ID}-editor`);
    const fab = document.getElementById(`${APP_ID}-fab`);
    if (!editor || !fab) return;
    if (save && state.fabDraft) {
      state.settings.fab = { ...state.fabDraft };
      // Save twice on purpose: the dedicated layout key is authoritative, while
      // settings.fab remains as a backwards-compatible mirror.
      saveFabLayout(state.settings.fab);
      saveSettings('fab');
      applyFabSettings(state.settings.fab);
      toast('ボタン位置を保存しました。');
    } else {
      applyFabSettings(state.fabEditOriginal || state.settings.fab);
    }
    state.fabDraft = null;
    state.fabEditOriginal = null;
    editor.classList.remove('open');
    fab.classList.remove('editing');
  }

  function presetFab(corner) {
    if (!state.fabDraft) return;
    const v = resolvedFabSettings(state.fabDraft);
    const gap = 18;
    const x = corner.includes('right') ? window.innerWidth - v.width - gap : gap;
    const y = corner.includes('bottom') ? window.innerHeight - v.height - gap : gap;
    setFabDraft({ x, y });
  }

  function setupFabDrag(fab) {
    let drag = null;
    fab.addEventListener('pointerdown', e => {
      if (!fab.classList.contains('editing')) return;
      e.preventDefault();
      const v = resolvedFabSettings(state.fabDraft || state.settings.fab);
      drag = { pointerId: e.pointerId, sx: e.clientX, sy: e.clientY, x: v.x, y: v.y };
      fab.setPointerCapture(e.pointerId);
      fab.classList.add('dragging');
    });
    fab.addEventListener('pointermove', e => {
      if (!drag || e.pointerId !== drag.pointerId) return;
      setFabDraft({ x: drag.x + e.clientX - drag.sx, y: drag.y + e.clientY - drag.sy });
    });
    const end = e => {
      if (!drag || (e.pointerId != null && e.pointerId !== drag.pointerId)) return;
      drag = null;
      fab.classList.remove('dragging');
    };
    fab.addEventListener('pointerup', end);
    fab.addEventListener('pointercancel', end);
  }

  function installStyles() {
    if (document.getElementById(`${APP_ID}-style`)) return;
    const style = document.createElement('style');
    style.id = `${APP_ID}-style`;
    style.textContent = `
      #${APP_ID}-fab {
        position: fixed; left: 0; top: 0; z-index: 2147483600;
        border: 1px solid rgba(127,127,127,.35); border-radius: 999px;
        padding: 0 12px; font: 600 13px/1.2 system-ui,sans-serif;
        background: color-mix(in srgb, Canvas 92%, #10a37f 8%); color: CanvasText;
        box-shadow: 0 5px 22px rgba(0,0,0,.18); cursor: pointer;
        white-space: nowrap; overflow:hidden; text-overflow:ellipsis;
      }
      #${APP_ID}-fab.editing { z-index:2147483645; outline:3px solid #10a37f; cursor:grab; user-select:none; touch-action:none; }
      #${APP_ID}-fab.dragging { cursor:grabbing; }
      #${APP_ID}-panel {
        position: fixed; top: 14px; right: 14px; bottom: 14px; width: min(520px, calc(100vw - 28px));
        z-index: 2147483599; display: none; flex-direction: column; overflow: hidden;
        border: 1px solid rgba(127,127,127,.30); border-radius: 18px;
        background: color-mix(in srgb, Canvas 96%, transparent); color: CanvasText;
        box-shadow: 0 14px 55px rgba(0,0,0,.28); backdrop-filter: blur(18px);
        font: 13px/1.45 system-ui,-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;
      }
      #${APP_ID}-panel.open { display:flex; }
      .cgms-head { padding: 14px 15px 10px; border-bottom:1px solid rgba(127,127,127,.18); }
      .cgms-headline { display:flex; align-items:center; gap:8px; margin-bottom:10px; }
      .cgms-headline strong { font-size:16px; flex:1; }
      #${APP_ID}-autosync {
        display:block; width:100%; box-sizing:border-box; margin:0 0 10px;
        font-weight:650; min-height:36px; white-space:normal;
        background:Canvas; color:CanvasText; border:1px solid rgba(127,127,127,.55);
      }
      #${APP_ID}-autosync[aria-pressed="true"] { background:#087b60; color:#fff; border-color:#087b60; }
      #${APP_ID}-autosync:focus-visible { outline:2px solid #10a37f; outline-offset:2px; }
      .cgms-x { border:0; background:transparent; color:inherit; font-size:20px; cursor:pointer; width:32px; height:32px; border-radius:8px; }
      .cgms-x:hover { background:rgba(127,127,127,.14); }
      .cgms-actions { display:flex; gap:7px; flex-wrap:wrap; }
      .cgms-btn, .cgms-select, .cgms-input {
        border:1px solid rgba(127,127,127,.28); color:inherit; background:Canvas; border-radius:9px;
        font:inherit; min-height:32px;
      }
      .cgms-btn { padding:6px 10px; cursor:pointer; }
      .cgms-btn.primary { background:#10a37f; color:white; border-color:#10a37f; font-weight:650; }
      .cgms-btn:disabled { opacity:.45; cursor:not-allowed; }
      .cgms-grid { display:grid; grid-template-columns: 1fr 145px; gap:7px; margin-top:8px; }
      .cgms-input, .cgms-select { padding:6px 9px; width:100%; box-sizing:border-box; }
      .cgms-options { display:flex; align-items:center; gap:10px; flex-wrap:wrap; margin-top:8px; font-size:12px; opacity:.9; }
      .cgms-options label { display:flex; align-items:center; gap:4px; cursor:pointer; }
      /* Draw the indicator ourselves: the host may reset native checkbox appearance.
         The actual input remains focusable, clickable and keyboard-accessible. */
      #${APP_ID}-panel .cgms-options .cgms-check { position:relative; gap:6px; }
      #${APP_ID}-panel .cgms-options .cgms-check > input[type="checkbox"] {
        position:absolute !important; left:0 !important; top:50% !important;
        transform:translateY(-50%) !important; width:17px !important; height:17px !important;
        margin:0 !important; padding:0 !important; opacity:0 !important;
        display:block !important; visibility:visible !important; pointer-events:auto !important;
        z-index:1; cursor:pointer;
      }
      #${APP_ID}-panel .cgms-options .cgms-checkmark {
        display:inline-flex !important; align-items:center; justify-content:center;
        width:17px !important; height:17px !important; flex:0 0 17px;
        box-sizing:border-box; border:1.5px solid CanvasText; border-radius:4px;
        background:Canvas; color:CanvasText; pointer-events:none;
      }
      #${APP_ID}-panel .cgms-options .cgms-check > input:checked + .cgms-checkmark {
        background:#087b60; border-color:#087b60; color:#fff;
      }
      #${APP_ID}-panel .cgms-options .cgms-check > input:checked + .cgms-checkmark::after {
        content:""; display:block; width:5px; height:9px; box-sizing:border-box;
        border:solid currentColor; border-width:0 2px 2px 0;
        transform:translateY(-1px) rotate(45deg);
      }
      #${APP_ID}-panel .cgms-options .cgms-check > input:focus-visible + .cgms-checkmark {
        outline:2px solid #10a37f; outline-offset:2px;
      }
      #${APP_ID}-panel .cgms-options .cgms-check:has(> input:disabled) {
        opacity:.45; cursor:not-allowed;
      }
      #${APP_ID}-panel .cgms-options .cgms-check > input:disabled { cursor:not-allowed; }
      @media (forced-colors:active) {
        #${APP_ID}-panel .cgms-options .cgms-checkmark { forced-color-adjust:none; border-color:CanvasText; }
        #${APP_ID}-panel .cgms-options .cgms-check > input:checked + .cgms-checkmark {
          background:Highlight; border-color:Highlight; color:HighlightText;
        }
      }
      .cgms-progress { height:4px; background:rgba(127,127,127,.15); overflow:hidden; margin-top:9px; border-radius:9px; }
      .cgms-progress > i { display:block; height:100%; width:0%; background:#10a37f; transition:width .2s; }
      .cgms-statusline {
        display:grid; grid-template-columns:minmax(0,1fr) max-content; align-items:center; gap:10px;
        margin-top:6px; font-size:11px; opacity:.72; min-height:16px;
      }
      #${APP_ID}-status {
        min-width:0; white-space:nowrap; overflow-x:auto; overflow-y:hidden;
        scrollbar-width:none; -ms-overflow-style:none;
        user-select:text; -webkit-user-select:text; -webkit-touch-callout:default; cursor:text;
      }
      #${APP_ID}-status::-webkit-scrollbar { display:none; }
      #${APP_ID}-progress-text {
        white-space:nowrap; flex:none; font-variant-numeric:tabular-nums;
        user-select:text; -webkit-user-select:text; -webkit-touch-callout:default;
      }
      .cgms-api-path {
        user-select:none; -webkit-user-select:none; -webkit-touch-callout:none; cursor:pointer;
        font-family:ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
        text-decoration:underline dotted; text-underline-offset:2px;
        border-radius:4px;
      }
      .cgms-api-path:hover, .cgms-api-path:focus-visible {
        background:rgba(127,127,127,.14); outline:none;
      }
      .cgms-api-copy-popover {
        position:fixed; z-index:2147483647; margin:0; padding:7px 10px;
        border:1px solid rgba(127,127,127,.35); border-radius:9px;
        background:Canvas; color:CanvasText; box-shadow:0 6px 24px rgba(0,0,0,.28);
        font:600 12px/1.2 system-ui,-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;
        white-space:nowrap; cursor:pointer; user-select:none; -webkit-user-select:none;
      }
      .cgms-api-copy-popover:hover { background:color-mix(in srgb, Canvas 88%, #10a37f 12%); }
      .cgms-summary { padding:8px 15px; border-bottom:1px solid rgba(127,127,127,.14); font-size:11px; opacity:.72; }
      #${APP_ID}-list { overflow:auto; flex:1; padding:6px; }
      .cgms-row { display:grid; grid-template-columns:minmax(0,1fr) auto; gap:7px; align-items:center; color:inherit;
        padding:9px 8px; border-radius:11px; border:1px solid transparent; }
      .cgms-row-link { display:grid; grid-template-columns:34px minmax(0,1fr) auto; gap:7px; align-items:center;
        min-width:0; text-decoration:none; color:inherit; }
      .cgms-row-link:focus-visible { outline:2px solid #10a37f; outline-offset:2px; border-radius:6px; }
      .cgms-main { min-width:0; }
      .cgms-current-chat-export { display:inline-flex; align-items:center; gap:5px; font-size:11px; }
      .cgms-list-export { flex:0 0 auto; z-index:2; }
      .cgms-list-export[open] { z-index:20; }
      #${APP_ID}-list .cgms-ft-one-export-menu { right:0; }
      @media (max-width:480px) {
        .cgms-row { gap:4px; padding:8px 4px; }
        .cgms-row-link { grid-template-columns:25px minmax(0,1fr) auto; gap:4px; }
        .cgms-row .cgms-ft-one-export > summary { padding:4px; font-size:10px; }
      }
      .cgms-row:has(> .cgms-list-export[open]) { z-index:10; position:relative; }
      .cgms-row:hover { background:rgba(127,127,127,.10); border-color:rgba(127,127,127,.16); }
      .cgms-row.is-pending { opacity:.58; }
      .cgms-row.is-error { opacity:.62; }
      .cgms-rank { text-align:center; font-variant-numeric:tabular-nums; font-weight:700; opacity:.55; }
      .cgms-title { font-weight:650; font-size:13px; white-space:nowrap; overflow:hidden; text-overflow:ellipsis; }
      .cgms-sub { display:flex; gap:8px; margin-top:2px; font-size:10px; opacity:.62; white-space:nowrap; overflow:hidden; }
      .cgms-sub span:first-child { overflow:hidden; text-overflow:ellipsis; }
      .cgms-metrics { margin-top:3px; font-size:10.5px; opacity:.72; font-variant-numeric:tabular-nums; }
      .cgms-score { text-align:right; min-width:58px; font-variant-numeric:tabular-nums; }
      .cgms-score b { display:block; font-size:13px; }
      .cgms-score small { display:block; opacity:.48; font-size:9px; }
      .cgms-empty { padding:28px 20px; text-align:center; opacity:.65; }
      .cgms-more { width:100%; border:0; background:rgba(127,127,127,.10); color:inherit; padding:10px; border-radius:10px; cursor:pointer; margin-top:5px; }
      .cgms-foot { padding:9px 14px; border-top:1px solid rgba(127,127,127,.14); display:flex; justify-content:space-between; gap:8px; align-items:center; font-size:10px; opacity:.65; }
      .cgms-foot button { border:0; background:transparent; color:inherit; text-decoration:underline; cursor:pointer; opacity:.8; }
      .cgms-foot button:disabled { cursor:not-allowed; opacity:.35; }
      #${APP_ID}-editor { position:fixed; inset:0; z-index:2147483644; display:none; background:rgba(0,0,0,.34); backdrop-filter:blur(2px); }
      #${APP_ID}-editor.open { display:block; }
      .cgms-editor-card { position:absolute; left:50%; top:50%; transform:translate(-50%,-50%); width:min(520px,calc(100vw - 32px));
        background:Canvas; color:CanvasText; border:1px solid rgba(127,127,127,.3); border-radius:16px; box-shadow:0 18px 60px rgba(0,0,0,.35); padding:16px; font:13px/1.45 system-ui,sans-serif; }
      .cgms-editor-card h2 { margin:0 0 5px; font-size:17px; }
      .cgms-editor-card p { margin:0 0 12px; opacity:.7; }
      .cgms-editor-grid { display:grid; grid-template-columns:repeat(2,minmax(0,1fr)); gap:9px; }
      .cgms-editor-field { display:grid; gap:4px; font-size:11px; opacity:.9; }
      .cgms-editor-field.wide { grid-column:1/-1; }
      .cgms-editor-field input { width:100%; box-sizing:border-box; border:1px solid rgba(127,127,127,.3); border-radius:8px; padding:7px 8px; background:Canvas; color:CanvasText; }
      .cgms-editor-presets, .cgms-editor-actions { display:flex; gap:7px; flex-wrap:wrap; margin-top:12px; }
      .cgms-editor-actions { justify-content:flex-end; border-top:1px solid rgba(127,127,127,.16); padding-top:12px; }
      .cgms-editor-note { margin-top:10px; padding:8px 9px; background:rgba(16,163,127,.08); border-radius:8px; font-size:11px; }
      #${APP_ID}-fulltext { position:fixed; inset:0; z-index:2147483643; display:none; background:rgba(0,0,0,.42); backdrop-filter:blur(3px); padding:18px; box-sizing:border-box; }
      #${APP_ID}-fulltext.open { display:flex; align-items:center; justify-content:center; }
      .cgms-ft-card { width:min(1040px,100%); height:min(820px,100%); display:flex; flex-direction:column; overflow:hidden; border:1px solid rgba(127,127,127,.3); border-radius:18px; background:Canvas; color:CanvasText; box-shadow:0 20px 70px rgba(0,0,0,.42); font:13px/1.48 system-ui,-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif; }
      /* Query and close button are outside every scroll container. Results must
         never shrink the controls according to their intrinsic content height. */
      .cgms-ft-card { box-sizing:border-box; min-height:0; }
      .cgms-ft-titlebar { display:flex; align-items:center; justify-content:space-between; gap:8px;
        flex:none; background:Canvas; padding:8px 16px 4px; }
      .cgms-ft-titlebar h2 { margin:0; font-size:17px; min-width:0; flex:1; overflow-wrap:anywhere; }
      .cgms-ft-titlebar .cgms-x { flex:none; }
      .cgms-ft-titlebar .cgms-ft-back-search { display:none; flex:none; }
      .cgms-ft-card > .cgms-ft-searchbar { flex:none; padding:4px 16px 8px; }
      .cgms-ft-head { padding:8px 16px; border-bottom:1px solid rgba(127,127,127,.18); display:grid; gap:9px;
        flex:0 1 auto; min-height:0; max-height:40%; box-sizing:border-box; align-content:start;
        overflow-y:auto; overflow-x:hidden; overscroll-behavior:contain; scrollbar-gutter:stable; }
      .cgms-ft-head > * { min-width:0; }
      #${APP_ID}-fulltext.diagnostics-view .cgms-ft-head { flex:1 1 0; max-height:none; }
      #${APP_ID}-fulltext.diagnostics-view .cgms-ft-back-search { display:block; }
      #${APP_ID}-fulltext.diagnostics-view .cgms-ft-searchbar,
      #${APP_ID}-fulltext.diagnostics-view .cgms-ft-options,
      #${APP_ID}-fulltext.diagnostics-view .cgms-ft-dict,
      #${APP_ID}-fulltext.diagnostics-view .cgms-ft-activity,
      #${APP_ID}-fulltext.diagnostics-view .cgms-ft-results,
      #${APP_ID}-fulltext.diagnostics-view .cgms-ft-foot { display:none; }
      .cgms-ft-db-status { font-size:11px; opacity:.72; overflow-wrap:anywhere; }
      .cgms-ft-actions, .cgms-ft-searchbar, .cgms-ft-options { display:flex; gap:7px; flex-wrap:wrap; align-items:center; }
      .cgms-ft-query-wrap { position:relative; flex:1 1 280px; min-width:0; }
      .cgms-ft-query-wrap .cgms-input { width:100%; box-sizing:border-box; padding-right:34px; }
      .cgms-ft-query-reset { position:absolute; right:6px; top:50%; transform:translateY(-50%); width:24px; height:24px;
        display:none; align-items:center; justify-content:center; border:0; border-radius:999px; background:transparent; color:inherit;
        opacity:.55; cursor:pointer; font:700 18px/1 system-ui,sans-serif; padding:0; user-select:none; }
      .cgms-ft-query-reset.visible { display:flex; }
      .cgms-ft-query-reset:hover { opacity:1; background:rgba(127,127,127,.14); }
      .cgms-ft-query-reset:focus-visible { outline:2px solid #10a37f; outline-offset:1px; opacity:1; }
      .cgms-ft-options { font-size:11px; }
      .cgms-ft-options .cgms-select { min-height:28px; width:auto; padding:3px 7px; }
      .cgms-ft-fuzzy-only[hidden] { display:none !important; }
      .cgms-ft-dict { border:1px solid rgba(127,127,127,.18); border-radius:9px; padding:5px 8px; font-size:11px; }
      .cgms-ft-dict summary { cursor:pointer; user-select:none; opacity:.82; }
      .cgms-ft-dict textarea { display:block; width:100%; min-height:74px; margin-top:7px; box-sizing:border-box; resize:vertical; border:1px solid rgba(127,127,127,.28); border-radius:8px; background:Canvas; color:CanvasText; padding:7px 8px; font:11px/1.4 ui-monospace,SFMono-Regular,Menlo,Consolas,monospace; }
      .cgms-ft-matchkind { display:inline-block; margin:0 6px 0 2px; padding:1px 5px; border-radius:999px; background:rgba(16,163,127,.11); color:#0b8065; font-size:9.5px; white-space:nowrap; }
      .cgms-ft-activity { flex:none; min-height:18px; max-height:48px; overflow:auto; padding:3px 16px; font-size:11px; opacity:.78; overflow-wrap:anywhere; }
      .cgms-ft-diagnostics { border:1px solid rgba(127,127,127,.27); border-radius:9px; padding:5px 8px; font-size:11px; }
      .cgms-ft-diagnostics > summary { cursor:pointer; font-weight:650; }
      .cgms-ft-diagnostics-actions { display:flex; align-items:center; flex-wrap:wrap; gap:7px; padding:8px 0 5px; }
      .cgms-ft-diagnostics-actions > span { opacity:.73; font-size:10px; }
      .cgms-ft-recap-box { margin:8px 0 4px; padding-top:8px; border-top:1px solid rgba(127,127,127,.25); }
      .cgms-ft-recap-box strong { display:block; margin-bottom:3px; font-size:11px; }
      .cgms-ft-recap-box p { font-size:10px; opacity:.78; margin:4px 0 7px; }
      .cgms-ft-recap-box input { flex:1 1 230px; width:100%; max-width:490px; min-width:180px; }
      .cgms-ft-recap-select-row { display:flex; gap:8px; align-items:center; flex-wrap:wrap; padding:4px 0; }
      .cgms-ft-recap-select-row label { font-size:11px; font-weight:600; white-space:nowrap; }
      .cgms-ft-recap-select-row select { flex:1 1 440px; min-width:220px; max-width:100%; width:100%; min-height:32px; box-sizing:border-box; }
      .cgms-ft-recap-select-status { font-size:10px; opacity:.8; padding:2px 0 5px; }
      .cgms-ft-recap-box pre { max-height:260px; }
      .cgms-ft-diagnostics-preview { margin:4px 0 7px; padding:8px; max-height:180px; overflow:auto; white-space:pre-wrap; overflow-wrap:anywhere; border-radius:7px; background:rgba(127,127,127,.08); user-select:text; font:10px/1.45 ui-monospace,SFMono-Regular,Menlo,Consolas,monospace; }
      .cgms-ft-results { flex:1 1 0; min-height:0; overflow:auto; overscroll-behavior:contain; overflow-anchor:none; padding:10px 12px 18px; }
      .cgms-ft-empty { padding:42px 20px; text-align:center; opacity:.6; }
      .cgms-ft-result { border:1px solid rgba(127,127,127,.17); border-radius:12px; padding:10px 11px; margin:0 0 8px; background:color-mix(in srgb, Canvas 97%, #10a37f 3%); }
      .cgms-ft-result-head { display:flex; gap:10px; align-items:flex-start; justify-content:space-between; flex-wrap:wrap; }
      .cgms-ft-title { color:inherit; font-weight:700; text-decoration:none; min-width:0; overflow-wrap:anywhere; }
      .cgms-ft-title:hover { text-decoration:underline; }
      .cgms-ft-result-head b { flex:0 0 auto; font-size:11px; color:#10a37f; }
      .cgms-ft-result-actions { flex:0 1 auto; min-width:0; max-width:100%; display:flex; align-items:center; gap:7px; position:relative; flex-wrap:wrap; justify-content:flex-end; }
      .cgms-ft-expand-matches { border:1px solid rgba(127,127,127,.26); border-radius:7px; padding:3px 7px; background:Canvas; color:inherit; cursor:pointer; white-space:nowrap; font:650 10px/1.2 system-ui,sans-serif; }
      .cgms-ft-expand-matches:hover:not(:disabled) { background:color-mix(in srgb, Canvas 90%, #10a37f 10%); }
      .cgms-ft-expand-matches:disabled { opacity:.58; cursor:progress; }
      .cgms-ft-one-export { position:relative; }
      .cgms-ft-one-export > summary { list-style:none; cursor:pointer; user-select:none; white-space:nowrap; border:1px solid rgba(127,127,127,.26); border-radius:7px; padding:3px 7px; font-size:10px; font-weight:650; background:Canvas; }
      .cgms-ft-one-export > summary::-webkit-details-marker { display:none; }
      .cgms-ft-one-export > summary:hover { background:color-mix(in srgb, Canvas 90%, #10a37f 10%); }
      .cgms-ft-one-export-menu { position:absolute; z-index:12; right:0; top:calc(100% + 5px); min-width:112px; display:grid; gap:3px; padding:5px; border:1px solid rgba(127,127,127,.28); border-radius:9px; background:Canvas; box-shadow:0 8px 28px rgba(0,0,0,.24); }
      /* Result menus expand inside the scrolling content, including the last row. */
      .cgms-ft-results .cgms-ft-one-export-menu { position:static; margin-top:5px; }
      .cgms-ft-one-export-menu button { border:0; border-radius:6px; padding:6px 8px; text-align:left; background:transparent; color:inherit; cursor:pointer; font:600 10px/1.2 system-ui,sans-serif; }
      .cgms-ft-one-export-menu button:hover { background:rgba(16,163,127,.12); color:#0b8065; }
      .cgms-ft-meta { margin-top:3px; font-size:10px; opacity:.62; }
      .cgms-ft-snippets { display:grid; gap:5px; margin-top:7px; font-size:11px; }
      .cgms-ft-snippets > div { white-space:pre-wrap; overflow-wrap:anywhere; padding:6px 8px; border-radius:8px; background:rgba(127,127,127,.07); }
      .cgms-ft-snippets mark, .cgms-ft-allmatches mark { background:#ffe36e; color:#111; border-radius:3px; padding:0 1px; }
      .cgms-ft-allmatches { display:grid; gap:8px; margin-top:8px; }
      .cgms-ft-allmatches-head { font-size:10px; font-weight:700; opacity:.72; }
      .cgms-ft-fullmatch { border:1px solid rgba(127,127,127,.14); border-radius:9px; background:rgba(127,127,127,.055); overflow:hidden; }
      .cgms-ft-fullmatch-head { display:flex; align-items:center; gap:6px; padding:5px 8px; border-bottom:1px solid rgba(127,127,127,.11); font-size:9.5px; opacity:.78; }
      .cgms-ft-fullmatch-text { white-space:pre-wrap; overflow-wrap:anywhere; padding:8px 9px; font-size:11px; line-height:1.48; }
      .cgms-ft-role { display:inline-block; min-width:31px; margin-right:6px; padding:1px 5px; border-radius:999px; font-size:9px; font-weight:700; text-align:center; vertical-align:1px; }
      .cgms-ft-role.user { background:rgba(60,120,255,.14); }
      .cgms-ft-role.assistant { background:rgba(16,163,127,.14); }
      .cgms-ft-foot { flex:none; box-sizing:border-box; max-height:54px; overflow:auto; padding:8px 14px; border-top:1px solid rgba(127,127,127,.15); font-size:10px; opacity:.62; }
      @media (max-width:650px) {
        #${APP_ID}-fulltext { padding:6px; }
        .cgms-ft-card { height:100%; border-radius:13px; }
        .cgms-ft-titlebar h2 { font-size:14px; }
        .cgms-ft-card > .cgms-ft-searchbar .cgms-ft-query-wrap { flex-basis:100%; }
        .cgms-ft-head { max-height:33%; }
        .cgms-ft-foot { max-height:36px; }
      }
      @media (max-height:520px) {
        #${APP_ID}-fulltext { padding:6px; }
        .cgms-ft-head { max-height:27%; }
        .cgms-ft-foot { max-height:25px; padding:3px 12px; }
        .cgms-ft-activity { max-height:26px; }
      }
      #${APP_ID}-toast-host { position:fixed; left:50%; bottom:24px; transform:translateX(-50%); z-index:2147483647; display:flex; flex-direction:column; gap:7px; pointer-events:none; }
      .cgms-toast { opacity:0; transform:translateY(8px); transition:.2s; background:#222; color:#fff; padding:9px 12px; border-radius:9px; box-shadow:0 5px 20px rgba(0,0,0,.25); max-width:min(560px,80vw); }
      .cgms-toast.show { opacity:1; transform:none; }
      .cgms-toast.error { background:#8d2828; } .cgms-toast.warn { background:#795a12; }
      @media (max-width:650px) {
        #${APP_ID}-panel { top:6px; right:6px; bottom:6px; width:calc(100vw - 12px); }
        .cgms-grid { grid-template-columns:1fr; }
      }
    `;
    document.head.appendChild(style);
  }

  function buildUI() {
    if (document.getElementById(`${APP_ID}-panel`)) return;
    installStyles();

    const fab = document.createElement('button');
    fab.id = `${APP_ID}-fab`;
    fab.textContent = '📚 物量順';
    fab.title = 'ChatGPTのチャットを物量順に見る';
    document.body.appendChild(fab);

    const panel = document.createElement('aside');
    panel.id = `${APP_ID}-panel`;
    panel.innerHTML = `
      <div class="cgms-head">
        <div class="cgms-headline">
          <strong>📚 Chat Mass Sorter</strong>
          <button class="cgms-x" id="${APP_ID}-close" title="閉じる">×</button>
        </div>
        <button class="cgms-btn" id="${APP_ID}-autosync" type="button" aria-pressed="false">自動バックアップ：OFF</button>
        <div class="cgms-actions">
          <button class="cgms-btn primary" id="${APP_ID}-scan" title="前回同期以降の新規・更新チャットだけ確認します">今すぐ差分同期</button>
          <button class="cgms-btn" id="${APP_ID}-reconcile" title="一覧を最初から読み直し、削除や移動も含めて索引を照合します。本文は更新分だけです">完全照合</button>
          <button class="cgms-btn" id="${APP_ID}-force" title="索引を完全照合したうえで、全チャット本文も読み直します">本文も全件再解析</button>
          <button class="cgms-btn" id="${APP_ID}-export" title="取得済みの全チャット統計をCSVに書き出します。解析途中でも出力できます">CSV出力</button>
          <div class="cgms-current-chat-export" title="いま開いているトークを全文DBから出力します">
            <span>現在のトーク</span>${singleChatExportMenu({ current: true })}
          </div>
          <button class="cgms-btn primary" id="${APP_ID}-fulltext-open" title="自分の質問とGPT回答の全文をローカル保存し、本文キーワード検索します">🔎 本文検索</button>
          <button class="cgms-btn" id="${APP_ID}-diagnostics-open" title="全文DB取得・保存の失敗原因と対象チャットを確認します">🧾 診断ログ</button>
          <button class="cgms-btn" id="${APP_ID}-layout">ボタン配置</button>
          <button class="cgms-btn" id="${APP_ID}-stop" disabled>停止</button>
        </div>
        <div class="cgms-grid">
          <input class="cgms-input" id="${APP_ID}-search" type="search" placeholder="タイトル / プロジェクト名で絞り込み">
          <select class="cgms-select" id="${APP_ID}-sort">
            <option value="mass">総合物量</option>
            <option value="chars">総文字数</option>
            <option value="messages">メッセージ数</option>
            <option value="turns">往復数</option>
            <option value="attachments">添付数</option>
            <option value="artifacts">成果物・コード系</option>
            <option value="updated">最終更新</option>
            <option value="created">作成日</option>
          </select>
        </div>
        <div class="cgms-options">
          <label class="cgms-check"><input id="${APP_ID}-desc" type="checkbox" checked><span class="cgms-checkmark" aria-hidden="true"></span>多い/新しい順</label>
          <label class="cgms-check"><input id="${APP_ID}-projects" type="checkbox" checked><span class="cgms-checkmark" aria-hidden="true"></span>Projects含む</label>
          <label class="cgms-check"><input id="${APP_ID}-archived" type="checkbox"><span class="cgms-checkmark" aria-hidden="true"></span>アーカイブ含む</label>
          <label class="cgms-check"><input id="${APP_ID}-onlyscanned" type="checkbox"><span class="cgms-checkmark" aria-hidden="true"></span>解析済みのみ</label>
          <select class="cgms-select" id="${APP_ID}-source" style="width:auto;min-height:26px;padding:2px 5px">
            <option value="all">すべて</option>
            <option value="normal">通常</option>
            <option value="project">Project</option>
            <option value="archived">アーカイブ</option>
          </select>
        </div>
        <div class="cgms-progress"><i id="${APP_ID}-bar"></i></div>
        <div class="cgms-statusline"><span id="${APP_ID}-status">未解析です。</span><span id="${APP_ID}-progress-text"></span></div>
      </div>
      <div class="cgms-summary" id="${APP_ID}-summary">0件</div>
      <div id="${APP_ID}-list"><div class="cgms-empty">初回だけ全件の索引を作り、以後は起動時に新規・更新分だけ同期します。</div></div>
      <div class="cgms-foot">
        <span>初回全件 → 以後差分。キャッシュはスクリプト更新後も継承。</span>
        <button id="${APP_ID}-clear">統計キャッシュ削除</button>
      </div>
    `;
    document.body.appendChild(panel);

    const fullText = document.createElement('div');
    fullText.id = `${APP_ID}-fulltext`;
    fullText.innerHTML = `
      <section class="cgms-ft-card" role="dialog" aria-modal="true" aria-label="ChatGPT全文検索">
          <div class="cgms-ft-titlebar">
            <h2>🔎 チャット本文キーワード検索</h2>
            <button type="button" class="cgms-btn cgms-ft-back-search" id="${APP_ID}-ft-back-search">検索に戻る</button>
            <button class="cgms-x" id="${APP_ID}-ft-close" title="閉じる" aria-label="閉じる">×</button>
          </div>
          <div class="cgms-ft-searchbar">
            <div class="cgms-ft-query-wrap">
              <input class="cgms-input" id="${APP_ID}-ft-query" type="text" autocomplete="off" spellcheck="false" placeholder='本文を検索。空白区切り=複数語、"完全一致の句" も可'>
              <button type="button" class="cgms-ft-query-reset" id="${APP_ID}-ft-query-reset" title="検索語と検索結果をリセット" aria-label="検索をリセット">×</button>
            </div>
            <button class="cgms-btn" id="${APP_ID}-ft-search-btn" title="通常はIME変換未確定中を含め、入力1文字ごとに自動検索します。必要なときだけ手動で再実行できます">再検索</button>
            <button class="cgms-btn" id="${APP_ID}-ft-search-cancel" disabled>検索停止</button>
          </div>
        <div class="cgms-ft-head">
          <div class="cgms-ft-db-status" id="${APP_ID}-ft-db-status">本文DBを確認中…</div>
          <div class="cgms-ft-actions">
            <button class="cgms-btn primary" id="${APP_ID}-ft-build" title="未保存または更新されたチャット本文だけ取得します">本文DB構築/更新</button>
            <button class="cgms-btn" id="${APP_ID}-ft-rebuild" title="対象チャット本文をすべて再取得します">本文DB全件再取得</button>
            <button class="cgms-btn" id="${APP_ID}-ft-export-csv" title="1メッセージ1行のCSVとして全文を書き出します">全文CSV</button>
            <button class="cgms-btn" id="${APP_ID}-ft-export-jsonl" title="1チャット1行のJSONLとして全文を書き出します">全文JSONL</button>
            <button class="cgms-btn" id="${APP_ID}-ft-export-results" title="現在の検索で一致したメッセージ全文をCSVにします" disabled>検索結果CSV</button>
            <button class="cgms-btn" id="${APP_ID}-ft-aux-export" title="モデル名・表示用思考要約・表示コード/実行結果・保存済み分析表示を追加メタデータDBからJSON出力します。本文DBには触れません">モデル・思考要約・分析表示JSON</button>
            <button class="cgms-btn" id="${APP_ID}-ft-aux-import" title="追加メタデータJSONをマージ復元します">追加情報の復元</button>
            <input id="${APP_ID}-ft-aux-file" type="file" accept=".json,application/json" hidden>
            <button class="cgms-btn" id="${APP_ID}-ft-backup" title="IndexedDBの全文検索データを復元用バックアップとして保存します。構築途中でも、その時点までを保存できます">💾 DBバックアップ</button>
            <button type="button" class="cgms-btn" id="${APP_ID}-ft-retry-unavailable" title="現在のアカウントで403/404のため自動取得を一時除外した会話を、手動で再確認します。保存済み本文は削除しません">アクセス不可を再確認</button>
            <button class="cgms-btn" id="${APP_ID}-ft-restore" title="DBバックアップを現在のアカウント/ワークスペースへマージ復元します">♻ DB復元</button>
            <input id="${APP_ID}-ft-restore-file" type="file" accept=".gz,.jsonl,application/gzip,application/x-ndjson" hidden>
            <button class="cgms-btn" id="${APP_ID}-ft-clear">全文DB削除</button>
          </div>
          <details class="cgms-ft-diagnostics" id="${APP_ID}-ft-diagnostics">
            <summary id="${APP_ID}-ft-diagnostics-summary">診断ログ（確認中）</summary>
            <div class="cgms-ft-diagnostics-actions">
              <button type="button" class="cgms-btn" id="${APP_ID}-ft-diagnostics-export">📄 診断ログTXT出力</button>
              <button type="button" class="cgms-btn" id="${APP_ID}-ft-diagnostics-clear">ログのみ削除</button>
              <span>会話ID・タイトルを記録します。会話本文や認証情報は記録しません。v1.4.5以降のエラーが対象です。</span>
            </div>
            <pre id="${APP_ID}-ft-diagnostics-preview" class="cgms-ft-diagnostics-preview"></pre>
            <div class="cgms-ft-recap-box">
              <strong>🔬 思考要約・「分析済み」コード/出力診断（手動・1トークのみ）</strong>
              <p>思考要約とは別に、表示されたコード（code）・計算結果（execution_output）も調べ、取得できた表示内容は追加メタデータDBへ保存します。診断JSONは構造と文字数のみです。</p>
              <div class="cgms-ft-recap-select-row">
                <label for="${APP_ID}-ft-recap-select">候補トーク：</label>
                <select class="cgms-select" id="${APP_ID}-ft-recap-select" aria-label="思考要約付きトークをタイトルで選択" disabled><option value="">候補を読み込み中…</option></select>
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-suggestions" title="保存済みのモデル・思考要約DBから候補一覧を更新します">候補を更新</button>
              </div>
              <div class="cgms-ft-recap-select-status" id="${APP_ID}-ft-recap-select-status" aria-live="polite">候補のトーク名を選択してください。手動でURLやIDを入力することもできます。</div>
              <div class="cgms-ft-diagnostics-actions">
                <input class="cgms-input" id="${APP_ID}-ft-recap-target" placeholder="会話URLまたは会話ID（直接入力も可能）" autocomplete="off" spellcheck="false" aria-label="診断対象の会話URLまたはID">
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-probe">この1件を診断・保存</button>
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-export" disabled>📄 診断JSON出力</button>
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-activity-export" disabled>📄 コード・実行結果JSON</button>
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-dom-probe" title="現在のトークで展開した『分析済み』を、APIの構造と照合します。API通信なし">👁 画面表示を照合</button>
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-visible-export" title="今この瞬間に画面に存在する展開済み分析本文をJSON出力">📄 現在表示JSON</button>
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-collect-toggle" title="従来の一時収集モード。自動保存とは独立して動きます">▶ 表示収集開始</button>
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-collect-export" title="スクロールしながら蓄積した表示済み分析本文だけを統合JSON出力">📦 累積JSON出力</button>
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-collect-reset" title="現在の一時収集メモリだけ破棄。IndexedDBは削除しません">収集リセット</button>
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-selection-export" title="表示済みのassistant本文をマウスで選択した場合のみ、その選択部分をJSON出力します">📄 選択表示文JSON</button>
              </div>
              <div class="cgms-ft-diagnostics-actions">
                <label for="${APP_ID}-ft-tool-match" style="font-size:11px">APIに含まれるか調べる文字列（任意）：</label>
                <input class="cgms-input" id="${APP_ID}-ft-tool-match" placeholder="例：fib( または 208988（内容は診断JSONに書き出しません）" autocomplete="off" spellcheck="false">
              </div>
              <div class="cgms-ft-diagnostics-actions">
                <label class="cgms-check" style="align-items:center"><input type="checkbox" id="${APP_ID}-ft-auto-analysis" ${autoAnalysisArchiveEnabled() ? 'checked' : ''}><span class="cgms-checkmark" aria-hidden="true"></span>展開時の分析表示を自動でIndexedDBへ保存（初期設定ON）</label>
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-saved-export" title="現在開いているトークの追加メタデータDBに保存済みの表示分析をJSON出力">💾 このトークの保存済み分析JSON</button>
                <button type="button" class="cgms-btn" id="${APP_ID}-ft-recap-collection-import" title="v1.6.3で書き出した累積収集JSONを既存DBへ重複なく取り込みます">📥 収集JSONをDBへ取込</button>
                <input type="file" id="${APP_ID}-ft-recap-collection-file" accept=".json,application/json" hidden>
              </div>
              <div id="${APP_ID}-ft-recap-auto-status" class="cgms-ft-recap-select-status" aria-live="polite">自動保存の状態を確認中…</div>
              <div id="${APP_ID}-ft-recap-collect-status" class="cgms-ft-recap-select-status" aria-live="polite">収集未開始。開始後は、対象トークをスクロールして分析欄を開いてください。</div>
              <p>通常は自動保存ONのままトークを閲覧し、分析欄を展開するだけで保存されます。自動保存は会話詳細APIを再取得せず、隠された内部推論も取得しません。「表示収集開始」は従来の一時収集、累積JSON出力用です。古い累積JSONは「収集JSONをDBへ取込」で統合できます。画面に一度も描画されなかった箇所は保存されません。既存の全文DBと統計DBには触れません。</p>
              <pre id="${APP_ID}-ft-recap-output" class="cgms-ft-diagnostics-preview">まだ診断していません。候補を選んで「この1件を診断・保存」を押してください。</pre>
            </div>
          </details>
          <div class="cgms-ft-options">
            <span>モード:</span>
            <select class="cgms-select" id="${APP_ID}-ft-mode"><option value="literal">通常（文字列一致）</option><option value="fuzzy">あいまい（表記ゆれ・誤字）</option></select>
            <span>対象:</span>
            <select class="cgms-select" id="${APP_ID}-ft-role"><option value="all">自分 + GPT</option><option value="user">自分の質問だけ</option><option value="assistant">GPT回答だけ</option></select>
            <span>条件:</span>
            <select class="cgms-select" id="${APP_ID}-ft-logic"><option value="and">AND（すべて含む）</option><option value="or">OR（どれか含む）</option></select>
            <span>種類:</span>
            <select class="cgms-select" id="${APP_ID}-ft-source"><option value="all">すべて</option><option value="normal">通常</option><option value="project">Project</option><option value="archived">アーカイブ</option></select>
            <span>順番:</span>
            <select class="cgms-select" id="${APP_ID}-ft-result-sort" title="検索済み結果は再検索せず、その場で並べ替えます"><option value="best">おすすめ順</option><option value="updated_desc">最終更新：新しい順</option><option value="updated_asc">最終更新：古い順</option><option value="created_desc">作成：新しい順</option><option value="created_asc">作成：古い順</option><option value="hits_desc">ヒット数：多い順</option></select>
            <label title="現在表示中の検索結果について、一致メッセージを一括で全文表示します"><input id="${APP_ID}-ft-expand-results" type="checkbox" disabled> 一致メッセージを全部表示</label>
            <label><input id="${APP_ID}-ft-case" type="checkbox"> 大文字小文字を区別</label>
            <label><input id="${APP_ID}-ft-kana-case" type="checkbox"> ひらがなカタカナを区別</label>
            <label class="cgms-ft-fuzzy-only" hidden><input id="${APP_ID}-ft-aliases-enabled" type="checkbox" checked> 類義語・略称</label>
            <label class="cgms-ft-fuzzy-only" hidden><input id="${APP_ID}-ft-typo" type="checkbox" checked> 誤字1〜2文字</label>
          </div>
          <details class="cgms-ft-dict cgms-ft-fuzzy-only" hidden>
            <summary>カスタム同義語・略称辞書（任意）</summary>
            <textarea id="${APP_ID}-ft-custom-aliases" placeholder="1行1グループ：6sp = iPhone 6s Plus = 6s Plus&#10;GX200 = GX-200"></textarea>
          </details>
        </div>
        <div class="cgms-ft-activity" id="${APP_ID}-ft-activity">IME変換未確定中も含め、入力1文字ごとに自動検索します。通常モードは文字列一致、あいまいモードは表記ゆれ・略称/類義語・誤字を吸収します。</div>
        <div class="cgms-ft-results" id="${APP_ID}-ft-results"><div class="cgms-ft-empty">検索結果はここに表示されます。</div></div>
        <div class="cgms-ft-foot">本文はこのブラウザのIndexedDBにのみ保存します。検索対象は現在の会話ブランチに表示される user / assistant メッセージ全文です。DBバックアップは構築途中でもその時点までを保存でき、全文DBに加えて統計キャッシュ/索引も同梱します。別ブラウザでは現在ログイン中のスコープへ安全にマージ復元します。</div>
      </section>`;
    document.body.appendChild(fullText);

    const editor = document.createElement('div');
    editor.id = `${APP_ID}-editor`;
    editor.innerHTML = `
      <div class="cgms-editor-card">
        <h2>ボタン配置エディタ</h2>
        <p>緑の枠が付いた実際の「物量順」ボタンを、そのまま好きな場所へドラッグできます。</p>
        <div class="cgms-editor-grid">
          <label class="cgms-editor-field">X（左から px）<input id="${APP_ID}-fab-x" type="number" min="0" step="1"></label>
          <label class="cgms-editor-field">Y（上から px）<input id="${APP_ID}-fab-y" type="number" min="0" step="1"></label>
          <label class="cgms-editor-field">幅（px）<input id="${APP_ID}-fab-width" type="number" min="70" max="360" step="1"></label>
          <label class="cgms-editor-field">高さ（px）<input id="${APP_ID}-fab-height" type="number" min="28" max="100" step="1"></label>
          <label class="cgms-editor-field">文字サイズ（px）<input id="${APP_ID}-fab-fontSize" type="number" min="9" max="28" step="1"></label>
          <label class="cgms-editor-field wide">ボタン名<input id="${APP_ID}-fab-label" type="text" maxlength="40"></label>
        </div>
        <div class="cgms-editor-presets">
          <button class="cgms-btn" data-fab-preset="top-left">↖ 左上</button>
          <button class="cgms-btn" data-fab-preset="top-right">↗ 右上</button>
          <button class="cgms-btn" data-fab-preset="bottom-left">↙ 左下</button>
          <button class="cgms-btn" data-fab-preset="bottom-right">↘ 右下</button>
          <button class="cgms-btn" id="${APP_ID}-fab-reset">初期位置</button>
        </div>
        <div class="cgms-editor-note">ブラウザの拡大・縮小やウィンドウサイズ変更でも、画面内の同じ相対位置を保つように固定します。</div>
        <div class="cgms-editor-actions">
          <button class="cgms-btn" id="${APP_ID}-fab-cancel">キャンセル</button>
          <button class="cgms-btn primary" id="${APP_ID}-fab-save">この配置を保存</button>
        </div>
      </div>`;
    document.body.appendChild(editor);

    const sortControl = document.getElementById(`${APP_ID}-sort`);
    const descControl = document.getElementById(`${APP_ID}-desc`);
    const projectsControl = document.getElementById(`${APP_ID}-projects`);
    const archivedControl = document.getElementById(`${APP_ID}-archived`);
    const autoSyncControl = document.getElementById(`${APP_ID}-autosync`);
    if (sortControl instanceof HTMLSelectElement) sortControl.value = state.settings.sort;
    if (descControl instanceof HTMLInputElement) descControl.checked = state.settings.direction !== 'asc';
    if (projectsControl instanceof HTMLInputElement) projectsControl.checked = Boolean(state.settings.includeProjects);
    if (archivedControl instanceof HTMLInputElement) archivedControl.checked = Boolean(state.settings.includeArchived);
    syncAutoControl();
    applyFabSettings();
    // One-time migration of v1.2.7-and-earlier pixel-only positions. This keeps
    // the current visual position on first launch, then makes future zooms stable.
    if (state.settings.fab?.xRatio == null || state.settings.fab?.yRatio == null) {
      const migratedFab = resolvedFabSettings(state.settings.fab);
      state.settings.fab = { ...state.settings.fab, ...migratedFab };
      saveFabLayout(state.settings.fab);
      saveJson(SETTINGS_KEY, state.settings);
    }
    setupFabDrag(fab);

    fab.onclick = () => {
      if (fab.classList.contains('editing')) return;
      panel.classList.toggle('open');
      if (panel.classList.contains('open')) syncAutoControl();
      else closeAnySingleExportMenus();
    };
    document.getElementById(`${APP_ID}-close`).onclick = () => {
      closeAnySingleExportMenus();
      panel.classList.remove('open');
    };
    document.getElementById(`${APP_ID}-scan`).onclick = () => startScan();
    document.getElementById(`${APP_ID}-reconcile`).onclick = () => startScan({ fullReconcile: true });
    document.getElementById(`${APP_ID}-force`).onclick = () => startScan({ fullReconcile: true, forceDetails: true });
    // Both the sorted list and "current chat" toolbar use one shared export
    // path. This handler never navigates away from the conversation anchor.
    // A dropdown in one of the last visible rows should open upward if opening
    // downward would be clipped by the scrollable list viewport.
    panel.addEventListener('toggle', e => {
      const details = e.target;
      if (!(details instanceof HTMLDetailsElement) || !details.matches('.cgms-list-export')) return;
      const menu = details.querySelector('.cgms-ft-one-export-menu');
      if (!(menu instanceof HTMLElement)) return;
      menu.style.top = '';
      menu.style.bottom = '';
      const listViewport = details.closest(`#${APP_ID}-list`);
      if (!details.open || !(listViewport instanceof HTMLElement)) return;
      const availableBelow = listViewport.getBoundingClientRect().bottom - details.getBoundingClientRect().bottom;
      if (availableBelow < menu.offsetHeight + 8) {
        menu.style.top = 'auto';
        menu.style.bottom = 'calc(100% + 5px)';
      }
    }, true);
    panel.addEventListener('click', e => {
      const target = e.target;
      if (!(target instanceof Element)) return;
      const action = target.closest('button[data-cgms-export-format]');
      if (!(action instanceof HTMLButtonElement)) return;
      e.preventDefault();
      e.stopPropagation();
      const format = action.dataset.cgmsExportFormat || 'md';
      const current = action.dataset.cgmsExportCurrent === 'true';
      const id = current ? currentPageConversationId() : action.dataset.cgmsExportId;
      closeAnySingleExportMenus();
      if (!id) {
        toast('現在のトークが開かれていません。チャット本文を開いてから実行してください。', 'warn');
        return;
      }
      void exportSingleFullTextChat(id, format);
    });
    // Outside clicks, another menu, Escape and panel close all dismiss menus.
    // Capture-phase handler also works for menus added by subsequent renderList().
    document.addEventListener('pointerdown', e => {
      const target = e.target;
      const within = target instanceof Element ? target.closest('details.cgms-ft-one-export') : null;
      closeAnySingleExportMenus(within instanceof HTMLDetailsElement ? within : null);
    }, true);
    document.addEventListener('keydown', e => {
      if (e.key === 'Escape') closeAnySingleExportMenus();
    });
    document.getElementById(`${APP_ID}-export`).onclick = exportCsv;
    document.getElementById(`${APP_ID}-fulltext-open`).onclick = () => openFullTextPanel();
    document.getElementById(`${APP_ID}-diagnostics-open`).onclick = () => openFullTextPanel({ diagnostics: true });
    // Also handle opening the diagnostics <details> manually from the search
    // screen (and collapsing it again), not only the main diagnostic button.
    document.getElementById(`${APP_ID}-ft-diagnostics`).addEventListener('toggle', event => {
      const details = event.currentTarget;
      const overlay = document.getElementById(`${APP_ID}-fulltext`);
      if (!(details instanceof HTMLDetailsElement) || !(overlay instanceof HTMLElement)) return;
      overlay.classList.toggle('diagnostics-view', details.open && overlay.classList.contains('open'));
      if (!details.open) {
        const head = overlay.querySelector('.cgms-ft-head');
        if (head) head.scrollTop = 0;
      }
    });
    document.getElementById(`${APP_ID}-ft-back-search`).onclick = () => {
      const details = document.getElementById(`${APP_ID}-ft-diagnostics`);
      if (details instanceof HTMLDetailsElement) details.open = false;
      fullText.classList.remove('diagnostics-view');
      fullText.querySelector('.cgms-ft-head').scrollTop = 0;
      document.getElementById(`${APP_ID}-ft-query`)?.focus({ preventScroll: true });
    };
    document.getElementById(`${APP_ID}-ft-diagnostics-export`).onclick = exportDiagnosticLog;
    document.getElementById(`${APP_ID}-ft-diagnostics-clear`).onclick = clearDiagnosticLog;
    document.getElementById(`${APP_ID}-ft-recap-suggestions`).onclick = () => { void populateRecapDiagnosticSuggestions(); };
    document.getElementById(`${APP_ID}-ft-recap-select`).onchange = () => {
      const select = document.getElementById(`${APP_ID}-ft-recap-select`);
      const selectedId = select instanceof HTMLSelectElement ? select.value : '';
      if (selectedId && recapIdFromInput(selectedId)) {
        const input = document.getElementById(`${APP_ID}-ft-recap-target`);
        if (input instanceof HTMLInputElement) input.value = selectedId;
      }
    };
    document.getElementById(`${APP_ID}-ft-recap-target`).oninput = () => {
      const select = document.getElementById(`${APP_ID}-ft-recap-select`);
      const input = document.getElementById(`${APP_ID}-ft-recap-target`);
      if (select instanceof HTMLSelectElement && input instanceof HTMLInputElement && select.value !== recapIdFromInput(input.value)) {
        select.value = '';
      }
    };
    document.getElementById(`${APP_ID}-ft-recap-probe`).onclick = () => { void runRecapStructureDiagnostic(); };
    document.getElementById(`${APP_ID}-ft-recap-export`).onclick = exportRecapStructureDiagnostic;
    document.getElementById(`${APP_ID}-ft-recap-activity-export`).onclick = () => { void exportOneConversationToolActivity(); };
    document.getElementById(`${APP_ID}-ft-recap-dom-probe`).onclick = compareCurrentRenderedAnalysis;
    document.getElementById(`${APP_ID}-ft-recap-visible-export`).onclick = exportCurrentRenderedAnalysisSnapshot;
    document.getElementById(`${APP_ID}-ft-recap-collect-toggle`).onclick = toggleRenderedAnalysisCapture;
    document.getElementById(`${APP_ID}-ft-recap-collect-export`).onclick = exportCollectedRenderedAnalysis;
    document.getElementById(`${APP_ID}-ft-recap-collect-reset`).onclick = resetRenderedAnalysisCapture;
    const autoAnalysisCheck = document.getElementById(`${APP_ID}-ft-auto-analysis`);
    if (autoAnalysisCheck instanceof HTMLInputElement) autoAnalysisCheck.onchange = () => switchAutoAnalysisArchive(autoAnalysisCheck.checked);
    document.getElementById(`${APP_ID}-ft-recap-saved-export`).onclick = () => { void exportSavedRenderedAnalysisForCurrentChat(); };
    const analysisCollectionInput = document.getElementById(`${APP_ID}-ft-recap-collection-file`);
    document.getElementById(`${APP_ID}-ft-recap-collection-import`).onclick = () => {
      if (analysisCollectionInput instanceof HTMLInputElement) { analysisCollectionInput.value = ''; analysisCollectionInput.click(); }
    };
    if (analysisCollectionInput instanceof HTMLInputElement) analysisCollectionInput.addEventListener('change', () => {
      if (analysisCollectionInput.files?.[0]) void importRenderedAnalysisCollection(analysisCollectionInput.files[0]);
    });
    autoAnalysisArchiveStatus('展開された表示分析だけを自動保存します。過去の未表示部分は取得しません。');
    updateRenderedAnalysisCaptureStatus();
    document.getElementById(`${APP_ID}-ft-recap-selection-export`).onclick = exportExplicitRenderedSelection;
    document.addEventListener('selectionchange', rememberExplicitVisibleSelection);
    refreshDiagnosticPreview();
    document.getElementById(`${APP_ID}-ft-close`).onclick = closeFullTextPanel;
    document.getElementById(`${APP_ID}-ft-build`).onclick = () => buildFullTextDatabase({ force: false });
    document.getElementById(`${APP_ID}-ft-rebuild`).onclick = () => buildFullTextDatabase({ force: true });
    document.getElementById(`${APP_ID}-ft-retry-unavailable`).onclick = () => { void retryUnavailableChats().catch(err => { diagnosticLog('error', 'unavailable_retry', { err }); toast('アクセス不可の再確認を開始できませんでした。診断ログを確認してください。', 'error'); }); };
    document.getElementById(`${APP_ID}-ft-export-csv`).onclick = exportFullTextCsv;
    document.getElementById(`${APP_ID}-ft-export-jsonl`).onclick = exportFullTextJsonl;
    document.getElementById(`${APP_ID}-ft-export-results`).onclick = exportFullTextSearchResultsCsv;
    document.getElementById(`${APP_ID}-ft-aux-export`).onclick = exportAuxiliaryMetadata;
    const auxFileInput = document.getElementById(`${APP_ID}-ft-aux-file`);
    document.getElementById(`${APP_ID}-ft-aux-import`).onclick = () => {
      if (auxFileInput instanceof HTMLInputElement) { auxFileInput.value = ''; auxFileInput.click(); }
    };
    if (auxFileInput instanceof HTMLInputElement) auxFileInput.addEventListener('change', () => {
      if (auxFileInput.files?.[0]) void importAuxiliaryMetadata(auxFileInput.files[0]);
    });
    document.getElementById(`${APP_ID}-ft-backup`).onclick = exportFullTextBackup;
    const ftRestoreFile = document.getElementById(`${APP_ID}-ft-restore-file`);
    document.getElementById(`${APP_ID}-ft-restore`).onclick = () => {
      if (ftRestoreFile instanceof HTMLInputElement) {
        ftRestoreFile.value = '';
        ftRestoreFile.click();
      }
    };
    if (ftRestoreFile instanceof HTMLInputElement) {
      ftRestoreFile.addEventListener('change', () => {
        const file = ftRestoreFile.files?.[0];
        if (file) importFullTextBackup(file);
      });
    }
    document.getElementById(`${APP_ID}-ft-clear`).onclick = clearFullTextDatabase;
    document.getElementById(`${APP_ID}-ft-search-btn`).onclick = () => requestFullTextSearch({ manual: true });
    document.getElementById(`${APP_ID}-ft-search-cancel`).onclick = stopFullTextSearch;
    const ftBulkExpand = document.getElementById(`${APP_ID}-ft-expand-results`);
    if (ftBulkExpand instanceof HTMLInputElement && ftBulkExpand.type === 'checkbox') {
      ftBulkExpand.addEventListener('change', () => { void toggleBulkExpandedFullTextResults(ftBulkExpand.checked); });
    }
    const ftMode = document.getElementById(`${APP_ID}-ft-mode`);
    const ftAliases = document.getElementById(`${APP_ID}-ft-custom-aliases`);
    const ftResultSort = document.getElementById(`${APP_ID}-ft-result-sort`);
    if (ftResultSort instanceof HTMLSelectElement) {
      ftResultSort.value = fullTextSortMode();
      ftResultSort.addEventListener('change', () => {
        state.settings.fullTextResultSort = ftResultSort.value;
        saveSettings('fullTextResultSort');
        sortFullTextSearchResults();
        state.fullTextRenderLimit = FULLTEXT_RENDER_LIMIT_DEFAULT;
        renderFullTextSearchResults();
        const resultHost = document.getElementById(`${APP_ID}-ft-results`);
        if (resultHost) resultHost.scrollTop = 0;
        if (state.fullTextSearchResults.length > 0) {
          setFullTextActivity(`検索結果 ${fmtInt(state.fullTextSearchResults.length)}件を${fullTextSortLabel()}に並べ替えました。`);
        }
      });
    }
    const syncFuzzyControls = () => {
      const fuzzy = ftMode instanceof HTMLSelectElement && ftMode.value === 'fuzzy';
      document.querySelectorAll(`#${APP_ID}-fulltext .cgms-ft-fuzzy-only`).forEach(el => { if (el instanceof HTMLElement) el.hidden = !fuzzy; });
      setFullTextActivity(fuzzy
        ? 'あいまいモード：全角/半角・空白・ハイフン・長音・書き込み/書込などの表記差を吸収し、略称/類義語と誤字1〜2文字も拾います。ひらがな/カタカナはチェックOFFなら同一視します。'
        : '通常モード：部分一致検索です。デフォルトでは大文字小文字・ひらがな/カタカナを区別しません。');
    };
    if (ftMode instanceof HTMLSelectElement) ftMode.addEventListener('change', () => { syncFuzzyControls(); requestFullTextSearch(); });
    if (ftAliases instanceof HTMLTextAreaElement) {
      ftAliases.value = String(state.settings.fullTextFuzzyAliases || '');
      ftAliases.addEventListener('change', () => {
        state.settings.fullTextFuzzyAliases = ftAliases.value;
        saveSettings('fullTextFuzzyAliases');
        toast('カスタム検索辞書を保存しました。');
        requestFullTextSearch();
      });
    }
    syncFuzzyControls();
    const ftQuery = document.getElementById(`${APP_ID}-ft-query`);
    const ftQueryReset = document.getElementById(`${APP_ID}-ft-query-reset`);
    let ftQueryComposing = false;
    let ftSuppressLiveSearch = false;
    let ftLastLiveQueryValue = '';
    let ftSuppressTimer = 0;
    const FT_POINTER_SUPPRESS_MS = 250;
    const clearLiveSearchPointerSuppression = () => {
      ftSuppressLiveSearch = false;
      if (ftSuppressTimer) clearTimeout(ftSuppressTimer);
      ftSuppressTimer = 0;
    };
    const suppressLiveSearchForPointerAction = () => {
      ftSuppressLiveSearch = true;
      if (ftSuppressTimer) clearTimeout(ftSuppressTimer);
      // A pointer press outside the query can blur the field and make the IME emit
      // compositionend/input as a side effect. Keep those focus-loss events from
      // launching a fresh full-corpus scan. Real typing resumes immediately on focus.
      ftSuppressTimer = setTimeout(clearLiveSearchPointerSuppression, FT_POINTER_SUPPRESS_MS);
    };
    const requestLiveSearchFromQuery = () => {
      if (!(ftQuery instanceof HTMLInputElement) || ftSuppressLiveSearch) return;
      const value = ftQuery.value;
      if (value === ftLastLiveQueryValue) return;
      ftLastLiveQueryValue = value;
      requestFullTextSearch();
    };
    if (ftQuery instanceof HTMLInputElement) {
      // v1.3.8 restores true IME live search: the unconfirmed composition string is
      // searched on every input event as well. Thus か -> かめ -> かめら updates the
      // result set before Enter/変換確定, just like ordinary Latin-key input.
      ftQuery.addEventListener('compositionstart', () => { ftQueryComposing = true; });
      ftQuery.addEventListener('compositionupdate', () => {
        // Most browsers also fire input during composition. This microtask is only a
        // fallback for engines that expose the updated value on compositionupdate
        // without a matching input event; value de-duplication prevents double scans.
        queueMicrotask(() => {
          if (ftQueryComposing) requestLiveSearchFromQuery();
        });
      });
      ftQuery.addEventListener('compositionend', () => {
        ftQueryComposing = false;
        // Some engines perform the final value mutation at compositionend. Do not
        // depend on Enter/confirmation; search it if no input event already did so.
        setTimeout(() => {
          if (ftSuppressLiveSearch || document.activeElement !== ftQuery) return;
          requestLiveSearchFromQuery();
        }, 0);
      });
      // No debounce by design: every input event, including isComposing=true IME
      // events, requests a new generation. The search engine cancels the obsolete
      // generation and coalesces rapid typing into the newest query.
      ftQuery.addEventListener('input', () => {
        updateFullTextQueryResetButton();
        requestLiveSearchFromQuery();
      });
      ftQuery.addEventListener('keydown', e => {
        // Enter while an IME candidate is open belongs to the IME. Live search has
        // already been following the composing value, so do not hijack that key.
        if (e.key === 'Enter' && (ftQueryComposing || e.isComposing)) return;
        if (e.key === 'Enter') {
          e.preventDefault();
          ftLastLiveQueryValue = ftQuery.value;
          requestFullTextSearch({ manual: true });
        }
      });
      ftQuery.addEventListener('focus', () => {
        // Reopening/refocusing after a pointer action must never inherit suppression.
        // Do not wait for the 250ms guard if the user has returned to typing.
        ftQueryComposing = false;
        clearLiveSearchPointerSuppression();
        ftLastLiveQueryValue = ftQuery.value;
      });
    }
    updateFullTextQueryResetButton();
    if (ftQueryReset instanceof HTMLButtonElement) {
      // Keep the query focused and avoid blur-driven IME commits when the reset X is
      // pressed. The reset is explicit, so it cancels any in-flight generation and
      // clears hits immediately without starting a new full-corpus scan.
      ftQueryReset.addEventListener('pointerdown', e => {
        e.preventDefault();
        e.stopPropagation();
      });
      ftQueryReset.addEventListener('click', e => {
        e.preventDefault();
        e.stopPropagation();
        closeFullTextExportMenus();
        if (ftQuery instanceof HTMLInputElement) {
          ftQuery.value = '';
          ftLastLiveQueryValue = '';
          ftQueryComposing = false;
        }
        clearLiveSearchPointerSuppression();
        clearFullTextSearchForEmptyQuery();
        updateFullTextQueryResetButton();
        ftQuery?.focus();
      });
    }
    [`${APP_ID}-ft-role`, `${APP_ID}-ft-logic`, `${APP_ID}-ft-source`, `${APP_ID}-ft-case`, `${APP_ID}-ft-kana-case`, `${APP_ID}-ft-aliases-enabled`, `${APP_ID}-ft-typo`].forEach(id => {
      const el = document.getElementById(id);
      if (el) el.addEventListener('change', () => requestFullTextSearch());
    });
    // Native <details> is convenient for each result's export menu, but by
    // default it stays open until its own summary is clicked again. Close open
    // menus whenever the user presses anywhere else in the full-text dialog.
    // Capture-phase pointerdown runs before focus leaves the query. If the query is
    // focused, suppress only the blur/IME-commit side effect of that pointer action;
    // option-change/manual-search handlers still run normally on their own events.
    fullText.addEventListener('pointerdown', e => {
      const target = e.target;
      if (!(target instanceof Element)) return;
      const exportDetails = target.closest('details.cgms-ft-one-export');
      closeFullTextExportMenus(exportDetails instanceof HTMLDetailsElement ? exportDetails : null);
      if (ftQuery instanceof HTMLInputElement && document.activeElement === ftQuery && target !== ftQuery) {
        suppressLiveSearchForPointerAction();
      }
    }, true);
    // If a click on a non-focusable area did not actually blur the query, the guard
    // is no longer needed. Clear it on pointerup so immediate continued typing is
    // never lost merely because the user clicked a snippet or empty area.
    const releasePointerGuardIfQueryStillFocused = () => {
      if (ftQuery instanceof HTMLInputElement && document.activeElement === ftQuery) {
        clearLiveSearchPointerSuppression();
      }
    };
    fullText.addEventListener('pointerup', releasePointerGuardIfQueryStillFocused, true);
    fullText.addEventListener('pointercancel', releasePointerGuardIfQueryStillFocused, true);
    fullText.addEventListener('click', e => { if (e.target === fullText) closeFullTextPanel(); });
    document.addEventListener('keydown', e => {
      if (e.key === 'Escape' && fullText.classList.contains('open')) closeFullTextPanel();
    });
    document.getElementById(`${APP_ID}-layout`).onclick = openFabEditor;
    document.getElementById(`${APP_ID}-stop`).onclick = stopScan;
    document.getElementById(`${APP_ID}-clear`).onclick = clearCache;

    const mainSearch = document.getElementById(`${APP_ID}-search`);
    if (mainSearch instanceof HTMLInputElement) mainSearch.oninput = () => {
      state.currentFilter = mainSearch.value || '';
      renderList();
    };
    if (sortControl instanceof HTMLSelectElement) sortControl.onchange = () => {
      state.settings.sort = sortControl.value;
      saveSettings('sort');
      renderList();
    };
    if (descControl instanceof HTMLInputElement) descControl.onchange = () => {
      state.settings.direction = descControl.checked ? 'desc' : 'asc';
      saveSettings('direction');
      renderList();
    };
    if (projectsControl instanceof HTMLInputElement) projectsControl.onchange = () => {
      const wasEnabled = Boolean(state.settings.includeProjects);
      state.settings.includeProjects = projectsControl.checked;
      if (!wasEnabled && projectsControl.checked) {
        // Re-enabling after a period of exclusion must not use a newer global delta
        // cursor, otherwise changes made while Projects were excluded can be missed.
        saveJson(BASELINE_RESET_PREFIX + 'project', crypto.randomUUID());
      }
      saveSettings('includeProjects');
      rebuildRowsFromIndex();
      if (projectsControl.checked) {
          scheduleStartupFullTextBootstrap(1200);
      }
      setStatus(projectsControl.checked
        ? 'Projectsを含めます。次回同期ではProject索引を安全のため再確認します。'
        : 'Projectsを表示・CSV・次回同期の対象から外しました。');
    };
    if (archivedControl instanceof HTMLInputElement) archivedControl.onchange = () => {
      const wasEnabled = Boolean(state.settings.includeArchived);
      state.settings.includeArchived = archivedControl.checked;
      if (!wasEnabled && archivedControl.checked) {
        saveJson(BASELINE_RESET_PREFIX + 'archived', crypto.randomUUID());
      }
      saveSettings('includeArchived');
      rebuildRowsFromIndex();
      if (archivedControl.checked) {
          scheduleStartupFullTextBootstrap(1200);
      }
      setStatus(archivedControl.checked
        ? 'アーカイブを含めます。次回同期では索引を安全のため再確認します。'
        : 'アーカイブを表示・CSV・次回同期の対象から外しました。');
    };
    if (autoSyncControl instanceof HTMLButtonElement) autoSyncControl.onclick = () => {
      const enabled = !isAutoSyncEnabled();
      if (!saveJson(AUTO_SYNC_KEY, enabled)) {
        syncAutoControl();
        toast('自動バックアップ設定を保存できませんでした。', 'warn');
        return;
      }
      cancelScheduledAutoWork();
      syncAutoControl();
      if (enabled) {
        if (!state.running) setStatus('自動バックアップON：差分同期を開始します。');
        scheduleAutoSync(0, true);
      } else {
        cancelAutomaticWorkIfDisabled();
        if (!state.running) setStatus('自動バックアップOFF：手動取得は引き続き利用できます。');
      }
    };
    const onlyScannedControl = document.getElementById(`${APP_ID}-onlyscanned`);
    if (onlyScannedControl instanceof HTMLInputElement) onlyScannedControl.onchange = () => {
      state.onlyScanned = onlyScannedControl.checked;
      renderList();
    };
    const sourceControl = document.getElementById(`${APP_ID}-source`);
    if (sourceControl instanceof HTMLSelectElement) sourceControl.onchange = () => {
      state.sourceFilter = sourceControl.value;
      renderList();
    };

    for (const key of ['x', 'y', 'width', 'height', 'fontSize']) {
      const el = document.getElementById(`${APP_ID}-fab-${key}`);
      if (el instanceof HTMLInputElement) el.oninput = () => setFabDraft({ [key]: Number(el.value) });
    }
    const fabLabelInput = document.getElementById(`${APP_ID}-fab-label`);
    if (fabLabelInput instanceof HTMLInputElement) fabLabelInput.oninput = () => setFabDraft({ label: fabLabelInput.value });
    editor.querySelectorAll('[data-fab-preset]').forEach(btn => {
      if (btn instanceof HTMLButtonElement) btn.onclick = () => presetFab(btn.dataset.fabPreset);
    });
    document.getElementById(`${APP_ID}-fab-reset`).onclick = () => {
      const d = { ...DEFAULT_SETTINGS.fab };
      const r = resolvedFabSettings(d);
      setFabDraft(r);
    };
    document.getElementById(`${APP_ID}-fab-cancel`).onclick = () => closeFabEditor(false);
    document.getElementById(`${APP_ID}-fab-save`).onclick = () => closeFabEditor(true);
    editor.addEventListener('click', e => { if (e.target === editor) closeFabEditor(false); });
    let fabViewportRaf = 0;
    const handleFabViewportChange = () => {
      if (fabViewportRaf) cancelAnimationFrame(fabViewportRaf);
      fabViewportRaf = requestAnimationFrame(() => {
        fabViewportRaf = 0;
        if (state.fabDraft) setFabDraft({});
        else applyFabSettings();
      });
    };
    window.addEventListener('resize', handleFabViewportChange);
    // Pinch zoom / mobile visual viewport changes do not always emit the same
    // resize sequence as desktop browser zoom, so listen here as well.
    if (window.visualViewport) {
      window.visualViewport.addEventListener('resize', handleFabViewportChange);
      window.visualViewport.addEventListener('scroll', handleFabViewportChange);
    }

    // Immediately show cache entries even before a fresh metadata pass.
    const hasSavedIndex = Object.keys(state.index || {}).length > 0;
    const indexedMeta = enabledIndexedMetadata();
    if (hasSavedIndex) {
      state.metadata = indexedMeta;
      state.rows = indexedMeta.map(metaToPendingRow);
      setStatus(`保存済み索引 ${indexedMeta.length}件を表示中。${state.settings.autoSync ? 'まもなく差分同期します。' : ''}`);
      renderList();
    } else {
      const cachedRows = Object.values(state.cache || {}).filter(x => x?.id && isSourceEnabled(x));
      if (cachedRows.length) {
        state.rows = cachedRows;
        setStatus(`旧版キャッシュ ${cachedRows.length}件を引き継ぎました。索引だけ初回作成します。本文は再取得しません。`);
        renderList();
      }
    }

    if (isAutoSyncEnabled() && stateStorageReady) scheduleAutoSync(1200);
  }

  // Web Locks releases automatically when the document is destroyed. Do not
  // unlock on beforeunload: a cancelled navigation would leave the writer alive.
  window.addEventListener('pagehide', () => {
    cancelScheduledAutoWork();
    if (state.running) state.cancelled = true;
  });
  window.addEventListener('storage', event => {
    if (event.key === AUTO_SYNC_KEY || event.key === null) {
      if (event.key === AUTO_SYNC_KEY && event.newValue === 'false' && state.running && state.autoWork) stopScan();
      cancelAutomaticWorkIfDisabled();
    }
    if (event.key === DIAGNOSTIC_KEY) {
      if (!diagnosticPersistenceFailed) diagnosticEntries = loadJson(DIAGNOSTIC_KEY, []);
      refreshDiagnosticPreview();
    }
    if (state.running || state.fullTextTransferRunning || scanLockRelease || scanLockRequestPending) return;
    if (event.key === UNAVAILABLE_KEY) {
      reloadUnavailableEntries();
      refreshDiagnosticPreview();
    } else if (event.key === SYNC_KEY) {
      // Legacy small mirror; authoritative sync cursor is in IndexedDB.
    } else if (event.key === SETTINGS_KEY) {
      const fresh = loadJson(SETTINGS_KEY, {});
      state.settings.includeProjects = fresh.includeProjects ?? DEFAULT_SETTINGS.includeProjects;
      state.settings.includeArchived = fresh.includeArchived ?? DEFAULT_SETTINGS.includeArchived;
      for (const [suffix, value] of [['projects', state.settings.includeProjects], ['archived', state.settings.includeArchived]]) {
        const control = document.getElementById(`${APP_ID}-${suffix}`);
        if (control instanceof HTMLInputElement) control.checked = Boolean(value);
      }
      syncAutoControl();
      rebuildRowsFromIndex();
    } else if (event.key === STATE_SIGNAL_KEY) {
      // Other tabs share the committed IndexedDB snapshot, not outdated
      // localStorage mirrors. The writer lock will re-read again before writes.
      void hydrateStatisticsState().then(() => {
        if (!state.running && !scanLockRelease) {
          rebuildRowsFromIndex();
          if (document.getElementById(`${APP_ID}-fulltext`)?.classList.contains('open')) refreshFullTextDbStatus();
        }
      }).catch(err => diagnosticLog('warn', 'statistics_state_refresh', { err }));
    } else if (event.key === FAB_LAYOUT_KEY) {
      const incoming = sanitizeStoredFab(loadJson(FAB_LAYOUT_KEY, null));
      if (incoming) {
        state.settings.fab = { ...DEFAULT_SETTINGS.fab, ...incoming };
        applyFabSettings(state.settings.fab);
      }
    }
  });

  async function boot() {
    if (!document.body) return setTimeout(boot, 200);
    try {
      await hydrateStatisticsState({ migrateLegacy: true });
    } catch (err) {
      console.error('[Chat Mass Sorter] Statistics storage initialization failed:', err);
      diagnosticLog('error', 'statistics_state_init', { err });
    }
    buildUI();
    // Independent of the full-text scan and auto-sync switch: no conversation API recrawl.
    startAutoAnalysisArchive();
    document.addEventListener('scroll', () => scheduleAutoAnalysisScan(80), { capture: true, passive: true });
    document.addEventListener('click', () => scheduleAutoAnalysisScan(80), true);
    window.addEventListener('popstate', () => scheduleAutoAnalysisScan(130));
    document.addEventListener('visibilitychange', () => {
      if (document.visibilityState === 'hidden' && autoAnalysisObserver) {
        scanAndQueueAutoAnalysis();
        void flushAutoAnalysisQueue();
      }
    });
    window.addEventListener('pagehide', () => {
      if (autoAnalysisObserver) {
        scanAndQueueAutoAnalysis();
        void flushAutoAnalysisQueue(); // Best effort only: the browser may cancel writes on page destruction.
      }
    });
    if (!stateStorageReady) {
      cancelScheduledAutoWork();
      setStatus('統計保存領域を初期化できませんでした。自動同期は停止しています。診断ログを確認してください。');
      toast(`統計DBの初期化に失敗しました：${stateStorageError?.message || '不明なエラー'}`, 'error');
    }
  }

  boot();
})();
