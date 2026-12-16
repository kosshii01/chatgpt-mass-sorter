# ChatGPT Chat Mass Sorter

ChatGPTの会話を「物量」で整理し、全文検索・ローカル保存・バックアップできるユーザースクリプトです。

A browser userscript for organizing ChatGPT conversations by size, searching saved conversation text, and creating local backups.

**Version: 1.6.5** · [更新履歴 / Changelog](CHANGELOG.md)

## インストール / Installation

1. FirefoxまたはChromium系ブラウザにTampermonkey等のユーザースクリプトマネージャーをインストールします。
2. [ユーザースクリプトを開く / Install userscript](https://raw.githubusercontent.com/kosshii01/chatgpt-mass-sorter/main/chatgpt-mass-sorter.user.js)。インストール画面が表示されない場合はコードをコピーして新規スクリプトとして保存します。
3. ChatGPTのWeb版を開き直し、画面の「📚 物量順」を押します。
4. 初回は「今すぐ差分同期」で索引を構築し、「本文検索」から本文DBを構築・更新します。多数の会話がある場合は時間がかかります。

Install a userscript manager (e.g. Tampermonkey), open the userscript link above, install it, then reload ChatGPT. Use the floating **📚 物量順** button to open the panel. The UI is primarily Japanese.

## 主な機能 / Features

| 日本語 | English |
|---|---|
| 会話の総合物量・文字数・メッセージ数・往復・添付・成果物・作成日・更新日で並べ替え | Sort by size, characters, message count, turns, attachments, artifacts, creation/update date |
| タイトル・プロジェクト名による絞り込み、Projects・アーカイブの選択 | Title/project filters, optional Projects and archived chats |
| 本文のリアルタイム部分一致・あいまい検索、かな・大小文字の区別、AND/OR | Live literal/fuzzy full-text search, kana/case options, AND/OR |
| 類義語・略称のカスタム辞書、結果の並べ替え、全文展開 | Custom synonyms/abbreviations, result sorting, expanded matching messages |
| 差分同期・完全照合・自動バックアップ、取得停止・再開 | Incremental sync, reconciliation, automatic local backups and stoppable retrieval |
| 全文・検索結果・統計CSV、全文JSONL、個別MD/TXT/JSON/CSV | CSV statistics and search results, JSONL corpus and individual MD/TXT/JSON/CSV exports |
| ローカルDBのバックアップ・マージ復元、既存本文の履歴保持 | Local database backup/merge restore and historical body snapshots |
| モデル名など入手可能な追加メタデータ、表示済みのツール活動・分析表示の保存 | Available model metadata and user-visible tool activity / expanded analysis display |
| 診断ログ、フローティングボタンの配置調整 | Diagnostics and movable floating button |

## データとプライバシー / Data and privacy

- 会話本文はブラウザのIndexedDBに保存します。設定等にはローカルストレージも使用します。外部サーバーへの会話データ送信機能はありません。
- ChatGPTへのログイン状態を利用し、ChatGPT側のWebインターフェースが提供する情報から取得します。認証情報を公開・共有しないでください。
- モデル名などは取得可能な情報に限られます。分析表示はユーザーの画面に実際に表示された情報に限られ、非公開の内部推論を取得するものではありません。未表示の要素や取得できない履歴があるため、完全な保存は保証されません。
- ローカルストレージやIndexedDBを削除すると保存データを失う可能性があります。定期的にDBバックアップを別の安全な場所へ保存してください。エクスポートには個人情報が含まれる可能性があります。
- ChatGPTの非公式ユーザースクリプトです。ChatGPT側のUIや内部APIの変更、アクセス制限によって機能が変わる可能性があります。大規模な初回取得には時間がかかります。

Conversation data is stored locally in the browser using IndexedDB, with local storage for settings. The script has no feature that uploads conversation data to third-party servers. It uses the signed-in ChatGPT web interface; changes to the site or rate limits can affect functionality. It does not retrieve undisclosed internal reasoning. Availability of model metadata and visible activity varies; completeness is not guaranteed. Backups may contain personal data and should be protected.

## 更新 / Updating

既存ユーザーは同じスクリプトを上書き更新してください。旧版を別スクリプトとして併用しないでください。v1.6.5ではDB名・キー・バージョンを変更していないため、既存データの削除や全件再取得は不要です。念のため更新前にバックアップしてください。

Update the existing script rather than installing duplicate copies. v1.6.5 preserves the existing database schema and keys. Back up before upgrading.

## 検証 / Testing

Node.jsで依存パッケージなしに、構文と模擬検索処理を確認できます。

```sh
node --check chatgpt-mass-sorter.user.js
node test_v165_search.cjs chatgpt-mass-sorter.user.js
```

350件の合成データで大量検索、0件、絞り込み、並べ替え、個別・一括展開、連続入力・停止・閉じる操作、DB転送時の操作制限等を検証しています。実際のChatGPT上の描画、実際のFirefox/Chromium環境での全機能テストではありません。

The included test uses mocked DOM and database reads with 350 synthetic chats. It is not a live ChatGPT or cross-browser end-to-end test.

## 不具合報告 / Issues

[Issues](https://github.com/kosshii01/chatgpt-mass-sorter/issues)にバージョン、ブラウザ、再現手順を記載してください。診断ログを添付する場合は、会話内容やID、アカウント情報等の個人データを削除してください。

Report reproducible issues with version, browser and steps. Redact personal data from diagnostics and screenshots.

## License

ライセンスは現時点では未指定です。No license has been specified yet.
