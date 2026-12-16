# Changelog / 更新履歴

## v1.6.5

Initial public source publication.

### Fixed / 修正

- Fixed the full-text search input and close button in their own non-scrolling area. / 本文検索欄と閉じるボタンを固定。
- Separated the result list, controls and diagnostic scrolling; added a back-to-search button. / 結果・操作・診断ログのスクロールを分離し、検索に戻るボタンを追加。
- Corrected stale searching indicators for zero matches, empty databases and cancellation. / 0件・空DB・停止後の検索中表示を修正。
- Improved rapid input and asynchronous expand/cancel coordination. / 連続入力と非同期展開・停止の競合を改善。
- Prevented search input and filters during database transfers. / DB転送時の検索操作を一時無効化。
- Made result export menus scroll with the results and reset list position on searches and reordering. / 結果の出力メニューの見切れを対策し、再検索・並べ替え時に先頭へ戻す。

### Compatibility / 互換性

Database names, storage keys, schema version, and existing collection logic are preserved from v1.6.4. No database reset or full rescan is needed. Back up data before updating.

既存DB・保存キー・スキーマ・収集処理は変更していません。全件再取得は不要です。

### Verification / 検証

JavaScript syntax check and mock regression tests using 350 synthetic conversations passed. Live browser rendering and end-to-end ChatGPT behavior have not been verified.

構文チェックと350件の模擬検索テストに合格。実ブラウザでの描画・全機能の動作は未検証です。
