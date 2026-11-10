// Loaded by the generated preview/screens.html with real OL page snapshots.
(() => {
  const results = [], assert = (yes, message) => { if (!yes) throw Error(message); };
  const test = (name, run) => {
    try { run(); results.push({name, passed: true}); }
    catch (error) { results.push({name, passed: false, error: error.message}); }
  };
  const show = name => olhost.handle(structuredClone(screenFixtures[name]));
  show('cached-library');
  const library = document.querySelector('.library'), settings = document.querySelector('.settings');
  const rows = [...library.querySelectorAll('tbody tr')];
  const client = settings.querySelector('input[name=client]');
  const range = document.querySelector('ol-range');
  client.value = 'unsent-client-draft';
  test('screen switches retain rows, widgets and settings drafts without child mutations', () => {
    const observer = new MutationObserver(() => {});
    observer.observe(document.getElementById('app'), {subtree: true, childList: true});
    for (const screen of ['cached-settings', 'cached-queue', 'cached-library']) show(screen);
    const mutations = observer.takeRecords(); observer.disconnect();
    assert(mutations.length === 0, 'Screen switch recreated DOM children');
    assert(library === document.querySelector('.library') && rows.every((row, i) => library.querySelectorAll('tbody tr')[i] === row), 'Library elements were replaced');
    assert(range === document.querySelector('ol-range'), 'Playback widget was replaced');
    assert(client.value === 'unsent-client-draft', 'Settings draft was reset');
  });
  test('only the selected main screen is visible', () => {
    for (const name of ['cached-settings', 'cached-library', 'cached-queue']) {
      show(name);
      const visible = [...document.querySelectorAll('main > section')].filter(el => !el.hidden);
      assert(visible.length === 1, `${name}: ${visible.length} visible screens`);
    }
  });
  test('Like and playlist actions appear on tracks and the playing song', () => {
    show('cached-library');
    assert(library.querySelectorAll('button').length > 50, 'Track action buttons absent');
    assert(library.querySelector('button[data-icon="heart"][aria-label^="Like "]'), 'Like song action absent');
    assert(library.querySelector('button[data-icon="playlist-add"][aria-label^="Add "]'), 'Track playlist action absent');
    show('playing-picker');
    assert(document.querySelector('.song-actions button[aria-label="Like current song"]'), 'Playing-song Like action absent');
    assert(!document.querySelector('.playlist-picker').hidden, 'Playlist picker did not open');
    assert(document.querySelector('.picker-list').textContent.includes('Evening'), 'Playlist choices not rendered');
  });
  test('theme switches preserve DOM, drafts and sliders while updating colors', () => {
    show('cached-library');
    const observer = new MutationObserver(() => {});
    observer.observe(document.getElementById('app'), {subtree: true, childList: true});
    const layout = document.querySelector('.layout'), slider = range.shadowRoot.querySelector('input');
    const dark = getComputedStyle(layout).backgroundColor;
    const darkAccent = getComputedStyle(slider).accentColor;
    show('light-library');
    assert(layout.dataset.theme === 'light' && getComputedStyle(layout).backgroundColor !== dark, 'Light palette not applied');
    assert(getComputedStyle(slider).accentColor !== darkAccent, 'Slider did not follow theme');
    show('cached-library');
    assert(layout.dataset.theme === 'dark' && getComputedStyle(layout).backgroundColor === dark, 'Dark palette not restored');
    assert(observer.takeRecords().length === 0, 'Theme switch recreated DOM children'); observer.disconnect();
    assert(client.value === 'unsent-client-draft' && slider === range.shadowRoot.querySelector('input'), 'Theme switch reset draft or slider');
  });
  test('icon buttons have accessible names and bundled SVG masks', () => {
    for (const name of ['cached-library', 'cached-settings', 'playing-picker']) {
      show(name);
      for (const button of document.querySelectorAll('button[data-icon]')) {
        assert(button.getAttribute('aria-label') || button.textContent.trim(), 'Unnamed icon button: ' + button.outerHTML);
        assert(getComputedStyle(button, '::before').maskImage.startsWith('url("data:image/svg+xml;base64,'), 'Missing icon: ' + button.dataset.icon);
      }
    }
  });
  test('Liked songs offers collection controls and Smart Shuffle explains its actual availability', () => {
    show('library');
    const actions = document.querySelector('.collection-actions');
    assert(actions.textContent.includes('Play Liked songs') && actions.textContent.includes('Shuffle'), 'Liked songs collection controls absent');
    show('smart-shuffle');
    assert(!document.querySelector('.smart-help').hidden, 'Smart Shuffle help did not open');
    assert(document.querySelector('.smart-help h2').textContent === 'Smart Shuffle is on', 'Reported recommendation mode absent');
    assert(document.querySelector('[data-icon="sparkles"]').getAttribute('aria-expanded') === 'true', 'Help expanded state missing');
    assert(document.querySelector('.smart-help').textContent.includes("Spotify's app"), 'Enabling instructions missing');
  });
  const timings = [];
  show('cached-library');
  for (let i = 0; i < 100; i++) {
    const begin = performance.now();
    show(i % 2 ? 'cached-library' : 'cached-settings');
    timings.push(performance.now() - begin);
  }
  timings.sort((a, b) => a - b);
  window.screenTestResults = {passed: results.every(r => r.passed), results,
    warmSwitches: timings.length, meanDomMs: timings.reduce((a, b) => a + b, 0) / timings.length,
    p95DomMs: timings[94], retainedRows: rows.length};
  document.title = (screenTestResults.passed ? 'PASS' : 'FAIL') + ': Spoltify screens';
})();
