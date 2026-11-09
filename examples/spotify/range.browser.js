// Actual custom elements plus the production renderer; no network or account.
(() => {
  const results = [];
  const assert = (yes, message) => { if (!yes) throw Error(message); };
  const test = (name, run) => {
    try { run(); results.push({name, passed: true}); }
    catch (error) { results.push({name, passed: false, error: error.message}); }
  };
  const page = {
    node: [['volume', 0, 'root', 0, 0, 'ol-range'], ['seek', 0, 'root', 0, 1, 'ol-range'], ['progress', 0, 'root', 0, 2, 'span']],
    text: [['progress', 0, '0:01']],
    attr: [['volume', 0, 'id', 'volume'], ['volume', 0, 'value', '40'], ['volume', 0, 'max', '100'],
      ['volume', 0, 'label', 'Volume'], ['volume', 0, 'unit', 'volume'],
      ['seek', 0, 'id', 'seek'], ['seek', 0, 'value', '1000'], ['seek', 0, 'max', '180000'],
      ['seek', 0, 'label', 'Playback position'], ['seek', 0, 'unit', 'time']]
  };
  const show = facts => olhost.handle({out: facts});
  const input = id => document.getElementById(id).shadowRoot.querySelector('input');
  const events = () => sliderInputs.flatMap(e => e.widget || []);
  const change = (el, value) => { el.value = value; el.dispatchEvent(new Event('input', {bubbles: true})); };
  const commit = el => el.dispatchEvent(new Event('change', {bubbles: true}));
  show(structuredClone(page));

  test('volume commit reaches the OL widget input exactly once', () => {
    sliderInputs.length = 0;
    change(input('volume'), '23'); commit(input('volume'));
    assert(JSON.stringify(events()) === JSON.stringify([['volume', 0, 'change', '23']]),
      'Volume change did not reach the renderer widget bridge');
  });
  test('seek commit reaches the OL widget input in milliseconds', () => {
    sliderInputs.length = 0;
    change(input('seek'), '45000'); commit(input('seek'));
    assert(JSON.stringify(events()) === JSON.stringify([['seek', 0, 'change', '45000']]),
      'Seek change did not reach the renderer widget bridge');
  });
  test('cached pages and progress updates preserve a drag and its final commit', () => {
    sliderInputs.length = 0;
    const el = input('volume');
    change(el, '37');
    for (let i = 0; i < 100; i++) show(structuredClone(page));
    const update = structuredClone(page); update.text[0][2] = '0:02'; show(update);
    assert(input('volume') === el && el.value === '37', 'Page update reset or recreated the slider');
    assert(events().length === 0, 'Dragging sent a premature commit');
    commit(el);
    assert(JSON.stringify(events()) === JSON.stringify([['volume', 0, 'change', '37']]), 'Final drag value was lost');
    update.attr.find(a => a[0] === 'volume' && a[2] === 'value')[3] = '37'; show(update);
    assert(el.value === '37' && document.getElementById('volume').shadowRoot.textContent.includes('37%'), 'Player confirmation was not reflected');
  });
  test('keyboard-style commits and mute are forwarded', () => {
    sliderInputs.length = 0;
    const el = input('volume');
    el.value = '0'; commit(el);
    el.value = '1'; commit(el);
    assert(JSON.stringify(events()) === JSON.stringify([['volume', 0, 'change', '0'], ['volume', 0, 'change', '1']]),
      'Keyboard or mute commit was lost');
  });
  window.rangeTestResults = {passed: results.every(r => r.passed), results};
  document.getElementById('results').textContent = JSON.stringify(window.rangeTestResults, null, 2);
  document.title = (rangeTestResults.passed ? 'PASS' : 'FAIL') + ': Spoltify slider integration';
})();
