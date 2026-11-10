// Open desktop_dom.browser.html in Chromium. Actual DOM/MutationObserver and
// custom-element lifecycle checks; no simulated DOM or Spotify credentials.
(async () => {
  const results = [];
  const assert = (yes, message) => { if (!yes) throw Error(message); };
  const clone = x => structuredClone(x);
  const root = document.getElementById('app');
  let connects = 0, disconnects = 0;
  customElements.define('ol-cache-probe', class extends HTMLElement {
    connectedCallback() { connects++; }
    disconnectedCallback() { disconnects++; }
  });
  const base = {
    node: [['content', 0, 'root', 0, 0, 'div'], ['editor', 0, 'content', 0, 0, 'input'],
      ['check', 0, 'content', 0, 1, 'input'], ['progress', 0, 'content', 0, 2, 'span'],
      ['widget', 0, 'content', 0, 3, 'ol-cache-probe'], ['nested', 0, 'content', 0, 4, 'div']],
    text: [['progress', 0, '0:00']],
    attr: [['content', 0, 'id', 'content'], ['editor', 0, 'id', 'editor'],
      ['editor', 0, 'value', 'initial'], ['editor', 0, 'type', 'text'],
      ['check', 0, 'id', 'check'], ['check', 0, 'type', 'checkbox'], ['check', 0, 'checked', 'false'],
      ['progress', 0, 'id', 'progress'], ['widget', 0, 'id', 'widget'], ['nested', 0, 'id', 'nested']]
  };
  const show = out => olhost.handle({ out });
  const mutations = action => {
    const observer = new MutationObserver(() => {});
    observer.observe(root, { subtree: true, childList: true, attributes: true, characterData: true });
    action();
    const records = observer.takeRecords(); observer.disconnect(); return records;
  };
  const test = (name, fn) => {
    try { fn(); results.push({ name, passed: true }); }
    catch (e) { results.push({ name, passed: false, error: e.message }); }
  };
  show(clone(base));
  const editor = document.getElementById('editor'), widget = document.getElementById('widget');
  const check = document.getElementById('check');
  const checked = Object.getOwnPropertyDescriptor(HTMLInputElement.prototype, 'checked');
  let checkedWrites = 0;
  Object.defineProperty(check, 'checked', {
    get() { return checked.get.call(this); },
    set(v) { checkedWrites++; checked.set.call(this, v); }
  });
  test('100 identical pages: no DOM mutations, property writes or render hooks', () => {
    const hooks = cacheHooks, writes = checkedWrites;
    const records = mutations(() => { for (let i = 0; i < 100; i++) show(clone(base)); });
    assert(records.length === 0, `${records.length} DOM mutations`);
    assert(checkedWrites === writes, 'unchanged checkbox property was assigned');
    assert(cacheHooks === hooks, 'unchanged page ran post-render hooks');
  });
  test('fact ordering does not invalidate the page', () => {
    const shuffled = clone(base); for (const rows of Object.values(shuffled)) rows.reverse();
    const hooks = cacheHooks;
    assert(mutations(() => show(shuffled)).length === 0, 'reordered facts mutated the DOM');
    assert(cacheHooks === hooks, 'reordered facts missed the cache');
  });
  test('progress-only update preserves widgets, focus, selection, scroll and drafts', () => {
    editor.focus(); editor.value = 'unsent draft'; editor.setSelectionRange(2, 6); root.scrollTop = 80;
    const scroll = root.scrollTop, writes = checkedWrites, c = connects, d = disconnects;
    const progress = clone(base); progress.text[0][2] = '0:01';
    const records = mutations(() => show(progress));
    assert(records.length === 1 && records[0].type === 'characterData' && records[0].target.parentNode.id === 'progress', 'updated more than progress text');
    assert(document.activeElement === editor && editor.value === 'unsent draft', 'focus/draft changed');
    assert(editor.selectionStart === 2 && editor.selectionEnd === 6 && root.scrollTop === scroll, 'selection/scroll changed');
    assert(checkedWrites === writes, 'untouched input property was assigned');
    assert(document.getElementById('widget') === widget && connects === c && disconnects === d, 'widget restarted');
  });
  test('caller mutation cannot alter the retained page snapshot', () => {
    const page = clone(base); show(page); page.text[0][2] = 'mutated in place'; show(page);
    assert(document.getElementById('progress').textContent === 'mutated in place', 'mutable input alias hid a change');
    page.text[0][2] = '0:00'; show(page);
    assert(document.getElementById('progress').textContent === '0:00', 'returning to old content was skipped');
  });
  test('explicit set_text still executes on identical cached pages, including repeats', () => {
    show(clone(base));
    const hooks = cacheHooks;
    const command = { ...clone(base), set_text: [['editor', 0, 'replacement', 3, 5]] };
    show(command);
    assert(editor.value === 'replacement' && editor.selectionStart === 3 && editor.selectionEnd === 5, 'first command lost');
    editor.value = 'edited again'; show(command);
    assert(editor.value === 'replacement', 'repeated command incorrectly cached');
    assert(cacheHooks === hooks, 'text command invalidated the page cache');
  });
  test('nested pages cache independently and survive parent updates', () => {
    const el = document.getElementById('nested');
    const sub = { node: [['line', 0, 'root', 0, 0, 'span']], text: [['line', 0, 'terminal']], attr: [] };
    olhost.renderInto(el, sub); const child = el.firstChild;
    assert(mutations(() => olhost.renderInto(el, clone(sub))).length === 0, 'duplicate nested page mutated DOM');
    const parent = clone(base); parent.text[0][2] = '0:02'; show(parent);
    assert(el.firstChild === child && child.textContent === 'terminal', 'parent destroyed nested renderer contents');
    olhost.renderInto(el, {});
    assert(el.childNodes.length === 0, 'empty nested page failed to clear');
  });
  test('removed and retagged nodes invalidate their cached entries', () => {
    const removed = clone(base); removed.node = removed.node.filter(r => r[0] !== 'widget'); show(removed);
    assert(!document.getElementById('widget'), 'removed widget remained');
    show(clone(base)); assert(document.getElementById('widget') !== widget, 'removed widget was incorrectly reused');
    const retag = clone(base); retag.node.find(r => r[0] === 'progress')[5] = 'strong'; show(retag);
    assert(document.getElementById('progress').tagName === 'STRONG', 'tag change was skipped');
  });
  test('orphan/cycle facts and blocked content cannot escape the cache boundary', () => {
    show(clone(base)); const extra = clone(base);
    extra.node.push(['orphan', 0, 'absent', 0, 0, 'p'], ['cycle', 0, 'cycle', 0, 0, 'p'], ['script', 0, 'root', 0, 1, 'script']);
    extra.attr.push(['progress', 0, 'onclick', 'throw Error("unsafe")']);
    const hooks = cacheHooks;
    assert(mutations(() => show(extra)).length === 0, 'ineffective or blocked facts mutated the page');
    assert(cacheHooks === hooks, 'ineffective facts invalidated the page');
    assert(!document.getElementById('progress').hasAttribute('onclick'), 'unsafe attribute appeared');
  });
  test('empty page clears once and is cached afterwards', () => {
    show({}); assert(root.childNodes.length === 0, 'page did not clear');
    const hooks = cacheHooks;
    assert(mutations(() => show({})).length === 0 && cacheHooks === hooks, 'empty page did not cache');
  });
  window.cacheCheckResults = { passed: results.every(r => r.passed), tests: results };
  document.getElementById('results').textContent = JSON.stringify(window.cacheCheckResults, null, 2);
  document.title = window.cacheCheckResults.passed ? 'PASS: OL page-cache invariants' : 'FAIL: OL page-cache invariants';
})();
