const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const source = fs.readFileSync(path.join(__dirname, '../web/ol-dom.js'), 'utf8');

test('native renderer initializes at an opaque about:blank URL', () => {
  let ticks = 0;
  const host = {inputs: () => [], tick: () => ticks++};
  const context = {
    window: {olhost: host, addEventListener() {}},
    document: {getElementById: () => ({addEventListener() {}}), querySelector: () => null, addEventListener() {}},
    location: {href: 'about:blank'},
    URL, URLSearchParams, TextEncoder, console,
    setTimeout, clearTimeout, setInterval() {},
  };
  vm.runInNewContext(source, context);
  assert.equal(typeof host.handle, 'function');
  assert.equal(typeof host.act, 'function');
  assert.equal(ticks, 1);
});
