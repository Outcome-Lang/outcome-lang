import { test, expect } from '@playwright/test';
test('desktop overview runs the actual compiler; editing breaks and restores a proof', async ({ page }) => {
  const errors = []; page.on('pageerror', e => errors.push(e.message));
  await page.goto('/');
  await expect(page.getByRole('heading', { level: 1 })).toContainText('language reference');
  await expect(page.locator('.run-status')).toHaveText('Compiler accepted', { timeout: 60000 });
  await expect(page.locator('.engine-label')).toContainText(/WebAssembly|JavaScript/);
  const editor = page.getByRole('textbox', { name: 'orders: OL program', exact: true });
  expect(await editor.evaluate(e => parseFloat(getComputedStyle(e).fontSize))).toBeGreaterThanOrEqual(16);
  const inputBox = await page.locator('.demo-inputs').boundingBox(), outputBox = await page.locator('.demo-output').boundingBox();
  expect(outputBox.y).toBeGreaterThanOrEqual(inputBox.y + inputBox.height - 1);
  expect(inputBox.width).toBeGreaterThan(700);
  expect(await editor.evaluate(e => e.scrollHeight <= e.clientHeight && e.scrollWidth <= e.clientWidth)).toBe(true);
  await page.evaluate(() => scrollTo(0, 0));
  await page.screenshot({ path: '.artifacts/desktop.png', fullPage: true });
  await page.locator('.brand').screenshot({ path: '.artifacts/logo-header.png' });
  await editor.fill((await editor.inputValue()).replace('qty >= 1, qty <= 10', 'qty <= 10'));
  await editor.press('Control+Enter');
  await expect(page.locator('.run-status')).toHaveText('Program rejected');
  await expect(page.locator('.diagnostic')).toContainText('cannot prove');
  await page.getByRole('button', { name: 'Reset', exact: true }).click();
  await page.getByRole('button', { name: 'Run program', exact: true }).click();
  await expect(page.locator('.run-status')).toHaveText('Compiler accepted');
  expect(errors).toEqual([]);
});
test('search finds library declarations and navigation preserves deep links', async ({ page }) => {
  await page.goto('/#/syntax');
  await page.getByRole('button', { name: /Search the documentation/ }).click();
  await page.getByRole('searchbox', { name: 'Search documentation', exact: true }).fill('std/money.percent');
  await page.locator('.search-result').first().click();
  await expect(page).toHaveURL(/std-money\/fn-percent/);
  await expect(page.locator('#fn-percent')).toBeVisible();
  await page.reload();
  await expect(page.locator('#fn-percent')).toBeVisible();
  await expect(page.locator('#sidebar a[aria-current=page]')).toHaveText('std/money');
});

test('server code uses the available desktop width without wrapping its source lines', async ({ page }) => {
  await page.goto('/#/ref-server');
  await expect(page.getByRole('heading', { level: 1 })).toHaveText('Writing a server');
  for (const width of [1366, 1440, 1920]) {
    await page.setViewportSize({ width, height: 1000 });
    const measurement = await page.locator('.prose pre').first().evaluate(pre => {
      const canvas = document.createElement('canvas'), ctx = canvas.getContext('2d'), code = pre.querySelector('code'), style = getComputedStyle(code), blockStyle = getComputedStyle(pre);
      ctx.font = `${style.fontWeight} ${style.fontSize} ${style.fontFamily}`;
      return { available: pre.clientWidth - parseFloat(blockStyle.paddingLeft) - parseFloat(blockStyle.paddingRight), required: Math.max(...code.textContent.split('\n').map(line => ctx.measureText(line).width)) };
    });
    expect(measurement.available).toBeGreaterThanOrEqual(measurement.required);
    const wrapped = await page.locator('.source-line').evaluateAll(lines => lines.filter(line => line.getBoundingClientRect().height > parseFloat(getComputedStyle(line).lineHeight) + 1).map(line => line.textContent));
    expect(wrapped).toEqual([]);
    expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
  }
  await page.setViewportSize({ width: 1440, height: 1000 });
  await page.locator('.prose pre').first().scrollIntoViewIfNeeded();
  await page.screenshot({ path: '.artifacts/server-wide.png' });
});
test('catalogue filtering, runtime rollback and shareable edits', async ({ page, context }) => {
  await context.grantPermissions(['clipboard-read', 'clipboard-write']);
  await page.goto('/#/demos');
  await page.getByRole('searchbox', { name: 'Find an example' }).fill('atomic rejection');
  await expect(page.locator('.demo-card')).toHaveCount(1);
  await page.locator('.demo-card').click();
  await expect(page.locator('.run-status')).toHaveText('Compiled · 1 tick refused', { timeout: 60000 });
  await expect(page.locator('.final-state')).toContainText('accepted');
  const ticks = page.getByRole('textbox', { name: /input ticks/ }); await ticks.fill('num(7)');
  await page.getByRole('button', { name: 'Share', exact: true }).click();
  const url = await page.evaluate(() => navigator.clipboard.readText()); expect(url).toContain('ticks=num%287%29');
  await page.goto(url); await expect(page.getByRole('textbox', { name: /input ticks/ })).toHaveValue('num(7)');
  await page.getByRole('button', { name: 'Run program', exact: true }).click();
  await expect(page.locator('.run-status')).toHaveText('Compiler accepted');
  await expect(page.locator('.final-state')).toContainText('7');
});
test('live page events change state and reusable parts render', async ({ page }) => {
  await page.goto('/#/playground?demo=tour-a-counter-page');
  await expect(page.locator('.run-status')).toHaveText('Compiler accepted', { timeout: 60000 });
  const frame = page.frameLocator('.live-preview');
  await expect(frame.locator('#app')).not.toBeEmpty();
  const buttons = frame.getByRole('button'); const before = await frame.locator('#app').innerText();
  await buttons.first().click();
  await expect(frame.locator('#app')).not.toHaveText(before);
  await page.goto('/#/playground?demo=parts');
  await expect(page.frameLocator('.live-preview').locator('#app')).toContainText('Hello, Ada.', { timeout: 60000 });
  await expect(page.frameLocator('.live-preview').locator('#app')).toContainText('Hello, Grace.');
});
test('mobile navigation, keyboard search, themes and width', async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 }); await page.goto('/');
  await expect(page.locator('.run-status')).toHaveText('Compiler accepted', { timeout: 60000 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
  await page.getByRole('button', { name: 'Open navigation' }).click();
  await expect(page.locator('.sidebar')).toHaveClass(/mobile-open/);
  await page.locator('#sidebar').getByRole('link', { name: 'Syntax handbook', exact: true }).click();
  await expect(page.getByRole('heading', { level: 1 })).toHaveText('Syntax handbook');
  expect(await page.locator('.prose code').first().evaluate(e => parseFloat(getComputedStyle(e).fontSize))).toBeGreaterThanOrEqual(15);
  await expect(page.locator('.sidebar')).not.toHaveClass(/mobile-open/);
  await page.keyboard.press('Control+k'); await expect(page.getByRole('dialog')).toBeVisible(); await page.keyboard.press('Escape'); await expect(page.getByRole('dialog')).not.toBeVisible();
  await page.getByRole('button', { name: 'Switch to dark theme' }).click(); await expect(page.locator('html')).toHaveAttribute('data-theme', 'dark');
  await page.reload(); await expect(page.locator('html')).toHaveAttribute('data-theme', 'dark');
  await page.screenshot({ path: '.artifacts/mobile-dark.png' });
  await page.goto('/#/playground?demo=length');
  await expect(page.locator('.run-status')).toHaveText('Compiler accepted', { timeout: 60000 });
  expect(await page.locator('.source-input').evaluate(e => parseFloat(getComputedStyle(e).fontSize))).toBeGreaterThanOrEqual(15);
  expect(await page.locator('.source-input').evaluate(e => e.scrollHeight <= e.clientHeight && e.scrollWidth <= e.clientWidth)).toBe(true);
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
  await page.locator('.demo').scrollIntoViewIfNeeded();
  await page.screenshot({ path: '.artifacts/mobile-editor.png' });
});
test('JavaScript fallback and missing-compiler recovery', async ({ page }) => {
  await page.route('**/olplay.bc.wasm.js', route => route.abort());
  await page.goto('/#/playground?demo=length');
  await expect(page.locator('.run-status')).toHaveText('Compiler accepted', { timeout: 60000 });
  await expect(page.locator('.engine-label')).toContainText('JavaScript');
  await page.route('**/olplay.bc.js', route => route.abort()); await page.reload();
  await expect(page.locator('.run-status')).toContainText(/unavailable|rejected/i, { timeout: 60000 });
  await page.unroute('**/olplay.bc.js');
  await page.getByRole('button', { name: 'Run program', exact: true }).click();
  await expect(page.locator('.run-status')).toHaveText('Compiler accepted', { timeout: 60000 });
});

test('every page renders the disclosure, including missing pages and load failures', async ({ page }) => {
  await page.goto('/#/coverage');
  const ids = await page.evaluate(async () => (await (await fetch('generated/reference.json')).json()).pages.map(p => p.id));
  for (const id of ['overview', 'demos', 'playground', 'stdlib', 'coverage', ...ids, 'missing-page']) {
    await page.goto('/#/' + id);
    await expect(page.locator('#main > .ai-notice')).toHaveText('AI generated. Human copy coming soon');
    await expect(page.locator('#main h1')).toHaveCount(1);
    await expect.poll(() => page.locator('#main pre, #main textarea').evaluateAll(elements => elements.filter(e => e.getClientRects().length && (e.scrollHeight > e.clientHeight + 1 || e.scrollWidth > e.clientWidth + 1)).map(e => e.className))).toEqual([]);
  }
  await page.route('**/generated/reference.json', route => route.abort());
  await page.reload();
  await expect(page.getByRole('heading', { name: 'The reference could not load' })).toBeVisible();
  await expect(page.locator('.ai-notice')).toHaveText('AI generated. Human copy coming soon');
});

test('long programs and input ticks remain fully visible while editing and resizing', async ({ page }) => {
  await page.goto('/#/playground?demo=length');
  await expect(page.locator('.run-status')).toHaveText('Compiler accepted', { timeout: 60000 });
  const source = page.locator('.source-input'), ticks = page.locator('.tick-input');
  const program = '// ' + 'A'.repeat(400) + '\n\n' + Array.from({ length: 85 }, (_, i) => `// line ${i}: ${'wrapped content '.repeat(10)}`).join('\n') + '\n';
  await source.fill(program);
  await ticks.fill(Array.from({ length: 20 }, () => 'tick(); ' + 'x'.repeat(200)).join('\n'));
  for (const width of [1440, 768, 390, 320, 1440]) {
    await page.setViewportSize({ width, height: 900 });
    await expect.poll(() => source.evaluate(e => e.scrollHeight <= e.clientHeight && e.scrollWidth <= e.clientWidth)).toBe(true);
    await expect.poll(() => ticks.evaluate(e => e.scrollHeight <= e.clientHeight && e.scrollWidth <= e.clientWidth)).toBe(true);
    const offsets = await page.locator('.source-editor').evaluate(e => [...e.querySelectorAll('.source-line')].map((line, i) => Math.abs(line.getBoundingClientRect().y - e.querySelector('.line-numbers').children[i].getBoundingClientRect().y)));
    expect(Math.max(...offsets)).toBeLessThan(1);
    expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
  }
  await source.press('Control+End');
  await source.press('Enter');
  await source.press('x');
  expect(await source.evaluate(e => e.scrollTop === 0 && e.scrollHeight <= e.clientHeight)).toBe(true);
  await page.getByRole('button', { name: 'Reset', exact: true }).click();
  await expect(source).not.toHaveValue(program);
  expect((await source.boundingBox()).height).toBeLessThan(300);
  await page.goto('/#/ref-server');
  await page.setViewportSize({ width: 320, height: 900 });
  await expect.poll(() => page.locator('.prose pre').evaluateAll(elements => elements.every(e => e.scrollWidth <= e.clientWidth + 1 && e.scrollHeight <= e.clientHeight + 1))).toBe(true);
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
  await page.route('https://fonts.googleapis.com/**', route => route.abort());
  await page.goto('/tour.html');
  await expect(page.locator('.code textarea').first()).toBeVisible();
  await expect.poll(() => page.locator('.code textarea, textarea.ticks').evaluateAll(elements => elements.every(e => e.scrollWidth <= e.clientWidth + 1 && e.scrollHeight <= e.clientHeight + 1))).toBe(true);
});
