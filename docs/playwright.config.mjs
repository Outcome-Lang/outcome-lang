import { defineConfig } from '@playwright/test';
export default defineConfig({
  testDir: './browser-tests', timeout: 90000, workers: 1, fullyParallel: false,
  reporter: 'list', outputDir: './.artifacts/test-results',
  use: { baseURL: 'http://127.0.0.1:8000', channel: process.env.OL_BROWSER || 'chrome', headless: true, viewport: { width: 1440, height: 1000 }, colorScheme: 'light', screenshot: 'only-on-failure' },
  webServer: { command: 'node serve.mjs', url: 'http://127.0.0.1:8000', reuseExistingServer: !process.env.CI, timeout: 15000 },
});
