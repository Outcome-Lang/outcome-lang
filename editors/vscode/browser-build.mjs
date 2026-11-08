// Browser clients reuse the actual language-server analysis and feature code.
import {build} from 'esbuild';
import {fileURLToPath} from 'node:url';
const platform = fileURLToPath(new URL('./src/browser/platform.ts', import.meta.url));
const result = await build({
  absWorkingDir: fileURLToPath(new URL('.', import.meta.url)),
  entryPoints: ['src/browser/index.ts'],
  outfile: process.argv[2] || 'dist/browser.js',
  bundle: true, platform: 'browser', format: 'iife', globalName: 'OLLanguage',
  target: 'es2022', minify: true,
  alias: {'vscode-languageserver/node': 'vscode-languageserver-types', fs: platform, path: platform, url: platform},
  define: {'process.env.OL_STD': 'undefined', __dirname: '"/"'},
  logLevel: 'info',
});
