// Bundles the extension client, the language server and the tests.
import * as esbuild from "esbuild";

const production = process.argv.includes("--production");
const watch = process.argv.includes("--watch");

const common = {
  bundle: true,
  platform: "node",
  format: "cjs",
  target: "node18",
  sourcemap: !production,
  minify: production,
  external: ["vscode"],
  logLevel: "info",
};

const builds = [
  { entryPoints: ["src/extension.ts"], outfile: "dist/extension.js" },
  { entryPoints: ["src/server.ts"], outfile: "dist/server.js" },
];
if (!production) builds.push({ entryPoints: ["test/run.ts"], outfile: "dist/test/run.js" });

for (const b of builds) {
  const ctx = await esbuild.context({ ...common, ...b });
  if (watch) await ctx.watch();
  else {
    await ctx.rebuild();
    await ctx.dispose();
  }
}
