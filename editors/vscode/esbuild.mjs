// Bundles the extension client, the language server and the tests.
import * as esbuild from "esbuild";
import { cpSync, mkdirSync, rmSync } from "fs";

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
  {
    entryPoints: ["src/server.ts"],
    outfile: "dist/server.js",
    banner: { js: "#!/usr/bin/env node" },
  },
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

// The standard modules the extension was built with (std/*.ol), for a program
// with no outcome-lang checkout above it: [use "std/..."] then still resolves.
rmSync("dist/std", { recursive: true, force: true });
mkdirSync("dist/std", { recursive: true });
cpSync("../../std", "dist/std", {
  recursive: true,
  filter: (f) => !f.includes("node_modules") && !f.includes(".ol-cache"),
});
