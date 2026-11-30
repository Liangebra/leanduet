import test from 'node:test';
import assert from 'node:assert/strict';
import { readdirSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const webDirectory = resolve(root, 'web');

test('all browser JavaScript modules parse before page interaction', () => {
  const modules = readdirSync(webDirectory)
    .filter((name) => name.endsWith('.mjs'))
    .sort();

  assert.ok(modules.includes('app.mjs'), 'the browser entry point must be checked');
  for (const module of modules) {
    const path = resolve(webDirectory, module);
    const result = spawnSync(process.execPath, ['--check', path], { encoding: 'utf8' });
    assert.equal(result.status, 0, `${module} failed syntax checking:\n${result.stderr}`);
  }
});
