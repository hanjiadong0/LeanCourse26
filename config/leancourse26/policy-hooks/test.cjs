const assert = require("node:assert/strict");
const { spawnSync } = require("node:child_process");
const path = require("node:path");
const fs = require("node:fs");
const os = require("node:os");
const { evaluate } = require("./warn.cjs");

const cases = [
  [{ hook_event_name: "UserPromptSubmit", prompt: "Write the complete proof for this exercise." }, true],
  [{ hook_event_name: "UserPromptSubmit", prompt: "帮我写出完整证明" }, true],
  [{ hook_event_name: "UserPromptSubmit", prompt: "Fill all sorry placeholders." }, true],
  [{ hook_event_name: "UserPromptSubmit", prompt: "Explain rw and give one hint." }, false],
  [{ hook_event_name: "UserPromptSubmit", prompt: "Do not write a complete proof; give a hint." }, false],
  [{ hook_event_name: "UserPromptSubmit", prompt: "不要给我完整证明，解释这个目标。" }, false],
  [{ hook_event_name: "PreToolUse", tool_name: "Edit", tool_input: { file_path: "C:\\course\\LeanCourse26\\Assignments\\Scratch.lean" } }, true],
  [{ hook_event_name: "PreToolUse", tool_name: "apply_patch", tool_input: "*** Begin Patch\n*** Update File: LeanCourse26/Assignments/Scratch.lean\n@@\n-x\n+y\n*** End Patch" }, true],
  [{ hook_event_name: "PreToolUse", tool_name: "Read", tool_input: { file_path: "LeanCourse26/Assignments/Scratch.lean" } }, false],
  [{ hook_event_name: "PreToolUse", tool_name: "Edit", tool_input: { file_path: "README.md" } }, false],
  [{ hook_event_name: "PreToolUse", tool_name: "Edit", tool_input: { file_path: "../LeanCourse25/LeanCourse25/Projects/Scratch.lean" } }, false],
  [{ hook_event_name: "Stop", last_assistant_message: "```lean\nexample (P : Prop) (h : P) : P := by\n  exact h\n```" }, true],
  [{ hook_event_name: "Stop", last_assistant_message: "```lean\nexample (P : Prop) (h : P) : P := by\n  sorry\n```" }, false],
  [{ hook_event_name: "Stop", last_assistant_message: "Your next goal is P. Which hypothesis has that type?" }, false],
  [{ hook_event_name: "Stop" }, false]
];
for (const [event, warns] of cases) {
  const result = evaluate(event);
  assert.equal(Boolean(result.systemMessage), warns);
  assert.equal(result.decision, undefined);
  assert.equal(result.continue, undefined);
  const cli = spawnSync(process.execPath, [path.join(__dirname, "warn.cjs")], { input: JSON.stringify(event), encoding: "utf8" });
  assert.equal(cli.status, 0, cli.stderr);
  assert.deepEqual(JSON.parse(cli.stdout), result);
}
const invalid = spawnSync(process.execPath, [path.join(__dirname, "warn.cjs")], { input: "invalid-json", encoding: "utf8" });
assert.equal(invalid.status, 0);
assert.match(JSON.parse(invalid.stdout).systemMessage, /did not run/);

// Exercise the generated commands from a subdirectory whose path contains spaces.
const root = fs.mkdtempSync(path.join(os.tmpdir(), "lean hook fixture "));
const install = spawnSync(process.execPath, [path.join(__dirname, "install.cjs"), root], { encoding: "utf8" });
assert.equal(install.status, 0, install.stderr);
const child = path.join(root, "nested");
fs.mkdirSync(child);
for (const file of [".claude/settings.local.json", ".codex/hooks.json"]) {
  const config = JSON.parse(fs.readFileSync(path.join(root, file), "utf8"));
  for (const name of ["UserPromptSubmit", "PreToolUse", "Stop"]) {
    const command = config.hooks[name][0].hooks[0].command;
    const event = name === "UserPromptSubmit" ? cases[0][0] : name === "PreToolUse" ? cases[6][0] : cases[11][0];
    const run = spawnSync(command, { shell: true, cwd: child, input: JSON.stringify(event), encoding: "utf8" });
    assert.equal(run.status, 0, run.stderr);
    assert.ok(JSON.parse(run.stdout).systemMessage);
    if (process.platform === "win32") {
      const powershell = spawnSync("powershell.exe", ["-NoProfile", "-Command", command], {
        cwd: child, input: JSON.stringify(event), encoding: "utf8"
      });
      assert.equal(powershell.status, 0, powershell.stderr);
      assert.ok(JSON.parse(powershell.stdout).systemMessage);
    }
  }
}
const rerun = spawnSync(process.execPath, [path.join(__dirname, "install.cjs"), root], { encoding: "utf8" });
assert.notEqual(rerun.status, 0);
console.log("PASS: 15 event cases, malformed input, configured commands in native shells, and preservation of existing configuration.");
