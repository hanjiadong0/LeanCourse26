const fs = require("node:fs");
const path = require("node:path");

const root = fs.realpathSync(process.argv[2] || process.cwd());
const script = path.join(root, ".course-policy", "warn.cjs");
const files = [
  [path.join(root, ".claude", "settings.local.json"), false],
  [path.join(root, ".codex", "hooks.json"), true]
];
for (const file of [script, ...files.map(([file]) => file)]) {
  if (fs.existsSync(file)) throw new Error("Preserve or merge the existing file before installation: " + file);
}
const encoded = Buffer.from(script).toString("base64");
const command = 'node -e "require(Buffer.from(\'' + encoded + '\',\'base64\').toString(\'utf8\')).runCli()"';
const handler = { type: "command", command, timeout: 5 };
const hooks = {
  UserPromptSubmit: [{ hooks: [handler] }],
  PreToolUse: [{ matcher: "^(Write|Edit|apply_patch)$", hooks: [handler] }],
  Stop: [{ hooks: [handler] }]
};
fs.mkdirSync(path.dirname(script), { recursive: true });
fs.copyFileSync(path.join(__dirname, "warn.cjs"), script);
for (const [file, codex] of files) {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  const config = codex ? { description: "Warning-only LeanCourse26 tutoring reminders", hooks } : { hooks };
  fs.writeFileSync(file, JSON.stringify(config, null, 2) + "\n");
}
console.log("Installed warning-only hooks. Review native hook trust in a new session; no trust settings were changed.");
