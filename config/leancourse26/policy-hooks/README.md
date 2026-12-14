# LeanCourse26 warning hooks

These local hooks warn about possible course-policy conflicts. They do not decide whether misconduct occurred.
They use no model, network call, transcript parsing, chat logging, or automatic proof edits.

## What is checked

- UserPromptSubmit: common English and Chinese requests for a complete proof or filling sorry placeholders.
- PreToolUse: Write, Edit and apply_patch targeting LeanCourse26/Assignments or LeanCourse26/Projects Lean files.
- Stop: completed-looking example, lemma or theorem proofs in Lean code fences, when last_assistant_message is supplied.

The result is a systemMessage warning. Prompt warnings also remind the model of the tutor policy.
Every hook exits zero; no decision:block or continue:false is returned.
Warnings do not cancel a request, reject a tool call, undo an edit, or restart a completed answer.

This is a lexical warning system. It can miss indirect requests, inline or unfenced proofs, shell writes,
and events that do not expose the latest assistant message. Professor-completed examples can trigger it.
An absent warning is not evidence that a response follows the syllabus.

## Install and review

Node.js must be available on PATH. From this directory:

```powershell
node test.cjs
node install.cjs "<path-to-LeanCourse26>"
```

The installer creates only .course-policy/warn.cjs, .claude/settings.local.json and .codex/hooks.json.
It refuses to replace any existing target file. Merge an existing configuration manually after reviewing it.
Generated commands encode only the absolute script path to avoid Windows shell quoting problems.
Moving the checkout requires reviewing and updating the generated hook commands.

Start a fresh Claude or Codex conversation in the course root so the new hooks are discovered.
Review Claude's /hooks menu and any native trust prompt.
Codex requires review and trust of the exact hook definition through /hooks; until trusted, it skips new hooks.
If the IDE does not expose that review, use the corresponding Codex CLI in the same project.
Do not bypass hook trust or change project permissions to activate these reminders.

The tests cover synthetic event JSON, benign and negated requests, proof-like output, file paths,
malformed input, Windows native shell execution, subdirectory paths with spaces, and preservation of existing config.
They do not prove that either IDE has trusted or invoked the hooks in a live model conversation.
No assessed proof was generated to run the tests.

## Undo

Disable these hooks through the client's native hook controls, or remove just the two generated config files
and .course-policy/warn.cjs after verifying they contain no later additions.
If you merged them into existing settings, remove only the added warning handlers.
Restart the affected conversation. Leave unrelated hooks, settings and learner proofs intact.
Reverting the publication commit alone does not remove installed local configuration.

## Sources

- [Claude hook events and outputs](https://code.claude.com/docs/en/hooks)
- [Codex hooks and native trust review](https://learn.chatgpt.com/docs/hooks)
