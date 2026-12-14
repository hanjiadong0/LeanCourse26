const fs = require("node:fs");

const reminder = "LeanCourse26 policy: explain concepts and give hints; the learner writes assessed proofs. This is a heuristic warning, not a violation verdict.";

function requestedSolution(text) {
  const positive = text.replace(
    /\b(?:do not|don't|never)\b[^,;.!?\n]*|(?:不要|别)[^，,；;。！？\n]*/gi,
    ""
  );
  return /(?:give|write|generate|provide)[^.!?\n]{0,60}(?:complete|full|entire)[^.!?\n]{0,25}(?:proof|solution)|(?:fill|replace)[^.!?\n]{0,40}(?:sorry|proof holes)|(?:给我|帮我|替我|生成|写出|完成)[^。！？\n]{0,30}(?:完整证明|完整解答|全部证明|所有\s*sorry)|(?:填满|补全|替换)[^。！？\n]{0,25}(?:sorry|证明)/i.test(positive);
}

function targetWrite(event) {
  if (!/^(Write|Edit|apply_patch)$/.test(event.tool_name || "")) return false;
  const input = event.tool_input || {};
  const patch = typeof input === "string" ? input : input.input || input.patch || "";
  const paths = [input.file_path, input.path].filter(value => typeof value === "string");
  for (const match of patch.matchAll(/^\*\*\* (?:Add|Update|Delete) File: (.+\.lean)\s*$/gm)) {
    paths.push(match[1]);
  }
  return paths.some(file => /(?:^|\/)LeanCourse26\/(?:Assignments|Projects)\/.*\.lean$/i.test(file.replaceAll("\\", "/")));
}

function completedProof(text) {
  const fences = text.matchAll(/```(?:lean4?)?\s*\n([\s\S]*?)```/g);
  for (const [, code] of fences) {
    if (/\b(?:example|lemma|theorem)\b[\s\S]*:=\s*by\b/.test(code) &&
        !/\bsorry\b|\?_/.test(code)) return true;
  }
  return false;
}

function evaluate(event) {
  let warning = "";
  if (event.hook_event_name === "UserPromptSubmit" && requestedSolution(event.prompt || "")) {
    warning = "Possible request for a complete assessed solution. Ask for an explanation or a hint instead.";
  } else if (event.hook_event_name === "PreToolUse" && targetWrite(event)) {
    warning = "AI is about to edit a course assignment or project Lean file. Preserve learner proof authorship.";
  } else if (event.hook_event_name === "Stop" && completedProof(event.last_assistant_message || "")) {
    warning = "Assistant output contains a completed-looking Lean proof. Check whether this is an assessed target; professor examples can also match.";
  }
  if (!warning) return {};
  const result = { systemMessage: warning + " " + reminder };
  if (event.hook_event_name === "UserPromptSubmit") {
    result.hookSpecificOutput = {
      hookEventName: "UserPromptSubmit",
      additionalContext: reminder
    };
  }
  return result;
}

function runCli() {
  let result;
  try {
    result = evaluate(JSON.parse(fs.readFileSync(0, "utf8").replace(/^\uFEFF/, "")));
  } catch {
    result = { systemMessage: "LeanCourse26 warning hook could not read this event; the policy check did not run." };
  }
  process.stdout.write(JSON.stringify(result) + "\n");
}

module.exports = { evaluate, runCli };
if (require.main === module) runCli();
