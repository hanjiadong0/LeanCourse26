# LeanCourse26

Personal learning repository for Bonn Lean Course WiSe 2026/27.
The default branch, `master`, contains the current **LeanCourse26** project.

## Current Course

- [Lectures](LeanCourse26/Lectures)
- [Assignments](LeanCourse26/Assignments)
- [Syllabus and AI policy](syllabus.pdf)
- [Official course repository](https://github.com/fpvandoorn/LeanCourse26)

Course sources, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` come from
official history through `7d376c8` (lecture 5 before class).
This includes lectures 1-4 after class, lecture 5 before class, and assignments 1-3.
Lean and Mathlib use `v4.35.0-rc3`.

## Unified History

The 30 October 2026 merge joins the personal repository history and the official
LeanCourse26-based learning history. Both histories remain reachable; no commits
were squashed or force-pushed. The 2025 archive stays separate from the current tree.

Before-merge recovery tags are `archive/history-20261030/master-before-reconcile`
and `archive/history-20261030/learning-before-reconcile`.
The committed Iwasawa blueprint and study guides are preserved under
`LeanCourse26/Projects/Iwasawa`. They are AI-written study drafts, not evidence of
learner authorship, theorem completion, or course-policy compliance for submission.
Uncommitted learner changes were not included in this merge.

For the personal checkout, track `origin/master`; use `upstream/master` only for
professor updates. Do not pull or switch branches across unfinished proof work.
To reverse this history merge on a clean branch, use `git revert -m 1 <merge-commit>`.

## Local Setup

Clone this private repository outside OneDrive, then run:

```powershell
lake exe cache get
lake build
lake env lean LeanCourse26/Test.lean
```

Open `LeanCourse.code-workspace` in VS Code.
Import either profile from [config/vscode](config/vscode):
`Lean Manual Practice` or `Lean Policy Tutor`.
The tutor profile enables Claude and Codex, but keeps inline AI completion off.
Both profiles include PDF preview.

## Tutoring And Warnings

[AGENTS.md](AGENTS.md) contains the shared course-policy instructions.
AI may explain concepts and give hints. The learner writes assessed proofs.

Install the optional warning-only hooks from the repository root:

```powershell
node config/leancourse26/policy-hooks/test.cjs
node config/leancourse26/policy-hooks/install.cjs .
```

The installer preserves existing configuration by refusing to overwrite it.
Start a new assistant session and review the native `/hooks` trust prompts.
Synthetic tests passed; live triggering and native trust require separate checks.
Warnings are heuristic reminders, not enforcement or violation verdicts.
See the [hook documentation](config/leancourse26/policy-hooks/README.md).

## LeanCourse25 And Iwasawa Archive

The previous complete tracked tree remains on
[`codex/archive-leancourse25-20261019`](https://github.com/hanjiadong0/LeanCourse/tree/codex/archive-leancourse25-20261019),
at `bafb207fd0b8b29cb17e8552ec4c55729271d060`.
It includes the 2025 preparation material, Iwasawa project, and earlier setup history.
Uncommitted local learner work remains in its original checkout; it is not part of this branch backup.

Use a separate checkout for that archive. It needs Lean `v4.24.0` and its own `.lake` directory.
Do not pull this migration into a dirty LeanCourse25 checkout.

The migration preserves Git history and does not force-push.
To reverse it on a clean branch, run `git revert <migration-commit>` and push the resulting commit.
Do not reset or delete learner work.
