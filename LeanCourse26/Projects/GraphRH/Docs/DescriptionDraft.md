# Draft for `Projects/Description.md` (fill in before 18 January 2027)

> Prepared by Claude Code on 30 November 2026 as a skeleton. Han writes the first three sections in his own words at the end of the project, then copies this file into `Projects/Description.md`. The AI section below records the AI use so far; extend it as the project goes on.

## Main results

_(Han: list the main definitions and theorems with their Lean names, for example `IsRamanujan`, `SatisfiesRiemannHypothesis`, and the main theorem, and say in one sentence what each one means.)_

## Unfinished parts

_(Han: list every remaining `sorry`, or write "none".)_

## References

- A. Terras, *Zeta Functions of Graphs: A Stroll through the Garden*, Cambridge Studies in Advanced Mathematics 128, Cambridge University Press, 2011 (Theorem 3 and Proposition 3).
- The human-written TauCeti roadmap `IharaZetaFunction`, section 5.3 (TauCetiProject/TauCetiRoadmap), for the precise statements and the three edge cases.
- TauCeti (TauCetiProject/TauCeti, commit 77a90af): the Hashimoto matrix, the Ihara zeta function, Bass's formula and the factorisation for regular graphs (`TauCeti/Combinatorics/SimpleGraph/Ihara/`), used as a library with the tutor's permission.
- Mathlib (commit 31ce06ea, through TauCeti).

## AI use

| Tool | Use |
|---|---|
| Claude Code (Anthropic) | Topic review of TauCeti roadmaps; the project plan `GraphRH/Docs/Plan.md`; the study guide `GraphRH/Guides/Guide01GraphRH.lean` (worked examples on similar facts, drills and their solutions); the blueprint page `GraphRH/Docs/blueprint.html`; explanations of Lean error messages and hints during the work. It wrote no definition, statement or proof of the project. |
| Claude Code, private checks | Before the plan was given to Han, Claude Code checked in a separate, private file that the planned route compiles for several nodes. That code was not shared and is not part of this project. |
| TauCeti | An AI-maintained library, used as a dependency (allowed by the tutor). Its code is imported, not copied. |

_(Han: add any further AI use, for example other tools.)_
