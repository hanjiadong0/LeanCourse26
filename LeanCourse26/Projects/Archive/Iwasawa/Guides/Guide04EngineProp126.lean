-- Guide 04: Long proofs: the engine and Proposition 1.2.6
-- AI-written study guide (Claude Code, 2026-10-21). It contains worked examples from the
-- LeanCourse lectures, drills and their solutions. It contains no Lean statement or proof
-- of a project node. Han writes all project code in the project files.
import Mathlib

-- This file needs no global `open` line. One example and one section below open a namespace.

namespace Guide04

/-!
# Guide 04: Long proofs: the engine and Proposition 1.2.6

This guide prepares the engine nodes U1, U2, F1, F2, F3 and F4, the theorem nodes U3, U4, U5
and E, and the main result THM (Goldfeld, Proposition 1.2.6).

The course AI policy (syllabus, page 2) allows questions about Lean concepts and tactics, and
it allows hints. It does not allow you to ask an AI for a complete proof. Han writes all
project code: every statement, definition and proof.

What you can do after this guide:
* Split a long proof into named lemmas. Build each proof from named steps with `have`.
* Unpack an existence fact with `obtain`.
* Prove an existence statement with `use` or with `refine ⟨_, ?_⟩`.
* Give a proof as an input to a lemma, as in
  `Continuous.borel_measurable (ContDiff.continuous hf)`.
* Write `calc` chains. Move scalars with `•` lemmas.
* Read the arrow `↑` from `GL (Fin n) ℝ` to matrices.
* State uniqueness as "two solutions are equal" and as `∃!`. Prove both forms on small examples.

## How to use this file

1. Read the file from top to bottom.
2. Put the cursor on a line. Read the Infoview on the right. It shows the goal at the cursor.
3. In Part A, read the remark above a tactic line. Then put the cursor at the end of that line.
   Compare the Infoview with the remark.
4. In Part B, replace each placeholder proof with your own proof.
   The start of Part B explains the placeholder.
5. Compare your proof with Part E only after you tried.
6. Before you work on a project node, read its block in Part C. Part C has no Lean statement
   and no Lean proof. Its hints name some Mathlib lemmas and tactics.
7. Write all project code yourself in your project file.
   Do not copy code from this file into a project file.

Marks in this file:
* A comment that starts with `-- >` is a remark of this guide.
* All other comments inside a lecture example come from the lecture.
* A comment that starts with `-- (adapted:` marks a change from the lecture text.
* Line numbers refer to the official course files. Where your copy of a file has other line
  numbers, Part A gives both numbers.
-/

/-! ## Words and symbols

Some words appear in every part of this file.
* The goal is the statement that you must prove now.
* The Infoview is the panel on the right. It shows the goal after the sign `⊢`.
* The context is the list above `⊢`. It holds the objects and the hypotheses.
  A hypothesis is a fact that you may use.
* A tactic is a command that changes the goal or the context.
* A type is the kind of an object. `x : ℝ` says that x is a real number.

Lean                 | Meaning                                         | How to type it in VS Code
---------------------+-------------------------------------------------+---------------------------
⊢                    | The Infoview shows the current goal after this  | You do not type it.
                     | sign.                                           |
have h : P := by ... | Prove a new fact P and give it the name h.      | Type the letters.
exact e              | Close the goal with the proof e.                | Type the letters.
rw [h]               | Replace the left side of the equation h by its  | Type the letters.
                     | right side in the goal. Then try to close the   |
                     | goal with rfl.                                  |
#check e             | Show the type of e in the Infoview. For a       | Type the letters. # is a
                     | lemma, this is its statement with all its       | normal key.
                     | inputs.                                         |
obtain ⟨x, hx⟩ := h  | Split the fact h into its parts and name the    | \< gives ⟨, and \> gives
                     | parts.                                          | ⟩.
use a                | Give a as the witness of an ∃ goal. A witness   | Type the letters.
                     | is the object that you give for ∃.              |
refine ... ?_        | Give a proof with holes. Each hole ?_ becomes a | ? and _ are normal keys.
                     | new goal.                                       |
·                    | The focus dot. The lines after it work on the   | \.
                     | first open goal only.                           |
let x := e           | Give the name x to the expression e.            | Type the letters.
set x := e with hx   | Like let. It also replaces e by x everywhere    | Type the letters.
                     | and adds hx : x = e.                            |
calc                 | Start a chain of steps. Example: first a = b,   | Type the letters.
                     | then b ≤ c.                                     |
intro h              | Assume the left side of an → goal, or take the  | Type the letters.
                     | object of a ∀ goal. Call it h.                  |
apply h              | Use h backwards. If h ends with the goal, the   | Type the letters.
                     | inputs of h become the new goals.               |
assumption           | Close the goal with a hypothesis whose          | Type the letters.
                     | statement is the goal.                          |
specialize h a       | Replace the hypothesis h by its result for the  | Type the letters.
                     | input a.                                        |
constructor          | Split an ∧ goal (or an ↔ goal) into two goals.  | Type the letters.
left, right          | Choose the left part or the right part of an ∨  | Type the letters.
                     | goal.                                           |
unfold f             | Replace the name f by its definition in the     | Type the letters.
                     | goal.                                           |
done                 | Check that no goal remains.                     | Type the letters.
norm_cast            | Move coercions out of an expression.            | Type the letters.
push_cast            | Move coercions into an expression.              | Type the letters.
infer_instance       | Ask Lean to find an instance. An instance is a  | Type the letters.
                     | structure or a fact that Lean finds by itself.  |
∃                    | "There exists".                                 | \ex
∃!                   | "There exists exactly one".                     | \ex, then !, with no space
                     |                                                 | between.
∧                    | "And".                                          | \and
∨                    | "Or".                                           | \or
→                    | "Implies", or the arrow of a function type.     | \to or \r
↔                    | "If and only if".                               | \iff
⟹                    | "Implies". Part C uses it in statements in      | \==>
                     | words.                                          |
≤, ≠                 | "Less than or equal", "not equal".              | \le, \ne
←                    | In rw [← h]: use the equation h from right to   | \l
                     | left.                                           |
∘                    | Composition of functions: (f ∘ g) x is f (g x). | \comp or \o
•                    | Multiplication by a scalar, as in c • A. A      | \smul
                     | scalar is a number that multiplies a vector or  |
                     | a matrix.                                       |
⁻¹                   | The inverse.                                    | \inv or \-1
ᵀ                    | The transpose of a matrix.                      | \^T
ᴴ                    | Aᴴ is the conjugate transpose of the matrix A.  | \^H
                     | Over ℝ, Aᴴ = Aᵀ.                                |
ˣ                    | Rˣ is the type of units (invertible elements)   | \^x
                     | of R.                                           |
↑                    | The coercion arrow. Lean shows it in the        | \u or \coe (you seldom
                     | Infoview. A coercion is an automatic conversion | type it)
                     | from one type to another.                       |
✝                    | The Infoview mark of an older, hidden name, for | You do not type it.
                     | example hf✝.                                    |
ℝ, ℤ, ℕ, ℚ           | The real numbers, the integers, the natural     | \R, \Z, \N, \Q
                     | numbers, the rational numbers.                  |
₀, δ, ε, ′           | Subscript 0 (as in k₀), delta, epsilon, prime.  | \0, \de, \e, \prime
GL (Fin n) ℝ         | The group of invertible real n × n matrices.    | Type the letters, and \R
                     | Fin n is the type of the indices 0, …, n − 1.   | for ℝ.
linarith             | Proves linear equations and inequalities from   | Type the letters.
                     | the hypotheses. Linear means: no products of    |
                     | two unknowns.                                   |
norm_num             | Proves numeric facts, such as 2 ^ 2 = 4.        | Type the letters.
ring                 | Proves identities in a commutative ring, such   | Type the letters.
                     | as (2 * k) ^ 2 = 4 * k ^ 2. In a commutative    |
                     | ring, a * b = b * a.                            |
positivity           | Proves a goal 0 < e or 0 ≤ e from the shape of  | Type the letters.
                     | e.                                              |

The placeholder for a missing proof is explained at the start of Part B.
-/

/-! ## Part A: Learn from the lectures

Each skill names its sources: a lecture file and its lines.
* "LeanCourse25 LectureN.lean" means the file `LeanCourse25/LeanCourse25/Lectures/LectureN.lean`.
* "LeanCourse26 LectureN.lean" means the file `LeanCourse26/LeanCourse26/Lectures/LectureN.lean`.
* Both folders are in `C:\Dev\courses\LEANCOURSE`.
LeanCourse25 is the course of last year. LeanCourse26 is the current course. LeanCourse26 is at
Lecture 2, so most skills come from LeanCourse25.

Line numbers: The guide gives the line numbers of the official course files. An official file is
the file as the professor published it. Your copies of LeanCourse25 Lecture3.lean and
Lecture4.lean have private edits. For these two files, the guide also gives the line numbers in
your copy. Read only the cited lines in these two files.

The code of each example is a copy of the lecture code. The guide adds remarks `-- >`.
The guide marks every other change with `-- (adapted: ...)`.
The lecture files import only parts of Mathlib. This file imports all of Mathlib.
-/

/-! ### Skill: Split a long proof into lemmas

Source 1: LeanCourse25 Lecture21After.lean, lines 496-501. These lines give advice in a
comment. In plain words, they say:
1. Move a step into its own lemma when you can say in one sentence what the step does.
2. A long proof needs comments that mark its parts.
3. The informal Mathlib rule: a proof longer than 15 lines must have comments.
4. Experienced people write the Mathlib code. So the numbers can be different for your proofs.

Source 2 (the code below): LeanCourse25 Lecture4.lean, official lines 321-327 (lines 344-350 in
your copy). Read only the cited lines. Your copy has private edits in other places.
The code shows the pattern: first a small lemma with a name, then a proof that uses this name.
A lemma is a theorem with a name. In Mathlib, the keywords `lemma` and `theorem` do the same.
-/

-- > The curly braces make a, b and c implicit inputs.
-- > An implicit input is an input that Lean finds by itself from the other inputs.
lemma cancel_addition {a b c : ℝ} (h : a + b = a + c) : b = c := by
  -- > Goal: b = c. The context has h : a + b = a + c.
  -- > `rw [...] at h` changes the hypothesis h. It does not change the goal.
  -- > `add_left_cancel_iff` says: a + b = a + c ↔ b = c. After this line, h : b = c.
  -- > The lecture comment says that the search tactic `rw?` found the lemma.
  rw [add_left_cancel_iff] at h -- found by `rw? at h`
  -- > The statement of h is now the goal. `assumption` finds h and closes the goal.
  assumption
  -- > `done` checks that no goal remains.
  done

-- > This proof uses the lemma by its name. Lean finds a = 2 from h by itself.
example {b c : ℝ} (h : 2 + b = 2 + c) : b = c := by
  -- > `cancel_addition h` is a proof of b = c. `exact` closes the goal with it.
  exact cancel_addition h

/-! Use in the project: The blueprint already splits Proposition 1.2.6 into nodes.
Each node is one lemma with its own name. THM only combines E, U3 and U4.
When a node proof gets long, move one step into a new small lemma.
Before each part of a long proof, write a comment line that starts with `--`.
The skill "Unpack with obtain and give a witness with use" below copies a longer proof from
LeanCourse26 Lecture1.lean. Its lines 69-70 are such a comment.
-/

/-! ### Skill: Forward steps with have

`have h : P := proof` proves a new fact P. It adds the fact to the context with the name h.
A `have` does not change the goal.

Source: LeanCourse26 Lecture2.lean, lines 294-300.
p, q and r are statements. `hpq` says "p implies q". `hpqr` says "p implies (q implies r)".
`hpq hp` gives the proof hp to hpq. The result is a proof of q.
-/
example (p q r : Prop) (hpq : p → q) (hpqr : p → (q → r)) : p → r := by
  -- > Goal: p → r. `intro hp` assumes p and calls the proof hp. New goal: r.
  intro hp
  -- > `hpq hp` is a proof of q. The context gets hq : q. The goal stays r.
  have hq : q := hpq hp
  -- > `hpqr hp` is a proof of q → r. The lecture comment says that the proof does not need it.
  have hqr : q → r := hpqr hp -- (unnecessary)
  -- > `hpqr hp hq` gives two proofs to hpqr. The result hr : r is the goal.
  have hr : r := hpqr hp hq
  -- exact hr
  -- > The line above is a lecture comment. `exact hr` also closes the goal.
  -- > `assumption` closes the goal with a hypothesis whose statement is the goal, here hr.
  assumption

/-! Source: LeanCourse26 Lecture2.lean, lines 304-309. Line 303 is a lecture comment. The next
two sentences say the same thing in other words.
`specialize h a` replaces the hypothesis h by its result for the input a.
After `specialize`, the old form of h is gone.
-/
example (p q : Prop) (a b c : ℝ) (hq : p → q) (hr : p → q → a = b) :
    p → (a + c = b + c) := by
  -- > Goal: p → a + c = b + c. After `intro hp`, the goal is a + c = b + c.
  intro hp
  -- > hq : p → q becomes hq : q.
  specialize hq hp
  -- > hr : p → q → a = b becomes hr : a = b.
  specialize hr hp hq
  -- > `rw [hr]` replaces a by b. The goal b + c = b + c then closes by itself.
  rw [hr]

/-! Source: LeanCourse25 Lecture3.lean, lines 234-246.
This proof uses `have` with a tactic proof: `have hyp : ... := by linarith`.
It also splits an "or" fact. `obtain ha | hb := hyp` gives two cases.
In the first case, the context has ha. In the second case, the context has hb.
`left` says: I prove the left part of the "or" goal. `right` says: I prove the right part.
The example needs the `variable` line 234 of the lecture. Line 235 shows the lemma `mul_eq_zero`.
-/
-- (adapted: added `section` and `end`, so that the variables a and b stay inside this part)
section Lecture3Or
variable (a b : ℝ)
#check (mul_eq_zero : a * b = 0 ↔ a = 0 ∨ b = 0)

example : a = a * b → a = 0 ∨ b = 1 := by
  -- > After `intro h`: h : a = a * b. Goal: a = 0 ∨ b = 1.
  intro h
  -- > A new fact with its own proof. `linarith` gets it from h. The goal does not change.
  have hyp : a * (b - 1) = 0 := by linarith
  -- > `mul_eq_zero` changes hyp into a = 0 ∨ b - 1 = 0.
  rw [mul_eq_zero] at hyp
  -- > Two cases: ha : a = 0, or hb : b - 1 = 0. The goal is a = 0 ∨ b = 1 in both cases.
  obtain ha | hb := hyp
  -- > Case 1: `left` changes the goal into a = 0. `assumption` uses ha.
  · left
    assumption
  -- > Case 2: `right` changes the goal into b = 1. `linarith` uses hb.
  · right
    linarith
  done
end Lecture3Or

/-! Use in the project: A `have` adds one fact to the context. It does not change the goal.
Write each step of "Plan in mathematics" (Part C) as one `have` with a clear name.
You can first give every `have` the placeholder proof that Part B explains.
Lean then checks the structure of the whole proof. Then you replace one placeholder at a time.
-/

/-! ### Skill: Give a proof as an argument

Many lemmas need a proof as an input, not only an object.
`ContDiff.continuous` takes a proof that f is twice continuously differentiable.
It gives a proof that f is continuous.

Source: LeanCourse25 Lecture21After.lean, lines 412-422. The lecture shows the same proof in
three forms. f is a function ℝ → ℝ. `hf : ContDiff ℝ 2 f` says that f is twice continuously
differentiable. The goal says that f is measurable. You do not need measure theory here.
Only the pattern is important.
-/
-- This also applies if you have a `have` statement with a short proof that you only use once.
example {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Measurable f := by
  -- > Goal: Measurable f. `ContDiff.continuous hf` is a proof of Continuous f.
  -- > The new fact gets the name hf again. The Infoview then shows the old fact as hf✝.
  -- > The mark ✝ shows that the old name is hidden.
  have hf : Continuous f := by exact ContDiff.continuous hf
  -- > `Continuous.borel_measurable` takes the continuity proof and gives the goal.
  exact Continuous.borel_measurable hf

-- with have inlined
example {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Measurable f := by
  -- > The inner brackets compute the continuity proof. The outer lemma gets it at once.
  exact Continuous.borel_measurable (ContDiff.continuous hf)
-- using dot notation and omitting the `by apply`
-- > `hf.continuous` is short for `ContDiff.continuous hf`, because hf is a ContDiff fact.
-- > This proof is a term after `:=`, without `by`.
example {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Measurable f :=
  (hf.continuous).borel_measurable

/-! Source: LeanCourse26 Lecture2.lean, lines 324-330.
`hq hp hs` gives the proofs hp and hs to hq. The result is a proof of q.
`hr (hq hp hs)` gives this proof to hr. The result is a proof of r.
-/
example (p q r s : Prop) (hq : p → s → q) (hr : q → r) : s → p → r := by
  -- > Goal: s → p → r. `intro` assumes s and p. The type after each name is optional.
  -- > New goal: r.
  intro (hs : s) (hp : p)
  -- > One line closes the goal. Lean computes the inner proof first.
  exact hr (hq hp hs)
  -- > The four lecture comments below show a second proof with `apply`.
  -- > There, `apply hr` changes the goal r into q.
  -- apply hr
  -- apply hq
  -- · assumption
  -- · assumption

/-! Use in the project: Some Mathlib names need a proof as an input, not only an object.
Two examples:
* `Matrix.GeneralLinearGroup.mkOfDetNeZero` (table in the skill "Coercions from GL to matrices")
  needs a proof that the determinant of the matrix is not 0.
* Every LDL name in Mathlib, for example `LDL.lowerInv`, takes a proof hS that the matrix S is
  positive definite. It does not take the matrix S.
Before you use such a name, read its inputs. Hover over the name, or write `#check` and the name.
If an input is a proof, prove that fact first. Drill 2 trains this skill.
-/

/-! ### Skill: Unpack with obtain and give a witness with use

`obtain ⟨x, hx⟩ := h` splits a fact `h : ∃ x, P x` into an object x and a fact `hx : P x`.
`use a` gives the object a for an `∃` goal. This object is the witness.
After `use`, Lean tries to close easy goals by itself, for example with a hypothesis.

Source: LeanCourse25 Lecture3.lean, lines 169-178.
α is a type with a partial order. A partial order is an order `≤` that need not compare every
pair. `isDense` says: for all x < y, there is a z with x < z and z < y.
-/
example {α : Type*} [PartialOrder α]
    (isDense : ∀ x y : α, x < y → ∃ z : α, x < z ∧ z < y)
    (x y : α) (hxy : x < y) :
    ∃ z₁ z₂ : α, x < z₁ ∧ z₁ < z₂ ∧ z₂ < y := by
  -- > `isDense x y hxy` applies isDense to x, y and the proof hxy.
  -- > The result gets the default name `this`: this : ∃ z, x < z ∧ z < y.
  -- > The goal does not change.
  have := isDense x y hxy
  -- > The context gets z : α, hxz : x < z and hzy : z < y. The fact `this` is gone.
  obtain ⟨z, ⟨hxz, hzy⟩⟩ := this
  -- > isDense becomes its result for the pair x, z: isDense : ∃ z_1, x < z_1 ∧ z_1 < z.
  -- > Lean writes z_1 because the name z is already in use.
  specialize isDense x z hxz
  -- > A flat pattern also works. The context gets z' : α, hxz' : x < z' and hz'z : z' < z.
  obtain ⟨z', hxz', hz'z⟩ := isDense
  -- > z' is the witness for z₁, and z is the witness for z₂.
  -- > The rest x < z' ∧ z' < z ∧ z < y closes by itself: each part is a hypothesis.
  use z', z
  -- > `done` checks that no goal remains.
  done

/-! Source: LeanCourse25 Lecture3.lean, lines 195-202.
`∃ n > 42, P n` is short for `∃ n, n > 42 ∧ P n`. So the pattern ⟨n, hn, hnP⟩ has three parts.
-/
example (P : ℕ → Prop) (h : ∃ n > 42, P n) : ∃ m > 5, P m := by
  -- > The context gets n : ℕ, hn : n > 42 and hnP : P n.
  obtain ⟨n, hn, hnP⟩ := h
  -- > n is the witness. New goal: n > 5 ∧ P n. Here `use` cannot close it by itself.
  use n
  -- > `constructor` splits the "and" goal into two goals: n > 5 and P n.
  constructor
  -- > First goal n > 5: `linarith` uses hn : n > 42.
  · linarith
  · -- exact hnP
    -- > Second goal P n: `assumption` uses hnP. The lecture comment shows `exact hnP` instead.
    assumption
  done

/-! Source: LeanCourse26 Lecture1.lean, lines 51-77. This is a longer proof from the current
course. It uses `unfold`, `intro`, `obtain`, `use` and `have`.
* The example needs the two definitions of lines 51-57. The guide copies them too.
* `unfold SequenceHasLimit` replaces the name by its definition in the goal.
* |x| is the absolute value of x. Type | with the key for it on your keyboard.
* `f ∘ u` is the composition: (f ∘ u) n is f (u n).
* Lines 69-70 are a comment that marks a part of the proof. The skill
  "Split a long proof into lemmas" recommends such comments.
-/
/-- The sequence `u` of real numbers converges to `l`. -/
def SequenceHasLimit (u : ℕ → ℝ) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |u n - l| < ε

/-- The function`f : ℝ → ℝ` is continuous at `x₀`.-/
def ContinuousAtPoint (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, |x - x₀| < δ → |f x - f x₀| < ε

example (f : ℝ → ℝ) (u : ℕ → ℝ) (x₀ : ℝ)
    (hu : SequenceHasLimit u x₀) (hf : ContinuousAtPoint f x₀) :
    SequenceHasLimit (f ∘ u) (f x₀) := by
  -- > After `unfold`, the goal is ∀ ε > 0, ∃ N, ∀ n ≥ N, |(f ∘ u) n - f x₀| < ε.
  unfold SequenceHasLimit
  -- > The context gets ε : ℝ and hε : ε > 0. New goal: ∃ N, ∀ n ≥ N, |(f ∘ u) n - f x₀| < ε.
  intro (ε : ℝ) (hε : ε > 0)
  -- > `hf ε hε` is an existence fact. The context gets δ, hδ : δ > 0 and h2f.
  -- > The types in the pattern are optional. They help the reader.
  obtain ⟨δ : ℝ, hδ : δ > 0, h2f :
    ∀ x : ℝ, |x - x₀| < δ → |f x - f x₀| < ε⟩
    := hf ε hε
  -- use the fact that u has limit x₀ to
  -- obtain a natural number N such that for all n ≥ N, |u_n - x₀| < δ
  -- > `hu δ hδ` is an existence fact. The context gets N and hN.
  obtain ⟨N, hN : ∀ n ≥ N, |u n - x₀| < δ⟩ :=
    hu δ hδ
  -- > N is the witness. New goal: ∀ n ≥ N, |(f ∘ u) n - f x₀| < ε.
  use N
  -- > The context gets n : ℕ and hn : n ≥ N. New goal: |(f ∘ u) n - f x₀| < ε.
  intro (n : ℕ) (hn : n ≥ N)
  -- > A forward step. The new fact gets the default name `this`.
  have : |u n - x₀| < δ := hN n hn
  -- > This `have` uses the newest `this`. After it, the older fact shows as this✝.
  have : |f (u n) - f x₀| < ε := h2f (u n) this
  -- > (f ∘ u) n is f (u n) by definition. So `assumption` accepts the newest `this`.
  assumption

/-! Use in the project: Some project statements say "there are ... with ...".
When a lemma says "there are a and b with P a b", the line `obtain ⟨a, b, hab⟩ := ...` puts
a, b and the fact hab into your context. Here P a b is a property of a and b, and `...` stands
for a proof of the existence fact.
Look at the Infoview after `use`. `use` can close easy goals by itself, as in the first example.
-/

/-! ### Skill: Leave holes with refine

`refine e` closes the goal with an expression e that has holes `?_`.
Each hole becomes a new goal. Unlike `use`, `refine` does not try to prove the holes.
So every condition stays visible as its own goal.

Source: LeanCourse26 Lecture2.lean, lines 334-339.
`hq` says "p implies (p implies q)". `hr` says "q implies r".
-/
example (p q r : Prop) (hq : p → p → q) (hr : q → r) : p → r := by
  -- > After `intro hp`: hp : p. Goal: r.
  intro hp
  -- > hr needs a proof of q. The hole ?_ stands for it. New goal: q.
  refine hr ?_
  -- > hq needs two proofs of p. Two holes give two goals: p and p.
  refine hq ?_ ?_
  -- > The focus dot `·` selects the first goal. `exact hp` closes it.
  · exact hp
  -- > The second dot selects the second goal. `exact hp` closes it.
  · exact hp

/-! Source: LeanCourse25 Lecture4.lean, official lines 307-313 (lines 330-336 in your copy).
Read only the cited lines. Your copy has private edits in other places.
The lemma `add_lt_add_of_lt_of_le` says: from a < b and c ≤ d, get a + c < b + d.
`exp` is the real exponential function. After `open Real`, the Infoview can write `exp` as
`rexp`. `exp_le_exp` says: exp x ≤ exp y ↔ x ≤ y. `.mpr` uses an "if and only if" fact from
right to left.
-/
-- (adapted: added `open Real in`, because the lecture file opens Real on its line 5)
open Real in
example (a b x y : ℝ) (h : a < b) (h2 : x ≤ y) : a + exp x < b + exp y := by
  -- > The lemma gets h for its first input. The hole ?_ stands for the second input.
  -- > New goal: exp x ≤ exp y.
  -- > `open Real` also turns on a short name: the Infoview can show `Real.exp x` as `rexp x`.
  -- > So the Infoview can show this goal as rexp x ≤ rexp y. `rexp` and `exp` are the same
  -- function.
  refine add_lt_add_of_lt_of_le h ?_ -- found by `apply?`
  -- another option: use apply
  -- have : exp x ≤ exp y := by
  --   exact exp_le_exp.mpr h2
  -- apply?
  -- > `exp_le_exp.mpr h2` turns h2 : x ≤ y into exp x ≤ exp y. This closes the goal.
  exact exp_le_exp.mpr h2 -- found by `exact?`

/-! Use in the project: `refine ⟨a, ?_⟩` gives the witness a for an `∃` goal and leaves the
property as a goal. For more conditions, write more holes, as in `refine ⟨a, ?_, ?_⟩`.
Drill 5 trains this.
-/

/-! ### Skill: Build and-statements with angle brackets

The angle brackets ⟨ and ⟩ are the anonymous constructor.
They build `A ∧ B` from a proof of A and a proof of B.
They also build `∃ x, P x` from a witness and a proof.
Lean reads ⟨a, b, c, d⟩ as ⟨a, ⟨b, ⟨c, d⟩⟩⟩.

Source: LeanCourse25 Lecture12.lean, lines 164-168.
R and S are rings. f is a ring homomorphism from R to S, that is, a map that keeps +, ·, 0
and 1. The statement has four parts joined by ∧. The proof starts after `:=` without `by`.
So the proof is a term (an expression), not a list of tactics.
-/
/- We write ring homomorphisms with `→+*`. -/
example {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x y : R) :
    f (x + y) = f x + f y ∧ f (x * y) = f x * f y ∧
    f 1 = 1 ∧ f 0 = 0 :=
  -- > One proof for each part, in order. `f.map_add x y` proves f (x + y) = f x + f y.
  ⟨f.map_add x y, f.map_mul x y, f.map_one, f.map_zero⟩

/-! Source: LeanCourse25 Lecture3.lean, lines 148-155.
In the other direction, `obtain ⟨hp, hq⟩ := hpq` splits an "and" fact into its two parts.
`constructor` splits an "and" goal into two goals.
-/
example (p q r s : Prop) (h : p → r) (h' : q → s) : p ∧ q → r ∧ s := by
  -- > After `intro hpq`: hpq : p ∧ q. Goal: r ∧ s.
  intro hpq
  -- > hpq is gone. The context gets hp : p and hq : q.
  obtain ⟨hp, hq⟩ := hpq
  -- > Two goals: r and s.
  constructor
  -- > First goal r: `h hp` is a proof of r.
  · apply h hp
  -- > Second goal s: `apply h'` changes the goal s into q. `apply hq` closes it.
  · apply h'
    apply hq
  done

/-! Use in the project: Your definitions of Uₙ, Yₙ or hⁿ can be conjunctions, that is,
statements joined by ∧. Then a proof of membership is a bracket term with one proof for each
part. In the other direction, `obtain ⟨h1, h2⟩ := h` splits such a fact.
-/

/-! ### Skill: Name an object with let or set

`let x := e` gives the name x to the expression e. The Infoview shows x with its value.

Source: LeanCourse25 Lecture24.lean, lines 59-65. The example needs line 50 (the variables)
and line 53 (the definition `NaiveChart`) of the same file. The guide copies them too.
You do not need topology for this skill. Only the pattern "a point together with a proof" is
important.
* s and t are open sets in the spaces M and H. `Opens M` is the type of open sets of M.
* `s ≃ₜ t` is the type of homeomorphisms from s to t. A homeomorphism is a continuous
  bijection with a continuous inverse. So φ maps points of s to points of t.
* `⟨p, hp⟩` is the point p together with the proof hp : p ∈ s. It is a point of s.
* `y.val` forgets the proof part of y and gives a point of H.
-/
-- (adapted: added `section` and `end`. The lecture opens TopologicalSpace on its line 8,
-- together with other namespaces. This section opens only TopologicalSpace.)
section NaiveChartExample
open TopologicalSpace

variable {M H : Type*} [TopologicalSpace M] [TopologicalSpace H]

def NaiveChart (s : Opens M) (t : Opens H) := s ≃ₜ t

example {s : Opens M} {t : Opens H} {p : M} (hp : p ∈ s) (φ : NaiveChart s t) : H := by
  -- > Goal: H. This goal asks for a point of H, not for a proof.
  -- Cannot just apply φ to p; need to pass a proof that `p ∈ s`.
  -- let y := φ.toFun p -- errors
  -- > `let` adds y : ↥t := φ.toFun ⟨p, hp⟩ to the context. The goal stays H.
  -- > ↥t is the type of the points of t: points of H together with a proof that they lie in t.
  let y := φ.toFun ⟨p, hp⟩
  -- Cannot return `y` directly.
  -- apply y -- errors
  -- > y is a point of t, not a point of H. `y.val` is a point of H. `apply` closes the goal.
  apply y.val

end NaiveChartExample

/-! Mathlib also has the tactic `set` (file `Mathlib/Tactic/Set.lean`, lines 16-18).
* `set x := e with hx` works like `let x := e`.
* It also replaces e by x in the goal and in all hypotheses.
* It adds the equation hx : x = e. `rw [hx]` turns x back into e.
No lecture uses `set`. Drill 6 trains it.

Use in the project: An element of `GL (Fin n) ℝ` has the same pattern as ⟨p, hp⟩: a matrix
together with its inverse and two proofs. In a long node such as F1, give each object a name
first. Then the Infoview shows short names instead of long formulas.
-/

/-! ### Skill: Chains of steps with calc

`calc` starts a chain of steps, such as a = b, then b = c. Each step has its own proof after
`:=`. The sign `_` stands for the right side of the line above. Put the cursor after a `by`
to see the small goal of that step.

Source: LeanCourse26 Lecture2.lean, lines 217-221.
a, b, c, d are real numbers. `h` says c = b·a − d, and `h'` says d = a·b. The goal is c = 0.
-/
example (a b c d : ℝ) (h : c = b*a - d) (h' : d = a*b) : c = 0 := by
  calc
    -- > Step 1, goal c = b * a - d: `rw [h]` closes it.
    c = b*a - d   := by rw [h]
    -- > Step 2, goal b * a - d = b * a - a * b: `rw [h']` replaces d by a * b.
    _ = b*a - a*b := by rw [h']
    -- > Step 3, goal b * a - a * b = 0: `ring` closes it.
    _ = 0         := by ring

/-! Source: LeanCourse26 Lecture2.lean, lines 229-232. A calc proof written by hand.
Here the `_` stands further to the right than the first step. Lean accepts this.
Each later `_` line must start in the same column as the first `_` line, or further to the
right. The course advice (LeanCourse26 Assignment1.lean, line 246) is: put the `_` below the
left side of the first step.
-/
example (a b c : ℝ) (h : a = b + c) : a * a = a * b + a * c := by
  calc
    -- > `rw [h]` replaces every a by b + c. Then both sides are equal.
    a * a = a * (b + c) := by rw [h]
    -- > `ring` multiplies out a * (b + c).
        _ = a * b + a * c := by ring

/-! Source: LeanCourse26 Lecture2.lean, lines 246-250. The numbers are complex numbers ℂ.
`rw [h]; ring` runs two tactics: first `rw [h]`, then `ring`.
-/
example (x y z w : ℂ) (h : z = x * y) (h2 : y + 1 = w) :
    x * z = x ^ 2 * (w - 1) := by
  calc
    -- > `rw [h]` replaces z by x * y. Then `ring` proves x * (x * y) = x ^ 2 * ((y + 1) - 1).
    x * z = x ^ 2 * ((y + 1) - 1) := by rw [h]; ring
    -- > `rw [h2]` replaces y + 1 by w. Then both sides are equal.
    _ = x ^ 2 * (w - 1) := by rw [h2]

/-! `calc` also chains ≤ and <, and you can mix them with =. If one step is < and the others
are ≤ or =, the chain proves <. Drill 7 trains this.

A practical tip from LeanCourse26 Assignment1.lean, lines 240-247 (in the folder
`LeanCourse26/LeanCourse26/Assignments`): first write all lines of the chain, and end each line
with `:= ?_`. Then fill in the proofs, one at a time.

Use in the project: An equation between matrix products is a good `calc` chain. Let each line
change one thing: one rewrite, one regrouping or one cancellation. `ring` needs a commutative
multiplication. Matrix multiplication is not commutative, so `ring` does not prove matrix
identities. `Matrix.mul_assoc` regroups (A·B)·C as A·(B·C).
Put the cursor on the next line to read its statement in the Infoview.
-/
#check Matrix.mul_assoc

/-! ### Skill: Coercions from GL to matrices

A coercion is an automatic conversion from one type to another. The Infoview shows it as ↑.

Source: LeanCourse25 Lecture12.lean, lines 149-159.
* `IsUnit x` says that x has an inverse in the ring.
* `Rˣ` is the type of units of R, that is, the elements with an inverse.
* An instance is a structure or a fact that Lean finds by itself, for example "Rˣ is a group".
  `infer_instance` asks Lean to find it.
-/
/- We have a predicate `IsUnit` stating
whether an element of the ring is a unit. -/
-- > A term proof: the lemma `isUnit_iff_exists_inv` is the whole proof.
example {R : Type*} [CommRing R] (x : R) :
    IsUnit x ↔ ∃ y, x * y = 1 := isUnit_iff_exists_inv


/- We can write `Rˣ` for the units of a ring
(i.e. the elements with a multiplicative inverse). -/
-- > The only units of ℤ are 1 and -1. `Int.units_eq_one_or x` is the whole proof.
example (x : ℤˣ) : x = 1 ∨ x = -1 := Int.units_eq_one_or x

-- > Goal: Group Rˣ. `infer_instance` finds the group structure in Mathlib. No goals remain.
example {R : Type*} [Ring R] : Group Rˣ := by infer_instance

/-! The lines above show two forms of "invertible". `IsUnit x` is a statement about an element
x of R. `Rˣ` is a type. An element u : Rˣ is a package: an element of R, its inverse and two
proofs. Lean turns u into an element of R by itself. This is a coercion, and the Infoview
shows it as ↑u.

Source: LeanCourse25 Lecture6.lean, lines 214-221, 251 and 260-264.
* A type ascription `(e : T)` tells Lean the type that you want for e.
* For a natural number n, `(n : ℚ)` asks for n as a rational number. Lean inserts ↑.
* `norm_cast` moves coercions out of an expression. `push_cast` moves them into it.
-/
-- (adapted: added `section` and `end`, so that the variables n and x stay inside this part)
section Lecture6Casts
variable (n : ℕ) (x : ℝ)
-- > Put the cursor on each `#check` line. The Infoview shows ↑ where Lean inserts a coercion.
#check (n : ℚ)
#check (n + 1 : ℚ)
#check ((n - 3) / 2 : ℝ)

#check x + n
#check x + (n : ℝ)
#check n + x
end Lecture6Casts

-- > Goal: ↑(↑n + 1) = ↑n + 1, with coercions from ℕ to ℤ to ℚ.
-- > `norm_cast` moves all coercions out. Then both sides are equal, and the goal closes.
example (n : ℕ) : ((n + 1 : ℤ) : ℚ) = n + 1 := by norm_cast

example (n m : ℕ) (h : n = m * m + 2) : (n : ℝ) - 3 = (m + 1) * (m - 1) := by
  -- > Goal: ↑n - 3 = (↑m + 1) * (↑m - 1). `rw [h]` replaces n: ↑(m * m + 2) - 3 = ...
  rw [h]
  -- > `push_cast` moves ↑ into the sum and the product: ↑m * ↑m + 2 - 3 = ...
  push_cast
  -- > Both sides are now polynomials in ↑m. `ring` closes the goal.
  ring
  done

/-! Mathlib defines `GL n R` as `(Matrix n n R)ˣ` (file
`Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean`, lines 41-47).
So an element g of `GL (Fin n) ℝ` is a unit, and ↑g is its matrix.
`(g : Matrix (Fin n) (Fin n) ℝ)` asks Lean for the matrix of g.
Put the cursor on each `#check` line below and read the statement in the Infoview.

Mathlib name                              | What it says
------------------------------------------+--------------------------------------------------------
Matrix.GeneralLinearGroup.coe_mul         | ↑(A * B) = ↑A * ↑B for A, B in GL.
Matrix.GeneralLinearGroup.coe_one         | ↑1 = 1.
Matrix.GeneralLinearGroup.coe_inv         | ↑(A⁻¹) = (↑A)⁻¹, the matrix inverse.
Matrix.GeneralLinearGroup.ext_iff         | Two elements of GL are equal exactly when all their
                                          | matrix entries are equal.
Matrix.GeneralLinearGroup.mkOfDetNeZero   | It builds an element of GL from a matrix and a proof
                                          | that the determinant of this matrix is not 0.
Units.isUnit                              | For u : Mˣ, the element ↑u satisfies IsUnit.
-/
#check Matrix.GeneralLinearGroup.coe_mul
#check Matrix.GeneralLinearGroup.coe_one
#check Matrix.GeneralLinearGroup.coe_inv
#check Matrix.GeneralLinearGroup.ext_iff
#check Matrix.GeneralLinearGroup.mkOfDetNeZero
#check Units.isUnit

/-! Use in the project: When a statement mixes elements of GL and matrices, the arrow ↑
appears. `coe_mul` and `coe_inv` move ↑ through products and inverses.
Drill 8 trains the same moves on units of ℝ.
-/

/-! ### Skill: Move scalars with smul lemmas

A scalar is a number that multiplies a vector or a matrix. `c • A` is the scalar c times A.
LeanCourse25 Lecture13.lean, line 44, says that you type • as \smul.

Source: LeanCourse25 Lecture13.lean, lines 147-150, 166-173 and 301.
* A module over a ring R is a set M where you can add elements and multiply them by scalars
  from R. A vector space is a module over a field.
* Lines 147 and 166 declare the variables. The guide copies them.
* Each example has one tactic line.
-/
-- (adapted: added `section` and `end`, so that the variables stay inside this part)
section Lecture13Smul
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- > Goal: -k • v = k • -v. `neg_smul k v` changes the left side into -(k • v).
-- > `smul_neg k v` changes the right side into -(k • v). Then both sides are equal.
example (k : K) (v : V) : -k • v = k • -v := by
  rw [neg_smul k v, smul_neg k v]

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

-- > A scalar distributes over a sum.
example (r : R) (x y : M) : r • (x + y) = r • x + r • y := by exact DistribSMul.smul_add r x y
-- (adapted: the guide removed an end-of-line comment from each of the next five examples.
-- The comment was left from the exercise version of the lecture.)
-- > A sum of scalars distributes.
example (r s : R) (x : M) : (r + s) • x = r • x + s • x := by exact Module.add_smul r s x
-- > Two scalars combine. Lean reads r • s • x as r • (s • x).
example (r s : R) (x : M) : (r * s) • x = r • s • x := by exact mul_smul r s x
-- > The scalar 0 gives the zero element.
example (x : M) : (0 : R) • x = 0 := by exact zero_smul R x
-- > The scalar 1 changes nothing.
example (x : M) : (1 : R) • x = x := by exact MulAction.one_smul x
-- > Each scalar times the zero element gives zero.
example (r : R) : r • (0 : M) = 0 := by exact MulActionWithZero.smul_zero r

-- > Line 301. v is a vector in ℝ^ι. `two_smul` rewrites 2 • v as v + v.
-- > Then both sides are equal, and the goal closes.
example {ι : Type*} (v : ι → ℝ) : v + v = 2 • v := by rw [two_smul]
end Lecture13Smul

/-! Mathlib has more lemmas that move scalars. Put the cursor on each `#check` line below.

Mathlib name         | What it says
---------------------+-------------------------------------------------------------
smul_smul            | a • (b • x) = (a * b) • x
smul_mul_assoc       | (r • x) * y = r • (x * y)
Matrix.smul_mul      | (a • M) * N = a • (M * N) for matrices
Matrix.mul_smul      | M * (a • N) = a • (M * N) for matrices
-/
#check smul_smul
#check smul_mul_assoc
#check Matrix.smul_mul
#check Matrix.mul_smul

/-! Use in the project: D4 describes a scalar matrix by one real number δ ≠ 0. U3, U4 and F4
move such scalars through products of matrices. Before you choose a lemma, find the exact place
of • in the Infoview.
-/

/-! ### Skill: Uniqueness statements and unique existence

Injectivity is a uniqueness statement: two inputs with the same output are equal.

Source: LeanCourse25 Lecture3.lean, lines 114 and 117-126.
Line 114 defines `Injective`: f is injective when f x = f y implies x = y.
In this file, the full name is `Guide04.Injective`. Mathlib has its own `Function.Injective`.
-/
def Injective (f : ℝ → ℝ) : Prop := ∀ x y : ℝ, f x = f y → x = y

example (f g : ℝ → ℝ) (hg : Injective g) (hf : Injective f) :
    Injective (g ∘ f) := by
  -- > Goal: Injective (g ∘ f). `intro` takes two inputs x and y and the fact
  -- > hxy : (g ∘ f) x = (g ∘ f) y. New goal: x = y.
  intro x y hxy
  --specialize hg (f x) (f y) hxy
  --specialize hf x y hg
  --assumption
  -- > The three lecture comments above show another proof with `specialize`.
  -- > `apply hf` changes the goal x = y into f x = f y.
  apply hf
  -- > `apply hg` changes the goal f x = f y into g (f x) = g (f y).
  apply hg
  -- > `assumption` closes this goal with hxy, because (g ∘ f) x is g (f x).
  assumption
  done

/-! Source: LeanCourse25 Lecture3.lean, lines 249-261. A strictly increasing function is
injective. `StrictMono f` says: a < b implies f a < f b.
* `rw [Injective]` and `rw [StrictMono] at hf` replace the names by their definitions.
* `lt_trichotomy x y` says: x < y or x = y or x > y.
* The braces ⦃ ⦄ in the Infoview mark strict implicit inputs. You can ignore them here.
-/
example (f : ℝ → ℝ) (hf : StrictMono f) : Injective f := by
  -- > The goal becomes ∀ x y, f x = f y → x = y.
  rw [Injective]
  -- > hf becomes ∀ ⦃a b⦄, a < b → f a < f b.
  rw [StrictMono] at hf
  -- > New goal: x = y. The context gets hxy : f x = f y.
  intro x y hxy
  -- > A new fact with three cases for the order of x and y.
  have h : x < y ∨ x = y ∨ x > y := by
    exact lt_trichotomy x y
  -- > `obtain` with two bars gives three cases.
  obtain (h_lt | heq | h_gt) := h
  -- > Case x < y: hf gives f x < f y. This contradicts hxy. `linarith` finds it.
  · specialize hf h_lt
    linarith
  -- > Case x = y: `assumption` uses heq.
  · assumption
  -- > Case x > y: hf gives f y < f x. `linarith` again finds the contradiction.
  · specialize hf h_gt
    linarith
  done

/-! The statement `∃! x, P x` means: some x satisfies P, and every y that satisfies P is equal
to x. Mathlib defines it in the file `Mathlib/Basic/ExistsUnique.lean`, line 22.
Put the cursor on each `#check` line below.

Mathlib name         | What it does
---------------------+-----------------------------------------------------------------------
ExistsUnique.intro   | It proves ∃! x, P x from a witness w, a proof of P w, and a proof that
                     | every y with P y equals w.
ExistsUnique.exists  | From h : ∃! x, P x, the term h.exists gives ∃ x, P x.
ExistsUnique.unique  | From h : ∃! x, P x, hy₁ : P y₁ and hy₂ : P y₂, the term
                     | h.unique hy₁ hy₂ gives y₁ = y₂. You give the two proofs. Lean finds y₁
                     | and y₂ from them.
-/
#check ExistsUnique.intro
#check ExistsUnique.exists
#check ExistsUnique.unique

/-! Use in the project: U3 and U5 have the form "two decompositions of the same matrix have
equal parts". U4 has a weaker form: the parts are equal up to a sign.
LeanCourse25 Lecture3.lean, official lines 349-352 (lines 350-353 in your copy), states another
uniqueness statement: a sequence has at most one limit. The lecture gives no proof there, so
this guide does not copy it.
THM can be three separate theorems or one statement with ∃!. Hint 1 of THM in Part C is about
this choice.
-/

/-! ## Part B: Drills

The drills are practice. They are not project nodes.

`sorry` is a placeholder for a missing proof. Lean accepts it, but it shows a warning:
"declaration uses 'sorry'". Each drill below ends with `sorry`.
1. Read the drill comment. It names the skill of Part A that the drill trains.
2. Replace `sorry` with your own proof. Follow the steps under "What to try".
3. When the warning goes away and no red error shows, your proof is complete.
4. Compare with Part E only after you tried.

You can work here in this file. You can also copy one drill into the file
`LeanCourse26/Projects/Iwasawa/Playground.lean`. That file already exists. It already has the
lines `import Mathlib` and `open Matrix`. Do not create a new file for the drills. Do not hand in
Playground.lean: it is practice, not project work.
-/

/-! ### Drill 1

Skill: Forward steps with have. Prove two small facts with `have`, then combine them.

What to try:
1. Write `have hm : m = 7 := by sorry` and `have hn : n = 3 := by sorry`.
2. Close the main goal from `hm` and `hn` with angle brackets.
3. Replace each inner `sorry`. `linarith` can add and subtract the hypotheses.
-/
example (m n : ℤ) (h1 : m + n = 10) (h2 : m - n = 4) : m = 7 ∧ n = 3 := by
  sorry

/-! ### Drill 2

Skill: Give a proof as an argument. Give proofs as inputs to Mathlib lemmas.

What to try:
1. Write `#check pow_pos` and `#check add_pos` above the example. Read which proofs they need.
2. Get `0 < a ^ 3` from `pow_pos` in a `have`.
3. Give two positivity proofs to `add_pos`.
-/
example (a : ℝ) (ha : 0 < a) : 0 < a ^ 3 + a := by
  sorry

/-! ### Drill 3

Skill: Unpack with obtain and give a witness with use. Give a witness for an `∃` goal.

What to try:
1. Choose a witness on paper. Give it with `use`.
2. Read the new goal in the Infoview. Close it with `norm_num`.
-/
example : ∃ x : ℝ, x ^ 2 = 4 := by
  sorry

/-! ### Drill 4

Skill: Unpack with obtain and give a witness with use. Unpack an existence hypothesis.

What to try:
1. Unpack `h` with `obtain ⟨k, hk⟩ := h`.
2. Find m as a formula in k on paper. Give it with `use`.
3. Replace n with `rw [hk]`. Then finish with `ring`.
-/
example (n : ℤ) (h : ∃ k : ℤ, n = 2 * k) : ∃ m : ℤ, n ^ 2 = 4 * m := by
  sorry

/-! ### Drill 5

Skill: Leave holes with refine, and Build and-statements with angle brackets.
Use `refine` with a witness and one hole for each condition.

What to try:
1. Write `refine ⟨2, ?_, ?_⟩`.
2. Read the two new goals. Close each goal after a focus dot `·`.
-/
example : ∃ x : ℝ, 0 < x ∧ x ^ 2 = 4 := by
  sorry

/-! ### Drill 6

Skill: Name an object with let or set. Name a repeated expression with `set`.

What to try:
1. Write `set t := x ^ 2 + 1 with ht`. Read the new goal.
2. Prove `0 < t` in a `have`. Inside it, use `ht` to get the formula back, then `positivity`.
3. Close the main goal with `mul_pos`.
-/
example (x : ℝ) : 0 < (x ^ 2 + 1) * (x ^ 2 + 1) := by
  sorry

/-! ### Drill 7

Skill: Chains of steps with calc. Write a `calc` chain that mixes `≤` and `=`.

What to try:
1. Write the chain on paper: x + y ≤ x + 2x = 3x ≤ 9.
2. Write `calc` with one line for each step. End each line with `:= by sorry`.
3. Replace each `sorry` with `linarith` or `ring`.
-/
example (x y : ℝ) (h1 : x ≤ 3) (h2 : y ≤ 2 * x) : x + y ≤ 9 := by
  sorry

/-! ### Drill 8

Skill: Coercions from GL to matrices. Move the arrow `↑` into a product and an inverse.
Units of ℝ work like elements of GL.

What to try:
1. Read the goal in the Infoview. Find each `↑`.
2. Move `↑` into the product with `Units.val_mul`.
3. Move `↑` into the inverse with `Units.val_inv_eq_inv_val`.
-/
example (u v : ℝˣ) : ((u⁻¹ * v : ℝˣ) : ℝ) = (u : ℝ)⁻¹ * (v : ℝ) := by
  sorry

/-! ### Drill 9

Skill: Move scalars with smul lemmas. Combine two scalars with `smul_smul`. Here v is a
vector in ℝ³, that is, a function from `Fin 3` to ℝ.

What to try:
1. Write `rw [smul_smul]`. Read the goal.
2. Finish the number calculation with `norm_num`.
-/
example (v : Fin 3 → ℝ) : (2 : ℝ) • ((3 : ℝ) • v) = (6 : ℝ) • v := by
  sorry

/-! ### Drill 10

Skill: Move scalars with smul lemmas. Move a scalar out of a product with `smul_mul_assoc`.
Here f and g are functions ℝ → ℝ. You can multiply them pointwise: (f * g) x = f x * g x.

What to try:
1. Find the lemma for `(r • x) * y` in the table of the smul skill in Part A.
2. Rewrite with it.
-/
example (c : ℝ) (f g : ℝ → ℝ) : (c • f) * g = c • (f * g) := by
  sorry

/-! ### Drill 11

Skill: Uniqueness statements and unique existence. Use the form "two solutions are equal".

What to try:
1. Show `x = 2` and `y = 2` with two `have` lines and `linarith`.
2. Rewrite the goal with both facts.
-/
example (x y : ℝ) (hx : 2 * x + 1 = 5) (hy : 2 * y + 1 = 5) : x = y := by
  sorry

/-! ### Drill 12

Skill: Uniqueness statements and unique existence. Prove an `∃!` statement.

What to try:
1. Write `refine ExistsUnique.intro 2 ?_ ?_`.
2. The first goal is a numeric check.
3. For the second goal, write `intro y hy`, then use `linarith`.
-/
example : ∃! x : ℝ, 2 * x + 1 = 5 := by
  sorry

/-! ## Part C: Your project nodes

This part describes the nodes of this guide in words. It contains no Lean statement and no Lean
proof. The hints name some Mathlib lemmas and tactics. The plans name some Mathlib terms, for
example LDL.lowerInv hS.
The statements, plans and hints come from the blueprint: the file `blueprint.html` in
`LeanCourse26/Projects/Iwasawa`. Three hints are written in words here, not in Lean notation.
The mark "(in words)" shows these hints.

Where you write the code: in your own project file for the core part. You create this file
yourself in the folder `LeanCourse26/Projects/Iwasawa`, and you choose its name.
* Do not write the core nodes in Warmup.lean. That file is for the n = 2 warm-up.
* Do not write them in Playground.lean or in this guide.
* A node must stand below all nodes that it uses. "Uses" in each block names these nodes.
  The M-nodes are Mathlib facts. You do not write them.

A possible work order: U2, U1, U3, U4 for uniqueness. Then F1, F2, F3, F4, E for existence.
THM comes last. U5 is optional.

When you are stuck:
1. Read "Hint 1" of the node. It is the first hint of the blueprint.
2. If Hint 1 did not help, read Hint 2 of the node in Part F at the end of this file.
3. If you are still stuck, send the file and the line to Claude for one hint.

"Skills you need" lists the skills in the order of Part A and the drills in number order.
This order is not the order of the steps of a proof.

The next block explains the words and the node names that Part C uses.
-/

/-! ### Words and nodes that Part C uses

This block copies the plain statements and the Mathlib lists of the blueprint.
It contains no Lean statement and no Lean proof of a project node.

Words:
* ⟹ means "implies".
* A_ii is the entry of the matrix A in row i and column i. Aₙₙ is the bottom-right entry.
* I is the identity matrix. Lean writes it as 1.
* Invertible: a matrix A is invertible when a matrix B gives A·B = I and B·A = I.
  Then A⁻¹ = B.
* GL(n, ℝ) is the group of invertible real n × n matrices. Lean writes it as `GL (Fin n) ℝ`.
* Upper triangular: every entry below the diagonal is 0. Lower triangular: every entry above
  the diagonal is 0. Mathlib: `Matrix.IsUpperTriangular`, `Matrix.IsLowerTriangular`.
* diagonal(v₁, …, vₙ) has v₁, …, vₙ on the diagonal and 0 elsewhere. Mathlib: `Matrix.diagonal`.
* O(n): a real n × n matrix k is in O(n) when k·kᵀ = I. Then kᵀ·k = I too.
  Mathlib: `Matrix.orthogonalGroup`. In Mathlib, O(n) is a submonoid. A submonoid is a set that
  contains 1 and contains the product of any two of its members.
* Uₙ (node D1): the upper triangular matrices with 1 on every diagonal entry.
* Yₙ (node D2): the diagonal matrices with positive entries and bottom-right entry 1.
* hⁿ (node D3): all products x·y with x ∈ Uₙ and y ∈ Yₙ. Equivalently: upper triangular,
  every diagonal entry > 0, and bottom-right entry 1. D3 has two options for the definition.
  Option A defines hⁿ by the products x·y. Option B defines hⁿ by the three properties.
  You choose one option when you write D3.
* Zₙ (node D4): the matrices δ·I with δ ∈ ℝ and δ ≠ 0. These matrices are the scalar
  matrices.
* Symmetric: a matrix S is symmetric when Sᵀ = S.
* Positive definite: a symmetric matrix S is positive definite when vᵀ·S·v > 0 for every
  vector v ≠ 0. Mathlib: `Matrix.PosDef S`.
* Conjugation: the matrix P·S·Pᵀ is the matrix S conjugated by P.
* Aᴴ is the conjugate transpose of A. Over ℝ, Aᴴ = Aᵀ. Mathlib also writes star A for Aᴴ.
* √a is the square root of a number a ≥ 0. D^{1/2} is the diagonal matrix with the square
  roots of the diagonal entries of D.
* sign t is 1 when t > 0, and −1 when t < 0. |t| is the absolute value of t.

Node | Statement in words
-----+---------------------------------------------------------------------------------------
T1   | The product of two upper triangular matrices is upper triangular. Its diagonal is the
     | product of the diagonals.
T2   | If A is upper triangular and invertible, then A⁻¹ is upper triangular, A_ii ≠ 0 and
     | (A⁻¹)_ii = 1/A_ii.
T3   | The transpose of an upper triangular matrix is lower triangular, and the reverse.
     | A matrix that is upper and lower triangular is diagonal.
T5   | If T is upper triangular and every T_ii ≠ 0, then T = x·t with x ∈ Uₙ and
     | t = diagonal(T₁₁, …, Tₙₙ).
T6   | Let t = diagonal(t₁, …, tₙ) with every t_i ≠ 0. Put ε := diagonal(sign t_i) and
     | a := diagonal(|t_i|). Then ε ∈ O(n), ε·ε = I and t = a·ε.
G1   | If h is invertible, then h·hᵀ is positive definite.
G2   | If T is invertible and T·Tᵀ = g·gᵀ, then T⁻¹·g ∈ O(n).
H1   | z ∈ hⁿ exactly when z is upper triangular, every z_ii > 0 and zₙₙ = 1. Then det z > 0,
     | so z is invertible.
M2   | The orthogonal group O(n). `Matrix.mem_orthogonalGroup_iff`: k ∈ O(n) ↔ k·kᵀ = 1.
     | `Matrix.mem_orthogonalGroup_iff'`: k ∈ O(n) ↔ kᵀ·k = 1.
M3   | Upper and lower triangular matrices: `Matrix.IsUpperTriangular`,
     | `Matrix.IsLowerTriangular`.
M4   | Diagonal and scalar matrices. A scalar matrix is c·I. Mathlib names: `Matrix.diagonal`,
     | `Matrix.smul_mul`, `Matrix.mul_smul`.
M5   | Positive definite matrices. The M5 list: `Matrix.PosDef`,
     | `Matrix.PosDef.mul_conjTranspose_self`, `Matrix.PosDef.inv`, `Matrix.PosDef.diag_pos`,
     | `Matrix.IsUnit.posDef_star_right_conjugate_iff`, `Matrix.vecMul_injective_of_isUnit`,
     | `Matrix.conjTranspose_eq_transpose_of_trivial`, `Matrix.star_eq_conjTranspose`.
M6   | The LDL decomposition: for every positive definite S, there is a lower triangular
     | invertible matrix P such that P·S·Pᵀ is diagonal. Every LDL name takes the proof
     | hS : S.PosDef, not the matrix S. Names: `LDL.lowerInv hS`, `LDL.diag hS`,
     | `LDL.lower hS`.
M7   | Rules for inverses and transposes. The M7 note: In Lean, A⁻¹ exists for every square
     | matrix. When det A is not a unit, Mathlib sets A⁻¹ = 0. So a rule that cancels A·A⁻¹
     | needs a proof that A is invertible. Mathlib uses three forms of this proof: `IsUnit A`,
     | `IsUnit A.det` and an instance `Invertible A`. `Matrix.mul_nonsing_inv` and
     | `Matrix.nonsing_inv_mul` need `IsUnit A.det`. `Matrix.isUnit_iff_isUnit_det` changes
     | `IsUnit A` into `IsUnit A.det`. `Matrix.invertibleOfIsUnitDet` makes the instance from
     | `IsUnit A.det`. Choose one form for your own statements, and prove the conversions once.
-/

/-! ### U1: Key lemma: triangular and orthogonal

Target in words: Let A be a real n × n matrix. If A is upper triangular, A ∈ O(n), and
A_ii > 0 for every i, then A = I.

Statement (blueprint): A upper triangular, A ∈ O(n), and A_ii > 0 for all i ⟹ A = I.

Plan in mathematics:
1. A·Aᵀ = I, because A is orthogonal. So A is invertible and A⁻¹ = Aᵀ (M7).
2. A⁻¹ is upper triangular (T2). Aᵀ is lower triangular (T3). So Aᵀ is upper and lower
   triangular, hence diagonal (T3). Then A is diagonal too.
3. A·Aᵀ = I gives A_ii² = 1. With A_ii > 0, A_ii = 1.
4. A is diagonal with ones on the diagonal: A = I.

Hint 1 (read only when you are stuck): From `Matrix.mem_orthogonalGroup_iff` get A·Aᵀ = I.
Then `Matrix.inv_eq_right_inv` gives A⁻¹ = Aᵀ.

Hint 2: This file does not show it. Open it in blueprint.html (node U1) only when Hint 1 did
not help.

Skills you need: Part A "Split a long proof into lemmas", "Forward steps with have" and
"Give a proof as an argument". Part B: Drill 1 and Drill 2.

Uses: T1, T2, T3, M2, M3, M7. Goldfeld: p. 12.

Where you write it: your core project file, below T1, T2 and T3.
-/

/-! ### U2: Quotients inside hⁿ

Target in words: Let z, z′ ∈ hⁿ and M := z′⁻¹·z. Then M is upper triangular,
M_ii = z_ii / z′_ii > 0 for every i, and Mₙₙ = 1.

Statement (blueprint): z, z′ ∈ hⁿ ⟹ M := z′⁻¹·z is upper triangular, M_ii = z_ii/z′_ii > 0,
and Mₙₙ = 1.

Plan in mathematics:
1. z and z′ are upper triangular with positive diagonal and last entry 1 (H1).
2. z′ is invertible (H1). So z′⁻¹ is upper triangular with diagonal 1/z′_ii (T2).
3. The product is upper triangular with diagonal z_ii/z′_ii (T1).

Hint 1 (read only when you are stuck): If you chose option B for hⁿ (D3), the facts about z
are the parts of the definition. Otherwise H1 gives them.

Hint 2: This file does not show it. Open it in blueprint.html (node U2) only when Hint 1 did
not help.

Skills you need: Part A "Forward steps with have", "Give a proof as an argument",
"Unpack with obtain and give a witness with use" and "Build and-statements with angle
brackets". Part B: Drill 1, Drill 2 and Drill 5.

Uses: H1, D3, T1, T2. Goldfeld: p. 12.

Where you write it: your core project file, below H1, D3, T1 and T2.
-/

/-! ### U3: Uniqueness of z

Target in words: Let z, z′ ∈ hⁿ, k, k′ ∈ O(n), d = δI and d′ = δ′I with δ, δ′ ≠ 0.
If z·k·d = z′·k′·d′, then z = z′.

Statement (blueprint): z·k·d = z′·k′·d′ with z, z′ ∈ hⁿ, k, k′ ∈ O(n), d = δI, d′ = δ′I
(δ, δ′ ≠ 0) ⟹ z = z′.

Plan in mathematics:
1. M := z′⁻¹·z = c·q with c := δ′/δ and q := k′·k⁻¹ ∈ O(n).
2. If c < 0, replace (c, q) by (−c, −q). So M = |c|·q with q ∈ O(n).
3. A := |c|⁻¹·M is upper triangular with positive diagonal (U2) and orthogonal. By U1, A = I.
4. So M = |c|·I. The last entry gives |c| = Mₙₙ = 1 (U2). So M = I and z = z′.

Hint 1 (in words; read only when you are stuck): First derive, as a `have`, that M equals the
scalar c times the orthogonal matrix q. To get it, multiply the equation by z′⁻¹ on the left
and by k⁻¹ on the right, and divide by δ.

Hint 2: This file does not show it. Open it in blueprint.html (node U3) only when Hint 1 did
not help.

Skills you need: Part A "Forward steps with have", "Name an object with let or set",
"Move scalars with smul lemmas" and "Uniqueness statements and unique existence".
Part B: Drill 6, Drill 9, Drill 10 and Drill 11.

Uses: U1, U2, H1, D4, M2. Goldfeld: Prop. 1.2.6, uniqueness part, p. 12.

Where you write it: your core project file, below U1, U2, H1 and D4.
-/

/-! ### U4: Uniqueness of k and d up to sign

Target in words: Let z ∈ hⁿ, k, k′ ∈ O(n), d = δI and d′ = δ′I with δ, δ′ ≠ 0.
If z·k·d = z·k′·d′, then k′ = ±k and d′ = ±d, with the same sign.

Statement (blueprint): z·k·d = z·k′·d′ ⟹ k′ = ±k and d′ = ±d, with the same sign.

Plan in mathematics:
1. Cancel z: k·d = k′·d′. So k′⁻¹·k = (δ′/δ)·I.
2. This matrix is orthogonal, so (δ′/δ)² = 1 and δ′/δ = ±1.

Hint 1 (read only when you are stuck): Cancel z with its inverse. H1 gives det z > 0, so z is
invertible.

Hint 2: This file does not show it. Open it in blueprint.html (node U4) only when Hint 1 did
not help.

Skills you need: Part A "Forward steps with have", "Give a proof as an argument",
"Move scalars with smul lemmas" and "Uniqueness statements and unique existence".
Part B: Drill 2, Drill 10 and Drill 11.

Uses: H1, M2, D4, M7. Goldfeld: Prop. 1.2.6, pp. 11-12.

Where you write it: your core project file, below H1 and D4.
-/

/-! ### U5: Coordinates of z are unique (optional)

Target in words: If x·y = x′·y′ with x, x′ ∈ Uₙ and y, y′ ∈ Yₙ, then x = x′ and y = y′.

Statement (blueprint): x·y = x′·y′ with x, x′ ∈ Uₙ and y, y′ ∈ Yₙ ⟹ x = x′ and y = y′.

Plan in mathematics:
1. The diagonal of x·y is y (T1). So y = y′.
2. y is invertible, so cancel it: x = x′.

Hint 1 (read only when you are stuck): Compare diagonal entries of both sides first, with T1.

Hint 2: This file does not show it. Open it in blueprint.html (node U5) only when Hint 1 did
not help.

Skills you need: Part A "Forward steps with have", "Give a proof as an argument" and
"Uniqueness statements and unique existence". Part B: Drill 1 and Drill 11.

Uses: T1, D1, D2, D3. Goldfeld: Def. 1.2.3 (the coordinates x_ij, y_i).

Where you write it: your core project file, below T1, D1, D2 and D3.
-/

/-! ### F1: Lower factorization h = L·m

Target in words: For every invertible real n × n matrix h, there are a lower triangular
invertible matrix L and a matrix m ∈ O(n) with h = L·m.

Statement (blueprint): For every invertible h there are L lower triangular invertible and
m ∈ O(n) with h = L·m.

Plan in mathematics:
1. S := h·hᵀ is positive definite (G1). Let hS be this fact.
2. LDL (M6): P := LDL.lowerInv hS is lower triangular and invertible, and
   D := LDL.diag hS = P·S·Pᵀ is diagonal. Mathlib also names R := P⁻¹ = LDL.lower hS.
   R is lower triangular, and S = R·D·Rᵀ.
3. D is positive definite, because it is S conjugated by the invertible P. So its entries d_i
   are > 0.
4. Put D^{1/2} := diagonal(√d_i) and L := R·D^{1/2}. L is lower triangular (a product of
   lower triangular matrices) and invertible (R is invertible, and every √d_i > 0).
   L·Lᵀ = R·D^{1/2}·D^{1/2}·Rᵀ = R·D·Rᵀ = S = h·hᵀ.
5. By G2, m := L⁻¹·h ∈ O(n), and L·m = h.

Hint 1 (read only when you are stuck): Name the objects first with `set` or `let`: S, the LDL
matrices, the entries d_i and the square-root diagonal D^{1/2}. Prove d_i > 0 as a separate
`have`.

Hint 2: This file does not show it. Open it in blueprint.html (node F1) only when Hint 1 did
not help.

Skills you need: Part A "Forward steps with have", "Give a proof as an argument",
"Leave holes with refine" and "Name an object with let or set".
Part B: Drill 2, Drill 5 and Drill 6.

Uses: G1, G2, M6, M5, M3, M4, M7, M2. Goldfeld: proof of Prop. 1.2.6, (1.2.7), pp. 11-12.

Where you write it: your core project file, below G1 and G2.
-/

/-! ### F2: Flip to upper: g = T·k₀

Target in words: For every invertible real n × n matrix g, there are an upper triangular
invertible matrix T and a matrix k₀ ∈ O(n) with g = T·k₀.

Statement (blueprint): For every invertible g there are T upper triangular invertible and
k₀ ∈ O(n) with g = T·k₀.

Plan in mathematics:
1. Apply F1 to h := (gᵀ)⁻¹: (gᵀ)⁻¹ = L·m.
2. Invert and transpose: g = ((L·m)ᵀ)⁻¹ = (mᵀ·Lᵀ)⁻¹ = (Lᵀ)⁻¹·(mᵀ)⁻¹.
3. (mᵀ)⁻¹ = m, because mᵀ·m = I.
4. Lᵀ is upper triangular, because L is lower triangular (T3). Lᵀ is invertible, because L is
   invertible (F1). So T := (Lᵀ)⁻¹ is upper triangular and invertible (T2). Put k₀ := m.

Hint 1 (in words; read only when you are stuck): Choose one form of "invertible" for the
hypothesis of F1 that also applies to (gᵀ)⁻¹. Then F1 applies to (gᵀ)⁻¹ without building a
new element of GL. The M7 note in the block "Words and nodes that Part C uses" lists the
conversions between the forms of "invertible".

Hint 2: This file does not show it. Open it in blueprint.html (node F2) only when Hint 1 did
not help.

Skills you need: Part A "Give a proof as an argument", "Unpack with obtain and give a witness
with use" and "Chains of steps with calc". Part B: Drill 2, Drill 4 and Drill 7.

Uses: F1, T2, T3, M7, M2. Goldfeld: p. 12.

Where you write it: your core project file, below F1, T2 and T3.
-/

/-! ### F3: Normal form g = x·a·k

Target in words: For every invertible real n × n matrix g, there are x ∈ Uₙ,
a = diagonal(a₁, …, aₙ) with all a_i > 0, and k ∈ O(n) with g = x·a·k.

Statement (blueprint): For every invertible g there are x ∈ Uₙ, a = diagonal(a₁, …, aₙ) with
all a_i > 0, and k ∈ O(n) with g = x·a·k.

Plan in mathematics:
1. g = T·k₀ (F2), and T_ii ≠ 0 (T2).
2. T = x·t with t = diagonal of T (T5).
3. t = a·ε with a = diagonal(|T_ii|) and ε a sign matrix (T6).
4. g = x·a·(ε·k₀), and ε·k₀ ∈ O(n).

Hint 1 (read only when you are stuck): Chain the three lemmas with `obtain`: first F2, then
T5, then T6. Each step adds named objects to the context.

Hint 2: This file does not show it. Open it in blueprint.html (node F3) only when Hint 1 did
not help.

Skills you need: Part A "Unpack with obtain and give a witness with use", "Leave holes with
refine" and "Chains of steps with calc". Part B: each drill names its skill. Practice the
drills of these skills.

Uses: F2, T2, T5, T6, M2. Goldfeld: p. 12.

Where you write it: your core project file, below F2, T2, T5 and T6.
-/

/-! ### F4: Normalize the last entry

Target in words: Let g = x·a·k as in F3, and let c := aₙₙ. Then y := a/c ∈ Yₙ, and
g = (x·y)·k·(c·I).

Statement (blueprint): If g = x·a·k as in F3 and c := aₙₙ, then g = (x·y)·k·(c·I) with
y := a/c ∈ Yₙ.

Plan in mathematics:
1. a = c·y, with c > 0 and yₙₙ = 1.
2. Scalar matrices commute with every matrix: x·(c·y)·k = (x·y)·k·(c·I).

Hint 1 (in words; read only when you are stuck): Prove that a equals c times y as an equation
of diagonal matrices. Compare the entries.

Hint 2: This file does not show it. Open it in blueprint.html (node F4) only when Hint 1 did
not help.

Skills you need: Part A "Name an object with let or set", "Chains of steps with calc" and
"Move scalars with smul lemmas". Part B: Drill 6, Drill 7, Drill 9 and Drill 10.

Uses: F3, H1, D2, D3, D4, M4. Goldfeld: p. 12.

Where you write it: your core project file, below F3, H1, D2, D3 and D4.
-/

/-! ### E: Existence (Prop. 1.2.6, part 1)

Target in words: For every g ∈ GL(n, ℝ), there are z ∈ hⁿ, k ∈ O(n) and d ∈ Zₙ with
g = z·k·d.

Statement (blueprint): For every g ∈ GL(n, ℝ) there are z ∈ hⁿ, k ∈ O(n) and d ∈ Zₙ with
g = z·k·d.

Plan in mathematics:
1. F3 gives g = x·a·k.
2. F4 turns this into g = z·k·d, with z := x·y ∈ hⁿ and d := c·I ∈ Zₙ.

Hint 1 (read only when you are stuck): This theorem is short when F4 exists: `obtain` the
pieces, then give them with `refine ⟨…⟩` or `use`.

Hint 2: This file does not show it. Open it in blueprint.html (node E) only when Hint 1 did
not help.

Skills you need: Part A "Unpack with obtain and give a witness with use", "Leave holes with
refine" and "Coercions from GL to matrices". Part B: each drill names its skill. Practice the
drills of these skills.

Uses: F3, F4, D3. Goldfeld: Prop. 1.2.6, pp. 11-12.

Where you write it: your core project file, below F3 and F4.
-/

/-! ### THM: Goldfeld, Proposition 1.2.6

Target in words: Every g ∈ GL(n, ℝ) is z·k·d with z ∈ hⁿ, k ∈ O(n) and d ∈ Zₙ. The factor z
is unique. The factors k and d are unique up to the sign ±I.

Statement (blueprint): Every g ∈ GL(n, ℝ) is z·k·d with z ∈ hⁿ, k ∈ O(n), d ∈ Zₙ. The factor
z is unique. The factors k and d are unique up to ±I.

Plan in mathematics:
1. Existence: E.
2. Uniqueness of z: U3.
3. Uniqueness of k and d up to sign: U4.
First decide the form of the final statement: three theorems, or one statement with ∃!.

Hint 1 (read only when you are stuck): Choose the form: one existence theorem and two
uniqueness theorems, or one statement with ∃!. Separate theorems are easier to read and to
present.

Hint 2: This file does not show it. Open it in blueprint.html (node THM) only when Hint 1 did
not help.

Skills you need: Part A "Split a long proof into lemmas", "Build and-statements with angle
brackets" and "Uniqueness statements and unique existence". Part B: Drill 5, Drill 11 and
Drill 12.

Uses: E, U3, U4. Goldfeld: Prop. 1.2.6, p. 11.

Where you write it: your core project file, at the end, below E, U3 and U4.
-/

/-! ## Part D: Common errors

The left column shows the start of the error message in the Infoview.

Message in Lean            | What it means                     | What to do
---------------------------+-----------------------------------+-----------------------------------
unsolved goals             | A goal is still open at the end   | Put the cursor at the end of the
                           | of a proof or of a have block.    | block. Read the open goal in the
                           |                                   | Infoview, and add a tactic for it.
No goals to be solved      | A tactic runs after all goals are | Delete the extra tactic. Check the
                           | closed. use and rw can close a    | Infoview after each line.
                           | goal by themselves.               |
Unknown identifier `hx`    | Lean does not know the name. It   | Check the spelling and the
                           | is misspelled, or no have,        | context. A name from obtain exists
                           | obtain, intro or set introduced   | only after the obtain line.
                           | it before this line.              |
Type mismatch ...          | An object has the wrong type. For | Write the coercion with a type
but is expected            | example, Lean expects an element  | ascription. Example:
to have type               | of GL, but you gave a matrix.     | (g : Matrix (Fin n) (Fin n) ℝ)
                           | Lean has no automatic conversion  |
                           | from a matrix to GL.              |
Application type mismatch  | A lemma got an input of the wrong | Hover over the lemma and read its
                           | form. For example, add_pos needs  | inputs. Prove the needed form
                           | a proof of 0 < a, but you gave a  | first with a have.
                           | proof of 0 ≤ a.                   |
Tactic `rewrite` failed:   | The left side of the lemma does   | Compare the goal with the lemma.
Did not find an occurrence | not occur in the goal in exactly  | Regroup first, for example with
of the pattern             | this form. Often the brackets, a  | Matrix.mul_assoc, or rewrite from
                           | ↑ or the place of • are           | right to left with ←.
                           | different.                        |
invalid 'calc' step,       | A calc line does not start with   | Make each _ line continue the line
left-hand side is          | the right side of the line above. | above. Start the first line with
                           | Or the first line does not start  | the left side of the goal. The
                           | with the left side of the goal.   | message shows both expressions.
linarith failed to find    | linarith cannot get the goal from | Add the missing fact with have, or
a contradiction            | the linear facts in the context.  | give it directly, as in
                           |                                   | linarith [h].
-/

/-! ## Part E: Solutions of the drills

Open only after you tried.

The solutions are AI-written code. They are practice solutions, not project code.
Do not copy them into a project file.
-/

/-! ### Solution of Drill 1 -/
example (m n : ℤ) (h1 : m + n = 10) (h2 : m - n = 4) : m = 7 ∧ n = 3 := by
  -- > New fact hm. `linarith` adds h1 and h2: 2 * m = 14.
  have hm : m = 7 := by linarith
  -- > New fact hn. `linarith` subtracts h2 from h1: 2 * n = 6.
  have hn : n = 3 := by linarith
  -- > The angle brackets build the ∧ from the two facts.
  exact ⟨hm, hn⟩

/-! Why it works: Each `have` adds one named fact to the context. `linarith` finds the needed
sum or difference of h1 and h2. The angle brackets build the ∧ from the two facts.
-/

/-! ### Solution of Drill 2 -/
example (a : ℝ) (ha : 0 < a) : 0 < a ^ 3 + a := by
  -- > `pow_pos` takes the proof ha and the exponent 3. It gives 0 < a ^ 3.
  have h1 : 0 < a ^ 3 := pow_pos ha 3
  -- > `add_pos` takes two positivity proofs. It gives the positivity of the sum.
  exact add_pos h1 ha

/-! ### Solution of Drill 3 -/
example : ∃ x : ℝ, x ^ 2 = 4 := by
  -- > `use 2` puts 2 in the place of x. New goal: 2 ^ 2 = 4.
  use 2
  -- > The goal is a numeric fact. `norm_num` checks it.
  norm_num

/-! ### Solution of Drill 4 -/
example (n : ℤ) (h : ∃ k : ℤ, n = 2 * k) : ∃ m : ℤ, n ^ 2 = 4 * m := by
  -- > The context gets k and hk : n = 2 * k.
  obtain ⟨k, hk⟩ := h
  -- > k ^ 2 is the witness. New goal: n ^ 2 = 4 * k ^ 2.
  use k ^ 2
  -- > `rw [hk]` replaces n. New goal: (2 * k) ^ 2 = 4 * k ^ 2.
  rw [hk]
  -- > Both sides are polynomials in k. `ring` proves the identity.
  ring

/-! ### Solution of Drill 5 -/
example : ∃ x : ℝ, 0 < x ∧ x ^ 2 = 4 := by
  -- > The witness is 2. The two holes become two goals: 0 < 2 and 2 ^ 2 = 4.
  refine ⟨2, ?_, ?_⟩
  -- > Both goals are numeric facts.
  · norm_num
  · norm_num

/-! ### Solution of Drill 6 -/
example (x : ℝ) : 0 < (x ^ 2 + 1) * (x ^ 2 + 1) := by
  -- > `set` replaces both copies of x ^ 2 + 1 by t. New goal: 0 < t * t.
  -- > The context gets t := x ^ 2 + 1 and ht : t = x ^ 2 + 1.
  set t := x ^ 2 + 1 with ht
  -- > A new fact. Inside its proof, `rw [ht]` turns the goal 0 < t into 0 < x ^ 2 + 1.
  -- > `positivity` sees a square plus a positive number.
  have htpos : 0 < t := by
    rw [ht]
    positivity
  -- > `mul_pos` takes two positivity proofs. It gives 0 < t * t.
  exact mul_pos htpos htpos

/-! ### Solution of Drill 7 -/
example (x y : ℝ) (h1 : x ≤ 3) (h2 : y ≤ 2 * x) : x + y ≤ 9 := by
  -- > Each line proves one small step. Lean combines the ≤ steps and the = step into one ≤.
  calc
    x + y ≤ x + 2 * x := by linarith
    _ = 3 * x := by ring
    _ ≤ 9 := by linarith

/-! ### Solution of Drill 8 -/
example (u v : ℝˣ) : ((u⁻¹ * v : ℝˣ) : ℝ) = (u : ℝ)⁻¹ * (v : ℝ) := by
  -- > `Units.val_mul` moves ↑ into the product: ↑u⁻¹ * ↑v = (↑u)⁻¹ * ↑v.
  -- > `Units.val_inv_eq_inv_val` moves ↑ into the inverse. Then both sides are equal.
  rw [Units.val_mul, Units.val_inv_eq_inv_val]

/-! Why it works: For `GL (Fin n) ℝ`, the same moves use `Matrix.GeneralLinearGroup.coe_mul`
and `Matrix.GeneralLinearGroup.coe_inv`.
-/

/-! ### Solution of Drill 9 -/
example (v : Fin 3 → ℝ) : (2 : ℝ) • ((3 : ℝ) • v) = (6 : ℝ) • v := by
  -- > `smul_smul` turns two scalars in a row into one scalar product: (2 * 3) • v = 6 • v.
  rw [smul_smul]
  -- > 2 * 3 = 6 is a numeric fact. `norm_num` finishes the goal.
  norm_num

/-! ### Solution of Drill 10 -/
example (c : ℝ) (f g : ℝ → ℝ) : (c • f) * g = c • (f * g) := by
  -- > `smul_mul_assoc` moves the scalar from the first factor to the front of the product.
  -- > After the rewrite, both sides are equal. For matrices, `Matrix.smul_mul` does this job.
  rw [smul_mul_assoc]

/-! ### Solution of Drill 11 -/
example (x y : ℝ) (hx : 2 * x + 1 = 5) (hy : 2 * y + 1 = 5) : x = y := by
  -- > Both solutions are equal to the same number.
  have hx2 : x = 2 := by linarith
  have hy2 : y = 2 := by linarith
  -- > After the two rewrites, the goal is 2 = 2. `rw` closes it by itself.
  rw [hx2, hy2]

/-! ### Solution of Drill 12 -/
example : ∃! x : ℝ, 2 * x + 1 = 5 := by
  -- > `ExistsUnique.intro` needs the witness, a proof that it is a solution, and a proof that
  -- > every solution equals it. The two holes become the last two inputs.
  refine ExistsUnique.intro 2 ?_ ?_
  -- > First goal: 2 * 2 + 1 = 5. A numeric check.
  · norm_num
  -- > Second goal: every solution y equals 2. `intro y hy` gives hy : 2 * y + 1 = 5.
  · intro y hy
    linarith

/-!
## Part F: The Lean hints of your project nodes

Read these hints only when you are stuck on a project node.
Read Hint 1 first. Try the next step yourself. Read Hint 2 only if you are still stuck.
The hints come from the blueprint. They name Mathlib lemmas and tactics. They are not proofs.

### U1: Key lemma: triangular and orthogonal

Hint 1: From `Matrix.mem_orthogonalGroup_iff` get A·Aᵀ = I. Then `Matrix.inv_eq_right_inv` gives A⁻¹
= Aᵀ.

Hint 2: For an off-diagonal entry, move the upper-triangular property of A⁻¹ to Aᵀ by rewriting with
A⁻¹ = Aᵀ. For a diagonal entry, read the (i, i) entry of A·Aᵀ = I with T1.

### U2: Quotients inside hⁿ

Hint 1: If you chose option B for hⁿ (D3), the facts about z are the parts of the definition.
Otherwise H1 gives them.

Hint 2: M_ii = (z′⁻¹)_ii·z_ii. Combine T1 and T2, then use `div_pos` or `mul_pos`.

### U3: Uniqueness of z

Hint 1: First derive M = c • q as a `have`: multiply the equation by z′⁻¹ on the left, by k⁻¹ on the
right, and divide by δ.

Hint 2: Collect all scalars into one factor with `Matrix.smul_mul` and `Matrix.mul_smul`. For the
sign of c, split with `lt_or_gt_of_ne`.

### U4: Uniqueness of k and d up to sign

Hint 1: Cancel z with its inverse. H1 gives det z > 0, so z is invertible.

Hint 2: c·c = 1 in ℝ gives c = 1 or c = −1: `mul_self_eq_one_iff`.

### U5: Coordinates of z are unique (optional)

Hint 1: Compare diagonal entries of both sides first, with T1.

Hint 2: Cancel y on the right with `Matrix.mul_nonsing_inv` after you multiply by y⁻¹.

### F1: Lower factorization h = L·m

Hint 1: Name the objects first with `set` or `let`: S, the LDL matrices, the entries d_i and the
square-root diagonal D^{1/2}. Prove d_i > 0 as a separate `have`.

Hint 2: For d_i > 0: `LDL.diag_eq_lowerInv_conj` writes D as P·S·Pᴴ. In the M5 list, find the lemma
about conjugation by an invertible matrix (Mathlib writes star P, and star P = Pᴴ for matrices) and
the lemma about the diagonal entries of a positive definite matrix.

### F2: Flip to upper: g = T·k₀

Hint 1: State F1 for any matrix h with `IsUnit h`. Then F1 applies to (gᵀ)⁻¹ without building a new
GL element. The note on M7 lists the conversions between the forms of ‘invertible’.

Hint 2: The rule (A·B)⁻¹ = B⁻¹·A⁻¹ for matrices is `Matrix.mul_inv_rev`. The rule (A⁻¹)ᵀ = (Aᵀ)⁻¹ is
`Matrix.transpose_nonsing_inv`. A rewrite with it goes from left to right; use ← for the other
direction.

### F3: Normal form g = x·a·k

Hint 1: Chain the three lemmas with `obtain`: first F2, then T5, then T6. Each step adds named
objects to the context.

Hint 2: O(n) is a submonoid, so ε·k₀ ∈ O(n) follows from `mul_mem`.

### F4: Normalize the last entry

Hint 1: Prove a = c • y as an equation of diagonal matrices by comparing entries.

Hint 2: Move the scalar to the end with `Matrix.smul_mul` and `Matrix.mul_smul`.

### E: Existence (Prop. 1.2.6, part 1)

Hint 1: This theorem is short when F4 exists: `obtain` the pieces, then give them with `refine ⟨…⟩`
or `use`.

Hint 2: GL elements and matrices appear together, so coercions appear. State the equation for the
underlying matrices: `(g : Matrix (Fin n) (Fin n) ℝ)`.

### THM: Goldfeld, Proposition 1.2.6

Hint 1: Choose the form: one existence theorem and two uniqueness theorems, or one statement with
∃!. Separate theorems are easier to read and to present.

Hint 2: If you want one statement, ask which factor is unique without any condition. Only that
factor can stand under ∃!. The sign freedom of k and d then needs its own clause or its own theorem.

-/
end Guide04
