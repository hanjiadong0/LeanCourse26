-- Guide 03: The toolkit lemmas (T1-T6, G1, G2, H1)
-- AI-written study guide (Claude Code, 2026-10-21). It contains worked examples from the
-- LeanCourse lectures, drills and their solutions. It contains no Lean statement or proof of a
-- project node. Han writes all project code in the project files.
import Mathlib

open Matrix

namespace Guide03

/-!
# Guide 03: The toolkit lemmas (T1-T6, G1, G2, H1)

## How to use this file

1. Read Part A, Part B and Part D from top to bottom.
   Read Part C one node at a time, when you start that node.
2. Put the cursor on a line. Then read the Infoview on the right side of VS Code.
   The Infoview shows the hypotheses and the goal at the cursor position.
3. In Part A, put the cursor after each tactic of a lecture example.
   Compare the goal in the Infoview with the remark above the tactic.
4. In Part B, replace each `sorry` by your own proof.
5. Compare your proof with Part E only after you tried.
6. Write the project code in your project file, not in this file.

## What you can do after this guide

- Write an entry of a matrix product as a finite sum, and reduce a sum to one term.
- Split a proof into cases with `rcases`, `by_cases` and `split_ifs`.
- Use the absolute-value lemmas that need a hypothesis as an argument.
- Rewrite forwards and backwards with hypotheses and with the Mathlib rules
  for transpose and inverse.
- Change between the three forms of "invertible" in Mathlib, and add an instance with `haveI`.
- Read a Mathlib definition or lemma, for example about triangular or positive definite
  matrices. Apply it to your hypotheses.

## Rules for this file

- The LeanCourse26 syllabus (page 2, Generative AI Policy) permits AI explanations of Lean
  concepts and tactics, and hints. It does not permit an AI-written complete proof of project work.
- Part A contains complete examples from the course lectures, with AI-written remarks.
- Part B and Part E contain AI-written practice drills and their solutions.
  The drills are not project nodes.
- Part C contains the mathematics and the blueprint hints of your project nodes.
  It names Mathlib lemmas from the blueprint, but it contains no Lean statement or proof.
- Do not copy code from this file into a project file. For a project node, write each line yourself.
- A successful Lean check does not show that you understand a proof.
  Make sure that you can explain each step of your project proofs in your own words.

## Where the examples come from

- "LeanCourse25 Lecture N" is the file `../LeanCourse25/LeanCourse25/Lectures/LectureN.lean`.
  The path starts at your LeanCourse26 folder.
- "LeanCourse26 Lecture 2" is the file `LeanCourse26/Lectures/Lecture2.lean` in this course.
- Line numbers refer to your local copies. In the official LeanCourse25 files (branch master),
  only Lecture 4 and Lecture 10 have other line numbers. There, Lecture 4 lines 94-98 are 93-97,
  Lecture 4 lines 432-435 are 431-434, Lecture 10 line 200 is 199,
  Lecture 10 lines 356-357 are 355-356, and Lecture 10 lines 373-375 are 372-374.
  The cited lines have the same text in both versions.
  In both files, one added line moves each later line down by 1.
- This file has `open Matrix` at the top. So it can write `ᵀ` for the transpose.
- Some lecture examples need an `open` line or a `variable` line from earlier in their lecture.
  This file copies such a line into a `section`, with its source line number.
  The copied line stops at the `end` of the section.
- A remark "(adapted: ...)" marks each change from the lecture text.
-/

/-!
## Words and symbols

Words that this guide uses:

- A *type* is a collection of objects, such as ℝ or Fin 3. Each object in Lean has exactly
  one type.
- `{α : Type*}` declares an arbitrary type α. The curly brackets tell Lean to find α from the
  other arguments.
- `(2 : Fin 4)` is a *type ascription*. It tells Lean that 2 is an element of the type Fin 4.
- A *predicate* is a statement about an object, for example "x is a unit".
- A *hypothesis* is a fact with a name, for example `h : x < 0`.
  All hypotheses together are the *context*.
- The *Infoview* is the panel on the right side of VS Code. It shows the context and the goal.
- A *tactic* is a command that changes the goal, for example `rw` or `linarith`.
- A *term* is a proof that you write directly, without tactics, for example `Finset.mem_univ x`.
- A *lemma* is a proved statement. Mathlib is the library that contains the lemmas.
- If h is an ↔ statement, then `h.mp` (also written `h.1`) uses h from left to right,
  and `h.mpr` (also written `h.2`) uses h from right to left.
- `A.det` is short for `Matrix.det A`, the determinant of A. This short form is *dot notation*
  (see the skill "Read a Mathlib statement").
- A *namespace* is the first part of a long name, such as `Finset.` in `Finset.mem_univ`.
  After `open Finset`, a file can write `mem_univ` for `Finset.mem_univ`.
  This file puts its own names into the namespace `Guide03`.
- A *section* is a part of a file between `section` and `end`.
  An `open` line or a `variable` line inside a section stops at the `end` of the section.
- A `variable` line declares objects, such as `(a b : ℝ)`.
  Lean adds them to each later statement in the same section that uses them.
- An *instance* is a fact or data that Lean finds itself
  (see the skill "Add an instance with have").
- A *strict implicit* argument, in the brackets ⦃ ⦄, is an argument that Lean fills in itself
  when you give the next argument.

Tactics and commands that this guide uses:

- `rfl` proves an equation whose two sides are equal by definition.
- `exact t` closes the goal with the term t.
- `apply t` uses the lemma or hypothesis t for the goal.
  Each condition of t that Lean cannot fill in becomes a new goal.
- `rw [h]` replaces the left side of the equation h by its right side in the goal.
  `rw [h] at h2` does this in the hypothesis h2.
  After a rewrite, `rw` tries `rfl` and closes the goal when it can.
- `intro x` takes the variable or the hypothesis x from a goal that starts with ∀ or →.
- `have h : P := proof` adds the new fact h : P to the context.
- `haveI` is a variant of `have`. This guide uses it to add an instance.
- `specialize h a` applies the hypothesis h to a, and keeps the result under the name h.
- `obtain h1 | h2 := h` and `rcases h with h1 | h2` split h : P ∨ Q into two cases.
- `left` and `right` choose one side of a goal P ∨ Q.
- `constructor` splits a goal P ∧ Q into the two goals P and Q.
- `assumption` closes the goal with a hypothesis that fits the goal.
- `by_cases h : P` makes two cases: one with h : P, and one with h : ¬P.
- `split_ifs with h` splits a goal that contains `if c then x else y` into two cases.
- `push_neg at h` moves a ¬ inside h, for example from ¬x < 2 to 2 ≤ x.
- `simp` simplifies the goal with many standard Mathlib lemmas.
- `norm_num` proves facts about concrete numbers, such as 1 ≤ 2.
- `linarith` proves a linear equation or inequality from the hypotheses.
- `ring` proves an identity between polynomial expressions, such as (a + 1)·2 = 2a + 2.
- `positivity` proves a goal 0 < e or 0 ≤ e from the form of the expression e.
- `induction n with` proves a statement for every natural number n:
  first for 0, and then for n + 1 from the statement for n.
- `unfold f` replaces the name f in the goal by its definition.
- `infer_instance` proves a goal that is an instance, with type class search.
- `done` checks that no goal remains.
- `#check t` shows the type of t. For a lemma, it shows the statement.
- `#eval e` calculates the value of e and shows it.

Symbols:

  Lean           | Meaning                                                | How to type it
  ---------------+--------------------------------------------------------+-------------------------
  ⊢              | The goal: the statement that you must prove now. The   | You do not type it.
                 | Infoview shows it below the hypotheses.                |
  ℝ, ℕ, ℤ, ℚ     | The real numbers, the natural numbers, the integers,   | \R, \N, \Z, \Q
                 | the rational numbers.                                  |
  α              | A Greek letter. Lectures use it as the name of a type. | \alpha
  Fin n          | The type with the n elements 0, 1, …, n − 1. Rows and  | Normal keys.
                 | columns of an n × n matrix have this type.             |
  !![1, 2; 3, 4] | A matrix, written row by row. A ; starts a new row.    | Normal keys.
  ∑ j, f j       | The sum of all f j, where j runs through a finite      | \sum
                 | type. ∑ i ∈ s, f i is the sum over a finite set s.     |
  ∏ i, f i       | The product of all f i, where i runs through a finite  | \prod
                 | type. ∏ i ∈ s, f i is the product over a finite set s. |
  ∈              | "is an element of".                                    | \in
  →              | "implies". It is also the arrow in a function type     | \to or \r
                 | such as ℝ → ℝ.                                         |
  ↔              | "if and only if".                                      | \iff
  ∀, ∃           | "for all", "there exists".                             | \forall, \exists
  ∧, ∨, ¬        | "and", "or", "not".                                    | \and, \or, \not
  ≠              | "is not equal to".                                     | \ne
  ≤, ≥           | "is less than or equal to", "is greater than or equal  | \le, \ge
                 | to".                                                   |
  ←              | In rw [← h]: use the equation h from right to left.    | \l or \leftarrow
  ∘              | The composition of functions: (g ∘ f) x = g (f x).     | \circ
  •              | The scalar multiplication, as in k • v.                | \smul
  ↑              | The Infoview shows ↑ where Lean changes an object into | \u (you only read it)
                 | another type, for example a natural number into a      |
                 | rational number.                                       |
  ᵀ              | The transpose of a matrix, as in Aᵀ. It needs open     | \^T
                 | Matrix.                                                |
  ᴴ              | The conjugate transpose. Over ℝ it is equal to ᵀ.      | \^H
  ⁻¹             | The inverse, as in A⁻¹ or x⁻¹.                         | \inv or \-1
  ⅟              | The inverse that an instance `Invertible x` stores, as | \frac1 (you only read
                 | in ⅟x (see Drill 10).                                  | it)
  ˣ              | The units of a ring, as in ℤˣ: the elements that have  | \^x
                 | an inverse.                                            |
  ᵒᵈ             | The order dual: the same type with the reversed order. | \od
  ⦃ ⦄            | Brackets for strict implicit arguments in a Mathlib    | \{{ and \}}
                 | definition. You only read them.                        |
  →₀             | In n →₀ ℝ: the type of finitely supported functions    | \to0 or \r0
                 | (see the skill "Read a Mathlib statement"). You only   |
                 | read it.                                               |
  ·              | A bullet. It starts the proof of one goal when there   | \.
                 | are two or more goals.                                 |

The absolute value has its own entry here:

- Lean: `|x|`. Meaning: the absolute value of x.
- How to type it: Press the vertical bar key before and after x. Do not type a backslash.
  On a German keyboard, the bar is AltGr + <.
- Caution: VS Code changes `\|` into ∣ (divides), which is a different symbol.
-/

/-!
## Part A: Learn from the lectures

Each skill starts with a comment. The comment gives the source and says what the examples show.
Then the lecture code follows. It is complete and it compiles.
A remark above each tactic says what the tactic does and how the goal changes.
After the code, a second comment says how you use the skill in the toolkit.

### Skill: Sums over a finite type

From LeanCourse25 Lecture 10, lines 6, 200, 356-357, 373 and 375.

What the examples show:
- A finite set (type `Finset α`) is a set that Lean can list completely.
- `∑ i ∈ s, f i` is the sum of all `f i` with i in the finite set s.
- A finite type (`[Fintype α]`) has the finite set `Finset.univ` of all its elements.
- `Fin 5` is a finite type with the 5 elements 0, 1, 2, 3, 4.
-/

section Lecture10Sums

-- From LeanCourse25 Lecture 10, line 6.
-- (adapted: the lecture line is `open Function Finset`; this file opens only `Finset`)
-- After `open Finset`, the file can write `mem_univ` for `Finset.mem_univ`,
-- and `#s` for the number of elements of the finite set s.
open Finset

-- From LeanCourse25 Lecture 10, line 200.
-- `#eval` calculates 1 ^ 2 + 2 ^ 2 + 3 ^ 2. The Infoview shows 14.
#eval ∑ i ∈ {1, 2, 3}, i ^ 2

-- From LeanCourse25 Lecture 10, lines 356-357.
-- The statement: the number of elements of s is the sum of 1 over all elements of s.
-- Lean shows a yellow note: the name i is not used in the sum. That is harmless.
example {α : Type*} (s : Finset α) : #s = ∑ i ∈ s, 1 := by
  -- Goal: #s = ∑ i ∈ s, 1.
  -- `simp` knows that the sum of the constant 1 over s is #s. No goals remain.
  simp

-- From LeanCourse25 Lecture 10, line 373.
-- `Fintype.card` is the number of elements of a finite type.
-- Goal: Fintype.card (Fin 5) = 5. `simp` uses the Mathlib lemma `Fintype.card_fin`.
example : Fintype.card (Fin 5) = 5 := by simp

-- From LeanCourse25 Lecture 10, line 375.
-- Goal: x ∈ Finset.univ. There is no tactic here.
-- The term `mem_univ x` is a proof of the goal: each element is in `Finset.univ`.
example {α : Type*} [Fintype α] (x : α) : x ∈ Finset.univ := mem_univ x

end Lecture10Sums

/-!
How you use this skill in the toolkit:

- `∑ j, f j` is short for `∑ j ∈ Finset.univ, f j`. It is the sum over all j.
- The Mathlib lemma `Matrix.mul_apply` says: `(M * N) i k = ∑ j, M i j * N j k`.
- So `rw [Matrix.mul_apply]` turns an entry of a matrix product into a finite sum.
- Practice it in Drill 1.

### Skill: Lemmas about sums

From LeanCourse25 Lecture 6, lines 353-363 and 383-391.

What the examples show:
- `range n` is the finite set {0, 1, ..., n - 1} of natural numbers.
- Mathlib has lemmas for sums: `sum_range_zero` for the empty sum,
  and `sum_range_succ` to separate the last term.
- You can use a sum lemma as a term, or with `rw` inside a tactic proof.
-/

section Lecture6Sums

-- From LeanCourse25 Lecture 6, line 353.
-- After `open Finset`, `range` means `Finset.range`,
-- and `sum_range_zero` means `Finset.sum_range_zero`.
open Finset

-- From LeanCourse25 Lecture 6, lines 355-363.
/- We can use `∑ i ∈ range n, f i` to take the sum `f 0 + f 1 + ⋯ + f (n - 1)`. -/

-- `#eval` calculates 0 ^ 2 + 1 ^ 2 + ... + 10 ^ 2. The Infoview shows 385.
#eval ∑ i ∈ range 11, i ^ 2

-- The statement: a sum over `range 0`, the empty set, is 0.
example (f : ℕ → ℝ) : ∑ i ∈ range 0, f i = 0 :=
  -- No tactic: the Mathlib lemma `sum_range_zero`, applied to f, is a proof of the goal.
  sum_range_zero f

-- The statement: the sum over range (n + 1) is the sum over range n plus the last term f n.
example (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range (n + 1), f i = (∑ i ∈ range n, f i) + f n :=
  -- No tactic: the Mathlib lemma `sum_range_succ`, applied to f and n, is a proof of the goal.
  sum_range_succ f n

-- From LeanCourse25 Lecture 6, lines 383-391.
-- The statement: 0 + 1 + ... + n = n * (n + 1) / 2, calculated in the rational numbers ℚ.
-- `(i : ℚ)` changes the natural number i into a rational number.
example (n : ℕ) : ∑ i ∈ range (n + 1), (i : ℚ) = n * (n + 1) / 2 := by
  -- `induction n with` makes two cases: the case 0 (`zero`) and the case n + 1 (`succ`).
  -- In the case succ, the hypothesis `ih` gives the statement for n.
  induction n with
  -- Case zero. Goal: ∑ i ∈ range (0 + 1), ↑i = ↑0 * (↑0 + 1) / 2.
  -- `simp` calculates both sides as 0 and closes the goal.
  | zero => simp
  -- Case succ. Goal: ∑ i ∈ range (n + 1 + 1), ↑i = ↑(n + 1) * (↑(n + 1) + 1) / 2.
  -- The hypothesis is ih : ∑ i ∈ range (n + 1), ↑i = ↑n * (↑n + 1) / 2.
  | succ n ih =>
    -- `rw [sum_range_succ]` separates the last term ↑(n + 1) from the sum.
    -- Then `rw [ih]` replaces the remaining sum by the formula from ih.
    -- Goal now: ↑n * (↑n + 1) / 2 + ↑(n + 1) = ↑(n + 1) * (↑(n + 1) + 1) / 2.
    rw [sum_range_succ, ih]
    -- `push_cast` moves the change to ℚ inside: ↑(n + 1) becomes ↑n + 1.
    push_cast
    -- `ring` proves the remaining identity. Both sides are equal to (n² + 3n + 2) / 2.
    -- (adapted: the lecture has the two tactics `field_simp` and `norm_cast` in place of `ring`)
    -- `field_simp` clears denominators, and `norm_cast` moves a type change ↑ outward.
    -- This file does not use them.
    ring
  -- `done` checks that no goal remains.
  done

end Lecture6Sums

/-!
How you use this skill in the toolkit:

Mathlib has a lemma that reduces a sum to one term:

    Fintype.sum_eq_single (a) (h : ∀ x ≠ a, f x = 0) : ∑ x, f x = f a

- Read it like this: if every term except the term at a is 0, then the sum is the term at a.
- After `rw [Fintype.sum_eq_single a]`, Lean shows a second goal.
  This *side goal* is the condition h.
- The lemma `Finset.sum_eq_single` does the same for a sum over a finite set s.
  It gives two side goals.
- Practice it in Drill 2.

### Skill: Definitions that are for-all statements

From LeanCourse25 Lecture 3, lines 114, 117-126 and 249-261,
and from LeanCourse26 Lecture 2, lines 304-309.

What the examples show:
- A definition can be a for-all statement, such as `Injective` below.
- `rw [Injective]` unfolds the definition. `intro` and `apply` can also look inside it.
- `specialize h a` puts the object or the proof a into the hypothesis h.
- The Mathlib definition `StrictMono` has strict implicit arguments ⦃a b⦄.
  Lean fills them in when you give a proof of the condition a < b.
-/

-- From LeanCourse25 Lecture 3, line 114.
-- The definition: f is injective when f x = f y implies x = y, for all real numbers x and y.
-- In this file, its full name is `Guide03.Injective`.
-- Mathlib has its own `Function.Injective`. This file does not open `Function`.
def Injective (f : ℝ → ℝ) : Prop := ∀ x y : ℝ, f x = f y → x = y

-- From LeanCourse25 Lecture 3, lines 117-126.
-- The statement: if g and f are injective, then g ∘ f (first f, then g) is injective.
example (f g : ℝ → ℝ) (hg : Injective g) (hf : Injective f) :
    Injective (g ∘ f) := by
  -- Goal: Injective (g ∘ f).
  -- `intro x y hxy` looks inside the definition.
  -- It takes x, y and the hypothesis hxy : (g ∘ f) x = (g ∘ f) y. Goal now: x = y.
  intro x y hxy
  --specialize hg (f x) (f y) hxy
  --specialize hf x y hg
  --assumption
  -- (The three lines above are lecture comments. They show a second proof with `specialize`.)
  -- `apply hf` uses hf : ∀ x y, f x = f y → x = y for the goal x = y. Goal now: f x = f y.
  apply hf
  -- `apply hg` uses hg in the same way. Goal now: g (f x) = g (f y).
  apply hg
  -- `assumption` finds hxy. (g ∘ f) x is g (f x) by definition, so hxy fits the goal.
  assumption
  -- `done` checks that no goal remains.
  done

-- From LeanCourse25 Lecture 3, lines 249-261.
-- The statement: a strictly increasing function f : ℝ → ℝ is injective.
example (f : ℝ → ℝ) (hf : StrictMono f) : Injective f := by
  -- `rw [Injective]` unfolds the definition `Injective` above (lecture line 114).
  -- Goal now: ∀ (x y : ℝ), f x = f y → x = y.
  rw [Injective]
  -- `rw [StrictMono] at hf` unfolds the Mathlib definition in the hypothesis hf.
  -- hf now: ∀ ⦃a b : ℝ⦄, a < b → f a < f b.
  rw [StrictMono] at hf
  -- `intro` takes x, y and hxy : f x = f y. Goal now: x = y.
  intro x y hxy
  -- `have h` states a new fact h. Its proof follows on the next line.
  have h : x < y ∨ x = y ∨ x > y := by
    -- The Mathlib lemma `lt_trichotomy` proves exactly this fact.
    exact lt_trichotomy x y
  -- `obtain` splits h into three cases. Each case has the goal x = y.
  obtain (h_lt | heq | h_gt) := h
  -- Case 1 has h_lt : x < y.
  -- `specialize hf h_lt` applies hf to h_lt. Lean fills in a := x and b := y itself.
  -- hf now: f x < f y.
  · specialize hf h_lt
    -- hf : f x < f y and hxy : f x = f y contradict each other. `linarith` finds this.
    linarith
  -- Case 2 has heq : x = y. `assumption` finds heq.
  · assumption
  -- Case 3 has h_gt : x > y. After `specialize`, hf becomes f y < f x.
  · specialize hf h_gt
    -- `linarith` again finds a contradiction with hxy.
    linarith
  -- `done` checks that no goal remains.
  done

-- From LeanCourse26 Lecture 2, lines 304-309.
-- The statement: if p implies q, and p and q imply a = b, then p implies a + c = b + c.
example (p q : Prop) (a b c : ℝ) (hq : p → q) (hr : p → q → a = b) :
    p → (a + c = b + c) := by
  -- `intro hp` takes hp : p. Goal now: a + c = b + c.
  intro hp
  -- `specialize hq hp` applies hq to hp. hq now: q.
  specialize hq hp
  -- `specialize hr hp hq` applies hr to hp and hq. hr now: a = b.
  specialize hr hp hq
  -- `rw [hr]` replaces a by b. Goal now: b + c = b + c. `rw` closes it with `rfl`.
  rw [hr]

/-!
How you use this skill in the toolkit:

Mathlib defines triangular matrices in the same way. This is the Mathlib text in
`.lake/packages/mathlib/Mathlib/LinearAlgebra/Matrix/Block.lean`, lines 63-72,
without the two documentation lines:

    def BlockTriangular (M : Matrix m m R) (b : m → α) : Prop :=
      ∀ ⦃i j⦄, b j < b i → M i j = 0

    abbrev IsUpperTriangular [LT m] (M : Matrix m m R) : Prop :=
      M.BlockTriangular id

    abbrev IsLowerTriangular [LT m] (M : Matrix m m R) : Prop :=
      M.BlockTriangular toDual

The two documentation lines say: "`M` is upper triangular: entries below the diagonal vanish."
and "`M` is lower triangular: entries above the diagonal vanish."

How to read it:
- `def` makes a new definition. `abbrev` makes a definition that Lean unfolds automatically.
- `id` is the identity function. So `IsUpperTriangular` uses the usual order of the indices.
- "A is upper triangular" means: for all i and j, if j < i, then the entry A i j is 0.
- `⦃i j⦄` are strict implicit arguments. Lean fills in i and j when you give a proof of the
  condition, as the lecture example applies hf to h_lt.
- A question for you: what does Lean give you when you apply the hypothesis to a proof of j < i?
  Test it with `#check`.
- `IsLowerTriangular` uses `toDual`. This is the order dual (symbol ᵒᵈ): the same indices
  with the reversed order.
- Part C, in the subsection "The Mathlib nodes M1-M7", lists the Mathlib facts about triangular
  matrices (node M3). Read each one with `#check` before you use it.

Practice it in Drill 3 and Drill 4.

### Skill: Case split on an or statement

From LeanCourse25 Lecture 3, lines 234-246.

What the example shows:
- `rw [mul_eq_zero] at hyp` changes a product equation into an or statement.
- `obtain ha | hb := hyp` splits an or statement into two goals.
- `left` and `right` choose the side of an or statement in the goal.
-/

section Lecture3Or

-- From LeanCourse25 Lecture 3, line 234.
-- The lecture declares two real numbers a and b for the next examples.
variable (a b : ℝ)

-- From LeanCourse25 Lecture 3, line 235.
-- `#check` shows the Mathlib lemma `mul_eq_zero`: a product is 0 exactly when a factor is 0.
#check (mul_eq_zero : a * b = 0 ↔ a = 0 ∨ b = 0)

-- From LeanCourse25 Lecture 3, lines 237-246.
-- The statement: if a = a * b, then a = 0 or b = 1.
example : a = a * b → a = 0 ∨ b = 1 := by
  -- `intro h` takes h : a = a * b. Goal now: a = 0 ∨ b = 1.
  intro h
  -- `have hyp` states a * (b - 1) = 0. `linarith` proves it from h.
  have hyp : a * (b - 1) = 0 := by linarith
  -- `rw [mul_eq_zero] at hyp` changes hyp into: a = 0 ∨ b - 1 = 0.
  rw [mul_eq_zero] at hyp
  -- `obtain ha | hb := hyp` makes two goals, one for each side of ∨.
  obtain ha | hb := hyp
  -- Goal 1 has ha : a = 0. `left` chooses the left side. Goal now: a = 0.
  · left
    -- `assumption` finds ha.
    assumption
  -- Goal 2 has hb : b - 1 = 0. `right` chooses the right side. Goal now: b = 1.
  · right
    -- `linarith` proves b = 1 from hb.
    linarith
  -- `done` checks that no goal remains.
  done

end Lecture3Or

/-!
How you use this skill in the toolkit:

- For two different real numbers x and y, you often need two cases: x < y or y < x.
- The Mathlib lemma `lt_or_gt_of_ne` gives them. From `h : x ≠ y` it makes `x < y ∨ y < x`.
- Then `rcases lt_or_gt_of_ne h with h1 | h2` makes two goals.
- `rcases e with h1 | h2` does the same as `obtain h1 | h2 := e`.
- Practice it in Drill 5.

### Skill: Case split on a statement or an if

From LeanCourse25 Lecture 4, lines 94-98 and 432-435.

What the examples show:
- `by_cases hp : p` makes two cases: p is true, or p is false.
- `linarith` can use a negated inequality, such as ¬ y > 2 * z, directly.
-/

-- From LeanCourse25 Lecture 4, lines 94-98.
-- The statement: if p implies r, and not p implies r, then r.
example (p r : Prop) (h1 : p → r) (h2 : ¬ p → r) : r := by
  -- `by_cases hp : p` makes two goals with the goal r:
  -- goal 1 has hp : p, and goal 2 has hp : ¬p.
  by_cases hp : p
  -- In goal 1, `h1 hp` is a proof of r. `apply` uses it and closes the goal.
  · apply h1 hp
  -- In goal 2, `h2 hp` is a proof of r.
  · apply h2 hp
  -- `done` checks that no goal remains.
  done

-- From LeanCourse25 Lecture 4, lines 432-435.
-- The statement: from the three hypotheses, x = 3 * y.
example (x y z : ℝ) (hx : x ≤ 3 * y) (h2 : ¬ y > 2 * z)
    (h3 : x ≥ 6 * z) : x = 3 * y := by
  -- `linarith` reads h2 as y ≤ 2 * z. Then 3 * y ≤ 6 * z ≤ x, and hx gives x ≤ 3 * y.
  -- So x = 3 * y. `linarith` proves an equation as two inequalities.
  linarith
  -- `done` checks that no goal remains.
  done

/-!
How you use this skill in the toolkit:

- `split_ifs with h` works on a goal that contains `if c then x else y`. It makes two goals.
  In the first goal, you have `h : c`, and Lean puts x in place of the `if`.
  In the second goal, you have `h : ¬c`, and Lean puts y in place of the `if`.
- `push_neg at h` moves the ¬ inside. For example, it changes `h : ¬x < 2` into `h : 2 ≤ x`.
- Practice it in Drill 7.

### Skill: Rewrite step by step

From LeanCourse26 Lecture 2, lines 173-176 and 181-188,
and from LeanCourse25 Lecture 3, lines 191-193, and Lecture 13, lines 147-150.

What the examples show:
- `rw [h]` replaces the left side of h by the right side, in the goal.
- `rw [h] at h2` does the same in the hypothesis h2.
- `rw` also works with Mathlib lemmas, such as `add_comm`, and with ↔ hypotheses.
- A lemma inside `rw` can take arguments, as in `rw [neg_smul k v]`.
-/

-- From LeanCourse26 Lecture 2, lines 173-176.
example (a b c d e : ℝ) (h : a = b + c) (h' : e = d - b) :
    a + e = d + c := by
  -- `rw [h, h']` replaces a by b + c, and then e by d - b.
  -- Goal now: b + c + (d - b) = d + c.
  rw [h, h']
  -- `ring` proves this identity.
  ring

-- From LeanCourse26 Lecture 2, lines 181-188.
example (a b c d : ℝ) (h : a = b + c) (h' : b = 0) :
    a + d = d + c + b := by
  -- Goal: a + d = d + c + b. `rw [h']` replaces b by 0 in the goal.
  -- Goal now: a + d = d + c + 0.
  rw [h']
  -- `rw [h'] at h` replaces b by 0 in the hypothesis h. h now: a = 0 + c.
  rw [h'] at h
  -- `rw [h]` replaces a by 0 + c. Goal now: 0 + c + d = d + c + 0.
  rw [h]
  -- `rw [add_comm]` swaps the two parts of the first sum that it finds.
  -- Goal now: d + (0 + c) = d + c + 0.
  rw [add_comm]
  -- `rw [zero_add]` replaces 0 + c by c. Goal now: d + c = d + c + 0.
  rw [zero_add]
  -- `rw [add_zero]` replaces d + c + 0 by d + c. Goal now: d + c = d + c.
  -- `rw` then closes the goal itself with `rfl`.
  rw [add_zero]

-- From LeanCourse25 Lecture 3, lines 191-193.
-- The statement: if p ↔ r and q ↔ s, then (p and q) ↔ (r and s).
example (p q r s : Prop) (h : p ↔ r) (h' : q ↔ s) : p ∧ q ↔ r ∧ s := by
  -- `rw` also works with an ↔ hypothesis. `rw [h, h']` replaces p by r, and q by s.
  -- Goal now: r ∧ s ↔ r ∧ s. `rw` closes it with `rfl`.
  rw [h, h']
  -- `done` checks that no goal remains.
  done

section Lecture13Smul

-- From LeanCourse25 Lecture 13, line 147.
-- K is a field. `Module K V` says that V is a vector space over K.
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- From LeanCourse25 Lecture 13, lines 149-150.
-- `•` is the scalar multiplication. The statement: (-k) • v = k • (-v).
example (k : K) (v : V) : -k • v = k • -v := by
  -- `neg_smul k v` is the equation -k • v = -(k • v).
  -- `smul_neg k v` is the equation k • -v = -(k • v).
  -- After both rewrites, the goal is -(k • v) = -(k • v), and `rw` closes it.
  rw [neg_smul k v, smul_neg k v]

end Lecture13Smul

/-!
How you use this skill in the toolkit:

Some lemmas need a hypothesis as an argument. You write it after the lemma name,
as in `rw [abs_of_neg h]`. These are the lemmas for the absolute value |x| of a real number x:
- `abs_of_nonneg h` proves `|x| = x`. It needs `h : 0 ≤ x`.
- `abs_of_neg h` proves `|x| = -x`. It needs `h : x < 0`.
- `abs_of_nonpos h` proves `|x| = -x`. It needs `h : x ≤ 0`.
- `abs_nonneg x` proves `0 ≤ |x|`. It needs no hypothesis.

Practice it in Drill 6.

### Skill: Rewrite backwards

From LeanCourse26 Lecture 2, lines 199-205, and from LeanCourse25 Lecture 3, lines 4, 6 and 89-93.

What the examples show:
- `rw [← h]` replaces the right side of h by the left side.
- This also works with an ↔ lemma from Mathlib, such as `exp_le_exp`.
-/

-- From LeanCourse26 Lecture 2, lines 199-205.
/- You can use `rw [← h]` to rewrite backwards. -/

example (a b c : ℝ) (h : a + 1 = b) (h' : a + b = c) :
    c * 2 = a * 4 + 2 := by
  -- `← h'` replaces c (the right side of h') by a + b. Goal: (a + b) * 2 = a * 4 + 2.
  -- Then `← h` replaces b by a + 1. Goal now: (a + (a + 1)) * 2 = a * 4 + 2.
  rw [← h', ← h]
  -- rw [← h] at h'
  -- (The line above is a lecture comment. It shows another way: rewrite backwards inside h'.)
  -- `ring` proves the identity.
  ring

section Lecture3Exp

-- From LeanCourse25 Lecture 3, line 4. After `open Real`, `exp` means `Real.exp`.
open Real
-- From LeanCourse25 Lecture 3, line 6. The lecture declares three real numbers.
variable (a b c : ℝ)

-- From LeanCourse25 Lecture 3, lines 89-93.
-- The Mathlib lemma `exp_le_exp` (full name `Real.exp_le_exp`) says: exp x ≤ exp y ↔ x ≤ y.
example (h : exp a ≤ exp b) : a ≤ b := by
  -- The goal a ≤ b has the form of the right side of `exp_le_exp`.
  -- `rw [← exp_le_exp]` replaces it by the left side. Goal now: exp a ≤ exp b.
  rw [← exp_le_exp]
  -- `assumption` finds h.
  assumption
  --apply exp_le_exp.1
  -- (The line above is a lecture comment. `exp_le_exp.1` uses the ↔ from left to right,
  --  and `exp_le_exp.2` uses it from right to left.)
  -- `done` checks that no goal remains.
  done

end Lecture3Exp

/-!
How you use this skill in the toolkit:

- `rw [h]` replaces the left side of h by the right side.
  `rw [← h]` replaces the right side by the left side.
- This also works with an ↔ lemma, as in the second example: the goal a ≤ b has the form of
  the right side of `exp_le_exp`, so `rw [← exp_le_exp]` changes it into the left side.
- Practice it in Drill 8.

### Skill: The predicate IsUnit

From LeanCourse25 Lecture 12, lines 149-152 and 155-159.

What the examples show:
- `IsUnit x` is a predicate: x has an inverse for the multiplication.
- `Rˣ` is the type of the units of the ring R. The units form a group.
-/

-- From LeanCourse25 Lecture 12, lines 149-152.
-- No tactic: x is a unit exactly when some y gives x * y = 1.
-- The Mathlib lemma `isUnit_iff_exists_inv` is a proof of this statement.
/- We have a predicate `IsUnit` stating
whether an element of the ring is a unit. -/
example {R : Type*} [CommRing R] (x : R) :
    IsUnit x ↔ ∃ y, x * y = 1 := isUnit_iff_exists_inv

-- From LeanCourse25 Lecture 12, lines 155-159.
/- We can write `Rˣ` for the units of a ring
(i.e. the elements with a multiplicative inverse). -/
-- The statement: the only units of ℤ are 1 and -1. The Mathlib lemma `Int.units_eq_one_or` proves
-- it.
example (x : ℤˣ) : x = 1 ∨ x = -1 := Int.units_eq_one_or x

-- The statement: the units of a ring form a group. `infer_instance` finds this instance.
example {R : Type*} [Ring R] : Group Rˣ := by infer_instance

/-!
How you use this skill in the toolkit:

Mathlib defines GL(n, R) as the units of the matrix ring:
`Matrix.GeneralLinearGroup n R` is `(Matrix n n R)ˣ`.

Mathlib has three forms of "the matrix A is invertible".
They carry the same information, but each lemma asks for one form.

  Form          | What it says                   | How you get another form
  --------------+--------------------------------+---------------------------------------------
  IsUnit A      | A has an inverse in the ring   | `(Matrix.isUnit_iff_isUnit_det A).mp hA`
                | of matrices.                   | gives `IsUnit A.det`.
  --------------+--------------------------------+---------------------------------------------
  IsUnit A.det  | det A has an inverse. Over ℝ   | `Matrix.invertibleOfIsUnitDet A h` gives
                | this means det A ≠ 0           | `Invertible A`.
                | (`isUnit_iff_ne_zero`).        | `(Matrix.isUnit_iff_isUnit_det A).mpr h`
                |                                | gives `IsUnit A`.
  --------------+--------------------------------+---------------------------------------------
  Invertible A  | An instance: Lean stores a     | `Matrix.isUnit_det_of_invertible A` gives
                | chosen inverse of A.           | `IsUnit A.det`. `isUnit_of_invertible A`
                |                                | gives `IsUnit A`.

Which lemma needs which form:
- `Matrix.mul_nonsing_inv A h` (A * A⁻¹ = 1) and `Matrix.nonsing_inv_mul A h` (A⁻¹ * A = 1)
  need `h : IsUnit A.det`.
- `Matrix.mul_inv_of_invertible A` and `Matrix.inv_mul_of_invertible A` need the instance
  `Invertible A`.
- Some Mathlib lemmas about triangular matrices need the instance too.
  For example, `Matrix.blockTriangular_inv_of_blockTriangular` (node M3) needs the instance
  `Invertible A`.

Caution: In Lean, A⁻¹ exists for every square matrix. If det A is not a unit, Mathlib sets
A⁻¹ = 0 (`Matrix.nonsing_inv_apply_not_isUnit`).
So each cancellation of A with A⁻¹ needs a proof that A is invertible.

Practice it in Drill 9.

### Skill: Add an instance with have

From LeanCourse25 Lecture 12, lines 48-51 and 83-90.

What the examples show:
- `infer_instance` asks Lean to find an instance by type class search.
- When Lean cannot find an instance, `have` can add it to the context.
-/

-- From LeanCourse25 Lecture 12, lines 83-90.
-- Each goal is an instance. `infer_instance` finds it in Mathlib.
/- Lean uses `Ring` and `CommRing` for rings and commutative rings. -/
example : CommRing ℤ := by infer_instance

/- Also important are *semirings*, which are rings without postulating negation. -/
example : CommSemiring ℕ := by infer_instance

/- A field (German: Körper) is a nontrivial commutative ring with inverses. -/
example : Field ℚ := by infer_instance

-- From LeanCourse25 Lecture 12, lines 48-51.
-- `alternatingGroup (Fin n)` is the group of the even permutations of Fin n.
-- `Nat.card` is the number of elements. `Nat.factorial n` is n!.
-- The cardinality of the alternating group with `n` letters is n!/2 (assuming n ≥ 2).
example {n : ℕ} (hn : n ≥ 2) : Nat.card (alternatingGroup (Fin n)) = Nat.factorial n / 2 := by
  -- The lemma `nat_card_alternatingGroup` needs the instance `Nontrivial (Fin n)`:
  -- Fin n has two different elements. Lean cannot find this instance itself, because it needs hn.
  -- `Fin.nontrivial_iff_two_le` is the ↔ statement Nontrivial (Fin n) ↔ 2 ≤ n.
  -- `.mpr` uses it from right to left, so `.mpr hn` is a proof of Nontrivial (Fin n).
  -- `have` adds it to the context. It has no name, so Lean calls it `this`.
  -- The goal does not change.
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  -- `nat_card_alternatingGroup` changes the left side into (Nat.card (Fin n)).factorial / 2.
  -- `Nat.card_fin n` changes Nat.card (Fin n) into n.
  -- Goal now: n.factorial / 2 = n.factorial / 2. `rw` closes it with `rfl`.
  rw [nat_card_alternatingGroup, Nat.card_fin n]

/-!
How you use this skill in the toolkit:

- An *instance* is a fact or a piece of data that Lean finds itself, by *type class search*.
  Type class search is the automatic search that Lean runs for each argument in square brackets.
- For example, `Invertible A` is data: it stores a chosen inverse of A.
  A lemma asks for an instance with square brackets, for example `[Invertible A]`.
- If Lean cannot find the instance, add it to the context with `haveI` (or `have`).
  Use the same form as the line `have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn`
  in the example above (LeanCourse25 Lecture 12, line 50): the keyword, an optional name,
  a colon, the instance type, `:=`, and a proof.
- That line gives no name, so Lean calls the new fact `this`.
- The table in the skill "The predicate IsUnit" names the Mathlib function that makes
  `Invertible A` from `IsUnit A.det`.
- `haveI` is a variant of `have`. It puts the value directly into the proof term.
  In a tactic proof, `have` also makes an instance available, as in the example above.
- Practice the pattern in Drill 10, with an instance for a real number.

### Skill: Transpose and inverse rules

From LeanCourse25 Lecture 13, lines 276-279.

What the example shows:
- `Matrix m n α` is the type of matrices with rows indexed by m, columns indexed by n,
  and entries in α.
- `open scoped Matrix` makes the notation ᵀ available.
- Some rules, such as (Mᵀ)ᵀ = M, are true by definition. `rfl` proves them.
-/

section Lecture13Transpose

-- From LeanCourse25 Lecture 13, line 276.
-- `#check Matrix` shows that `Matrix` takes a row type, a column type and an entry type.
#check Matrix

-- From LeanCourse25 Lecture 13, line 278.
-- `open scoped Matrix` makes the notation ᵀ available.
-- This file already has `open Matrix` at the top, which does this too.
open scoped Matrix
-- From LeanCourse25 Lecture 13, line 279.
-- (adapted: the lecture uses the name M for the entry type from its line 166 and for the matrix;
--  here the entry type is α)
-- The transpose of the transpose of M is M. Both sides are equal by definition,
-- so the term `rfl` proves the goal.
example {m n α : Type*} (M : Matrix m n α) : Mᵀᵀ = M := rfl

end Lecture13Transpose

/-!
How you use this skill in the toolkit:

Most rules are not true by `rfl`. Use the Mathlib lemmas with `rw`.
Lean reads `A * B * C` as `(A * B) * C`.

  Rule               | Mathlib lemma                | It needs
  -------------------+------------------------------+---------------
  (Mᵀ)ᵀ = M          | Matrix.transpose_transpose   | nothing
  (M·N)ᵀ = Nᵀ·Mᵀ     | Matrix.transpose_mul         | nothing
  (L·M)·N = L·(M·N)  | Matrix.mul_assoc             | nothing
  (A·B)⁻¹ = B⁻¹·A⁻¹  | Matrix.mul_inv_rev           | nothing
  (A⁻¹)ᵀ = (Aᵀ)⁻¹    | Matrix.transpose_nonsing_inv | nothing
  A·A⁻¹ = 1          | Matrix.mul_nonsing_inv       | IsUnit A.det
  A⁻¹·A = 1          | Matrix.nonsing_inv_mul       | IsUnit A.det

Practice it in Drill 11.

### Skill: Positivity and products

From LeanCourse25 Lecture 6, lines 167-168, 272-274 and 301-308.

What the examples show:
- `positivity` proves 0 < e or 0 ≤ e from the signs of the parts of e.
- `positivity` can use a hypothesis such as ih : 0 < fac n, because this hypothesis has
  no binder.
-/

-- From LeanCourse25 Lecture 6, lines 167-168.
-- The statement: from 0 < n, 0 ≤ m and 0 < k, the number n * m + k is positive.
-- `positivity` sees: n * m ≥ 0 because n > 0 and m ≥ 0, and k > 0. So the sum is positive.
example (n m k : ℝ) (hn : 0 < n) (hm : 0 ≤ m) (hk : 0 < k) :
    0 < n * m + k  := by positivity

-- From LeanCourse25 Lecture 6, lines 272-274.
-- `fac n` is the factorial n! = 1 * 2 * ... * n. The definition has two lines:
-- fac 0 = 1, and fac (n + 1) = (n + 1) * fac n.
-- In this file, its full name is `Guide03.fac`.
def fac : ℕ → ℕ
  | 0     => 1
  | n + 1 => (n + 1) * fac n

-- From LeanCourse25 Lecture 6, lines 301-308.
-- The statement: fac n is positive for every natural number n.
-- In this file, the full name of the lemma is `Guide03.fac_pos`.
lemma fac_pos (n : ℕ) : 0 < fac n := by
  -- `induction n with` makes the case zero and the case succ.
  induction n with
  -- Case zero. Goal: 0 < fac 0. `simp [fac]` uses fac 0 = 1 and proves 0 < 1.
  | zero => simp [fac]
  -- Case succ. Goal: 0 < fac (n + 1). The hypothesis ih says 0 < fac n.
  | succ n ih =>
    -- simp [fac, ih]
    -- (The line above is a lecture comment. It shows another proof.)
    -- `unfold fac` uses the definition. Goal now: 0 < (n + 1) * fac n.
    unfold fac
    -- `positivity` proves the goal: n + 1 > 0, and the hypothesis ih gives fac n > 0.
    positivity
  -- `done` checks that no goal remains.
  done

/-!
How you use this skill in the toolkit:

- `positivity` also works on a product `∏ i ∈ s, f i`. It looks at the formula of one factor.
- It cannot use a hypothesis with a binder, such as `h : ∀ i, 1 < f i`.
  A *binder* is a part such as `∀ i,` that introduces a new variable.
- The Mathlib documentation of the product part of `positivity` says the same: the tactic
  "can't look for assumptions behind binders". The file is
  `.lake/packages/mathlib/Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`.
- Mathlib has this lemma about a product of positive factors:

    Finset.prod_pos (h0 : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i

- Read it with `#check Finset.prod_pos` before you use it.
- Practice `positivity` on a product in Drill 12.

### Skill: Read a Mathlib statement

From LeanCourse25 Lecture 13, lines 147, 314, 333 and 341-343,
and from LeanCourse25 Lecture 12, lines 137-142.

What the examples show:
- A Mathlib lemma can close a goal directly, when its conclusion is exactly the goal.
- You give the explicit arguments of the lemma, such as hv, or x, y and n.
-/

section Lecture13Eigen

-- From LeanCourse25 Lecture 13, line 147.
-- K is a field, and V is a vector space over K.
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- From LeanCourse25 Lecture 13, line 314.
-- After `open Module`, `End.HasEigenvector` means `Module.End.HasEigenvector`.
open Module

-- From LeanCourse25 Lecture 13, line 333.
-- f is a linear map from V to V. v is a vector, and a is a scalar.
variable {f : V →ₗ[K] V} {v : V} {a : K}

-- From LeanCourse25 Lecture 13, lines 341-343.
-- If `v` is an eigenvector for `a`, then `a` is an eigenvalue.
example (hv : End.HasEigenvector f a v) : End.HasEigenvalue f a :=
  -- Goal: End.HasEigenvalue f a.
  -- The Mathlib lemma `End.hasEigenvalue_of_hasEigenvector` takes hv and gives exactly the goal.
  by exact End.hasEigenvalue_of_hasEigenvector hv

end Lecture13Eigen

-- From LeanCourse25 Lecture 12, lines 137-142.
/- The binomial theorem.
The natural number `Nat.choose n m` is coerced to an element of `R`
using `Nat.cast`. -/
example {R : Type*} [CommRing R] (x y : R) (n : ℕ) : (x + y) ^ n =
    ∑ m ∈ Finset.range (n + 1), x ^ m * y ^ (n - m) * Nat.choose n m := by
  -- `#check add_pow` shows the statement of the Mathlib lemma:
  -- add_pow (x y : R) (n : ℕ) : (x + y) ^ n = ∑ m ∈ range (n + 1), x ^ m * y ^ (n - m) * ↑(n.choose
  -- m)
  -- x, y and n are explicit arguments. `add_pow x y n` is exactly the goal.
  exact add_pow x y n

/-!
How you use this skill in the toolkit:

Use `#check` to read a lemma. A statement has these parts:

  Part                   | Meaning
  -----------------------+---------------------------------------------------------------
  {M : …}                | An implicit argument. Lean finds it from the other arguments.
  (hM : …)               | An explicit argument. You give it.
  […]                    | An instance. Lean finds it by type class search.
  after the first : that | The conclusion.
  is outside all         |
  brackets               |

An example from Mathlib: the statement part of line 181 in
`Mathlib/LinearAlgebra/Matrix/PosDef.lean`. The proof starts after `:=`.

    theorem transpose {M : Matrix n n R'} (hM : M.PosDef) : Mᵀ.PosDef

- This lemma is in the namespace `Matrix.PosDef`, so its full name is `Matrix.PosDef.transpose`.
- *Dot notation* is a short form: if `hS : S.PosDef`, then `hS.transpose` means
  `Matrix.PosDef.transpose hS`.

Positive definite matrices: `S.PosDef` has two parts.
- `S.IsHermitian` says Sᴴ = S. Here Sᴴ is the conjugate transpose.
  Over ℝ, Sᴴ = Sᵀ (`Matrix.conjTranspose_eq_transpose_of_trivial`), so S is symmetric.
- For every vector x ≠ 0, the number xᴴ·S·x is positive.
  Mathlib writes x as a finitely supported function (type `n →₀ ℝ`):
  a function that is 0 at all but finitely many points.
  Do not unfold this part by hand. Use Mathlib lemmas.

Mathlib states many facts with ᴴ, because the facts are also true over ℂ.
Part C, in the subsection "The Mathlib nodes M1-M7", lists the M5 lemmas for this project.
Practice it in Drill 13.
-/

/-!
## Part B: Drills

The drills are practice, not project nodes.
Replace each `sorry` by your own proof. Use the steps in "What to try".
Open Part E only after you tried.
Do not copy drill code into a project file.

### Drill 1: Matrix entries as sums

Skill: "Sums over a finite type". This drill trains `Matrix.mul_apply`:
an entry of a product is a sum over the middle index.

What to try:
1. Calculate the `#eval` result by hand: row 0 of the first matrix times column 2 of the second.
   Compare with Lean.
2. Use `rw [Matrix.mul_apply]` and read the new goal.
3. Find the Mathlib lemma that writes a sum over `Fin 3` as three terms (`Fin.sum_univ_three`).
-/

-- Explore first: Lean calculates the (0, 2) entry of a product of two integer matrices.
#eval (!![(1 : ℤ), 2, 3; 4, 5, 6; 7, 8, 9] * !![(1 : ℤ), 0, 2; 3, 1, 1; 2, 2, 0]) 0 2

example (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * B) 0 2 = A 0 0 * B 0 2 + A 0 1 * B 1 2 + A 0 2 * B 2 2 := by
  sorry

/-!
### Drill 2: Reduce a sum to one term

Skill: "Lemmas about sums". This drill trains `Fintype.sum_eq_single`:
a sum with only one nonzero term equals that term.

What to try:
1. Read `#check Fintype.sum_eq_single`. Which term stays?
2. Use `rw [Fintype.sum_eq_single (2 : Fin 4)]`. Lean now shows two goals.
3. Close the main goal with `simp`. In the side goal, use `intro i hi` and the lemma `if_neg`.
-/

example (f : Fin 4 → ℝ) : ∑ i : Fin 4, (if i = 2 then f i else 0) = f 2 := by
  sorry

/-!
### Drill 3: Use a for-all hypothesis

Skill: "Definitions that are for-all statements". This drill trains how to use a hypothesis
whose definition is a for-all statement with strict implicit arguments ⦃a b⦄,
as in `BlockTriangular`.

Mathlib defines `Monotone` in `.lake/packages/mathlib/Mathlib/Order/Monotone/Defs.lean`,
lines 62-63:

    def Monotone (f : α → β) : Prop :=
      ∀ ⦃a b⦄, a ≤ b → f a ≤ f b

So `Monotone f` means: for all a and b, if a ≤ b, then f a ≤ f b.
The arguments a and b are strict implicit, as in `BlockTriangular`.

What to try:
1. Unfold the definition with `rw [Monotone] at hf`, and read hf in the Infoview.
2. Use `apply hf`. Which goal stays?
-/

example (f : ℝ → ℝ) (hf : Monotone f) (x : ℝ) : f x ≤ f (x + 1) := by
  sorry

/-!
### Drill 4: The order dual

Skill: "Definitions that are for-all statements". This drill trains the reversed order
that Mathlib uses for lower triangular matrices.

What to try:
1. Read `#check OrderDual.toDual_lt_toDual`.
2. Rewrite h with this lemma. Then close the goal with `exact`.
-/

example (a b : ℝ) (h : OrderDual.toDual a < OrderDual.toDual b) : b < a := by
  sorry

/-!
### Drill 5: Two cases from not equal

Skill: "Case split on an or statement". This drill trains the case split of a ≠ b
into a < b or b < a with `lt_or_gt_of_ne` and `rcases`.

What to try:
1. Use `rcases lt_or_gt_of_ne hx with h | h`.
2. In each case, find a Mathlib lemma for the sign of a product
   (`mul_pos`, `mul_pos_of_neg_of_neg`).
-/

example (x : ℝ) (hx : x ≠ 0) : 0 < x * x := by
  sorry

/-!
### Drill 6: Absolute value with a hypothesis

Skill: "Rewrite step by step". This drill trains an absolute-value lemma that needs
a hypothesis as an argument (`abs_of_nonpos`). There is no case split here.

What to try:
1. Read `#check abs_of_nonpos`. Which hypothesis does it need?
2. Prove this hypothesis for the number 1 - x with `have h : 1 - x ≤ 0 := by linarith`.
3. Rewrite with `abs_of_nonpos h`. Then close the goal with `ring`.
-/

example (x : ℝ) (hx : 1 ≤ x) : |1 - x| = x - 1 := by
  sorry

/-!
### Drill 7: Split an if-then-else

Skill: "Case split on a statement or an if". This drill trains `split_ifs` on an expression
that is defined by cases.

What to try:
1. Use `split_ifs with h` and read the two goals.
2. Close the first goal with `norm_num`. In the second goal, use `push_neg at h` and then
   `linarith`.
-/

example (x : ℝ) : 1 ≤ (if x < 2 then 2 else x) := by
  sorry

/-!
### Drill 8: Rewrite backwards

Skill: "Rewrite backwards". This drill trains `rw [← h]` when the goal contains only the
right side of h.

What to try:
1. Try `rw [h]` first, and read the error message.
2. Use `rw [← h]`, and then `ring`.
-/

example (x y : ℝ) (h : x ^ 2 + 1 = y) : y * 2 = 2 * x ^ 2 + 2 := by
  sorry

/-!
### Drill 9: IsUnit of a nonzero real

Skill: "The predicate IsUnit". This drill trains the link between `IsUnit` and `≠ 0`
in a field.

What to try:
1. Read `#check isUnit_iff_ne_zero`.
2. Rewrite the goal with this lemma. Then use hx.
-/

example (x : ℝ) (hx : x ≠ 0) : IsUnit x := by
  sorry

/-!
### Drill 10: Add an instance with haveI

Skill: "Add an instance with have". This drill trains how to add an instance with `haveI`,
and then use a lemma that needs the instance. The instance here is for a real number,
not for a matrix.

What to try:
1. Read `#check invertibleOfNonzero`. It makes the instance `Invertible a` from a proof of
   `a ≠ 0`.
2. Add the instance `Invertible x` with `haveI`. Use the same form as the
   `have : Nontrivial (Fin n)` line in the skill "Add an instance with have".
3. Use `rw [← invOf_eq_inv x]` and then `exact invOf_mul_self x`.
   Both lemmas need the instance.
-/

example (x : ℝ) (hx : x ≠ 0) : x⁻¹ * x = 1 := by
  sorry

/-!
### Drill 11: Transpose of a product

Skill: "Transpose and inverse rules". This drill trains `Matrix.transpose_mul` and
`Matrix.mul_assoc`.

What to try:
1. Read `A * B * C` as `(A * B) * C`. Rewrite with `Matrix.transpose_mul` two times.
2. Compare the brackets on the two sides. Then rewrite with `Matrix.mul_assoc`.
-/

example (A B C : Matrix (Fin 3) (Fin 3) ℝ) : (A * B * C)ᵀ = Cᵀ * Bᵀ * Aᵀ := by
  sorry

/-!
### Drill 12: Positivity on a product with a formula

Skill: "Positivity and products". This drill trains `positivity` on a product
whose factors have an explicit formula.

What to try:
1. Read the formula of one factor, `(i : ℝ) ^ 2 + 1`. Find on paper why it is positive for
   every natural number i.
2. Use `positivity`, and read the Infoview.
3. Read the remark on binders in the skill "Positivity and products". Then write a comment:
   why can `positivity` read this formula, but not a hypothesis that starts with `∀ i,`?
-/

-- Explore first: Lean calculates (0 + 1) * (1 + 1) * (4 + 1) * (9 + 1).
#eval ∏ i ∈ Finset.range 4, (i ^ 2 + 1)

example (n : ℕ) : 0 < ∏ i ∈ Finset.range n, ((i : ℝ) ^ 2 + 1) := by
  sorry

/-!
### Drill 13: Read positive definite statements

Skill: "Read a Mathlib statement". This drill trains how to read and apply Mathlib lemmas
about `PosDef` with dot notation.

What to try:
1. Read `#check Matrix.PosDef.isHermitian`, `#check Matrix.PosDef.transpose` and
   `#check Matrix.PosDef.one`. Find the hypotheses and the conclusion of each lemma.
2. Use `constructor` to split each ∧. Use dot notation such as `hS.isHermitian`.
-/

example (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    S.IsHermitian ∧ Sᵀ.PosDef ∧ (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  sorry

/-!
## Part C: Your project nodes

This part gives the mathematics and the blueprint hints only.
It names Mathlib lemmas from the blueprint, but it contains no Lean statement or proof.
You write every Lean statement and every proof yourself.
Read this part one node at a time, when you start that node.

A suggested order is T1, T3, T2, T5, T6, G2, G1, H1, and then T4 (T4 is optional).

Where you write the toolkit nodes:
- Write them in your own project file in the folder `LeanCourse26/Projects/Iwasawa`,
  for example `Toolkit.lean`. You create this file and you choose its name.
- T4, T5 and H1 also use your definitions D1, D2 and D3 (see the notation and the list below).
  Write these nodes below these definitions, in the same file or in a file that imports them.
- Do not write project code in `Playground.lean` or in this guide.

Notation in this part:
- A_ij (also written Aᵢⱼ) is the entry of A in row i and column j.
  x·y is the matrix product, and I is the identity matrix.
- The mathematics counts rows and columns from 1 to n. Lean counts from 0 to n − 1.
  So T_11 is `T 0 0` in Lean, and z_nn is the entry at the index n − 1.
  Your D2 decides how Lean names this last index.
  Do not write `z n n`: Lean rejects it, because n is a natural number and not an element
  of Fin n.
- diagonal(v₁, …, vₙ) is the diagonal matrix with v₁, …, vₙ on the diagonal (node M4).
- Uₙ is the set of upper triangular matrices with all diagonal entries equal to 1 (node D1).
- Yₙ is the set of diagonal matrices with positive diagonal entries and last entry 1 (node D2).
- hⁿ is the set of the products x·y with x ∈ Uₙ and y ∈ Yₙ (node D3).
- O(n) is the set of matrices k with k·kᵀ = I (node M2).
- GL(n, ℝ) is the group of invertible real n × n matrices (node M1).

Other nodes that the notes in this part name (you do not write them now):
- D2, last index: either use Fin (m + 1) with the index Fin.last m, or assume [NeZero n] and use
  the index ⊤ : Fin n. Fin.last does not work for Fin n.
- D3, option A (Goldfeld's form): z ∈ hⁿ means that there are x ∈ Uₙ and y ∈ Yₙ with z = x·y.
- D3, option B: z ∈ hⁿ means that z is upper triangular, z_ii > 0 for all i, and z_nn = 1.
  The blueprint says that option B is easier to use in proofs.
- U1: an orthogonal upper triangular matrix with a positive diagonal is I.
- U2: for z, z′ ∈ hⁿ, the matrix z′⁻¹·z is upper triangular, has a positive diagonal and has
  last entry 1.
- F1: every invertible h is L·m, with L lower triangular and invertible, and m ∈ O(n).
- F2: every invertible g is T·k₀, with T upper triangular and invertible, and k₀ ∈ O(n).
  F2 applies F1 to (gᵀ)⁻¹.
- F4: if g = x·a·k and c := a_nn, then g = (x·y)·k·(c·I) with y := a/c ∈ Yₙ.

How to use the hints:
1. Try the node without hints first.
2. If you are stuck, read Hint 1 only. Then try again.
3. Read Hint 2 only after a second try. Each Hint 2 is in the block
   "Hint 2 for each node" at the end of Part C. The blueprint page also shows the hints
   one at a time.
4. If you are still stuck, send the file name and the line to Claude, and ask for one hint.

### The Mathlib nodes M1-M7 (copied from the blueprint)

The hints below name these nodes. Read each name with `#check` before you use it.

- M1, GL(n, ℝ): `Matrix.GeneralLinearGroup`, `Matrix.GeneralLinearGroup.ext_iff`,
  `Units.isUnit`, `Matrix.GeneralLinearGroup.coe_mul`, `Matrix.GeneralLinearGroup.coe_one`,
  `Matrix.GeneralLinearGroup.coe_inv`, `Matrix.GeneralLinearGroup.mkOfDetNeZero`.
  Note on M1: an element g of GL is a unit. Its matrix is the *coercion* of g, an automatic
  change of type that the Infoview shows as ↑g. `coe_mul`, `coe_one` and `coe_inv` move the
  coercion through products, the identity and inverses.
  `mkOfDetNeZero` makes an element of GL from a matrix with det ≠ 0.
- M2, O(n) = { k : k·kᵀ = I }: `Matrix.orthogonalGroup`, `Matrix.mem_orthogonalGroup_iff`,
  `Matrix.mem_orthogonalGroup_iff'`. O(n) is a submonoid, so `mul_mem` gives products.
- M3, triangular matrices: `Matrix.IsUpperTriangular`, `Matrix.IsLowerTriangular`,
  `Matrix.BlockTriangular.mul`, `Matrix.blockTriangular_inv_of_blockTriangular`,
  `Matrix.BlockTriangular.transpose`, `Matrix.det_of_isUpperTriangular`,
  `Matrix.blockTriangular_diagonal`.
- M4, diagonal matrices: `Matrix.diagonal`, `Matrix.diagonal_mul_diagonal`,
  `Matrix.diagonal_transpose`, `Matrix.inv_diagonal`, `Matrix.det_diagonal`,
  `Matrix.mul_diagonal`, `Matrix.diagonal_mul`, `Matrix.isDiag_iff_diagonal_diag`,
  `Matrix.scalar`, `Matrix.smul_mul`, `Matrix.mul_smul`,
  `Matrix.GeneralLinearGroup.center_eq_range_scalar`.
  Note on M4: `Matrix.inv_diagonal` gives (diagonal v)⁻¹ = diagonal v⁻¹ʳ. Here v⁻¹ʳ is
  Ring.inverse of the whole function v. It is not the entrywise inverse, and it is hard to
  calculate with. To show that diagonal(1/v₁, …, 1/vₙ) is the inverse, show
  diagonal(v)·diagonal(1/v) = I and use `Matrix.inv_eq_right_inv` (M7).
- M5, positive definite matrices: `Matrix.PosDef`, `Matrix.PosDef.mul_conjTranspose_self`,
  `Matrix.PosDef.inv`, `Matrix.PosDef.diag_pos`, `Matrix.IsUnit.posDef_star_right_conjugate_iff`,
  `Matrix.vecMul_injective_of_isUnit`, `Matrix.conjTranspose_eq_transpose_of_trivial`,
  `Matrix.star_eq_conjTranspose`. Note on M5: over ℝ, Aᴴ = Aᵀ.
- M6, the LDL decomposition: the nodes of this guide do not use it.
- M7, inverse and transpose rules: `Matrix.mul_apply`, `Matrix.transpose_mul`,
  `Matrix.transpose_nonsing_inv`, `Matrix.mul_inv_rev`, `Matrix.mul_nonsing_inv`,
  `Matrix.nonsing_inv_mul`, `Matrix.inv_eq_right_inv`, `Matrix.nonsing_inv_apply_not_isUnit`,
  `Matrix.isUnit_iff_isUnit_det`, `Matrix.invertibleOfIsUnitDet`, `isUnit_of_invertible`,
  `Matrix.isUnit_nonsing_inv_iff`, `Matrix.isUnit_transpose`, `Real.sqrt`, `Real.sq_sqrt`,
  `Real.sqrt_pos`. The note on M7 is the table in the skill "The predicate IsUnit" in Part A.
  The blueprint adds: choose one form of "invertible" for your own statements, and prove the
  conversions once.

### T1: Products of upper triangular matrices

Target in words: The product of two upper triangular matrices is upper triangular.
Its diagonal is the product of the diagonals.

Statement: If A and B are upper triangular, then AB is upper triangular and
(AB)_ii = A_ii·B_ii.

Plan in mathematics:
1. The first part is in Mathlib (BlockTriangular.mul).
2. (AB)_ii = Σ_k A_ik B_ki.
3. For k < i, A_ik = 0. For k > i, B_ki = 0. Only the term k = i stays.

Hint 1: Rewrite the (i, i) entry as a finite sum (`Matrix.mul_apply`). Then use a Mathlib lemma
that reduces a sum to a single term.

Hint 2: see "Hint 2 for each node" at the end of Part C. Read it only after a second try.

Skills you need: "Sums over a finite type"; "Lemmas about sums"; "Definitions that are for-all
statements"; "Case split on an or statement".

Where you write it: your toolkit file, for example `Toolkit.lean`
in `LeanCourse26/Projects/Iwasawa`.

### T2: Inverses of upper triangular matrices

Target in words: An invertible upper triangular matrix has an upper triangular inverse.
The diagonal of the inverse is the inverse of the diagonal.

Statement: If A is upper triangular and invertible, then A⁻¹ is upper triangular, A_ii ≠ 0,
and (A⁻¹)_ii = 1/A_ii.

Plan in mathematics:
1. Upper triangular: Mathlib (blockTriangular_inv_of_blockTriangular).
2. A·A⁻¹ = I. Take the (i, i) entry and use T1: A_ii·(A⁻¹)_ii = 1.
3. So A_ii ≠ 0 and (A⁻¹)_ii = 1/A_ii.

Hint 1: Apply T1 to the pair A, A⁻¹. Compare the diagonal of A·A⁻¹ with the diagonal of I.
Watch the forms of ‘invertible’ (note on M7, in the skill "The predicate IsUnit"): the Mathlib
lemma for the triangular inverse needs an instance `Invertible A`, and `Matrix.mul_nonsing_inv`
needs `IsUnit A.det`.

Hint 2: see "Hint 2 for each node" at the end of Part C. Read it only after a second try.

Skills you need: "Rewrite step by step"; "The predicate IsUnit"; "Add an instance with have";
your T1.

Where you write it: your toolkit file, below your T1.

### T3: Transpose, and upper meets lower

Target in words: The transpose turns upper triangular into lower triangular, and lower triangular
into upper triangular. A matrix that is upper and lower triangular is diagonal.

Statement: If A is upper triangular, then Aᵀ is lower triangular. If A is lower triangular, then
Aᵀ is upper triangular. If A is upper and lower triangular, then A_ij = 0 for all i ≠ j.

Plan in mathematics:
1. (Aᵀ)_ij = A_ji. So the conditions j < i and i < j change places.
2. For i ≠ j, either j < i or i < j.
3. If j < i, A_ij = 0 because A is upper triangular. If i < j, A_ij = 0 because A is lower
   triangular.

Note (from the blueprint): Mathlib gives both transpose parts with
`Matrix.BlockTriangular.transpose`. For a lower triangular A, the result uses the order
toDual ∘ toDual. This is the order of IsUpperTriangular by definition, and Lean accepts it
(Mathlib does the same in `Matrix.det_of_isLowerTriangular`). U1 needs the first part.
F2 needs the second part.

Goldfeld: p. 12.

Hint 1: Case split i ≠ j into j < i or i < j (`lt_or_gt_of_ne`).

Hint 2: see "Hint 2 for each node" at the end of Part C. Read it only after a second try.

Skills you need: "Definitions that are for-all statements"; "Case split on an or statement".

Where you write it: your toolkit file, for example `Toolkit.lean`
in `LeanCourse26/Projects/Iwasawa`.

### T4: Upper unipotent matrices form a group (optional)

Target in words: Products and inverses of upper unipotent matrices are upper unipotent.
Every such matrix has determinant 1.

Statement: If x, x′ ∈ Uₙ, then det x = 1, x·x′ ∈ Uₙ and x⁻¹ ∈ Uₙ. Also I ∈ Uₙ.

Plan in mathematics:
1. det x is the product of the diagonal entries, so det x = 1. In particular x is invertible.
2. Upper triangular: T1 and T2.
3. Diagonal: 1·1 = 1 and 1/1 = 1.

Note (from the blueprint): No later node uses T4. Do it after the core, or when you want Uₙ as
a subgroup.

Hint 1: Prove det x = 1 first with `Matrix.det_of_isUpperTriangular`. Then det x is a unit.
Convert this fact into the form of invertibility that your T2 uses (note on M7, in the skill
"The predicate IsUnit").

Hint 2: see "Hint 2 for each node" at the end of Part C. Read it only after a second try.

Skills you need: "The predicate IsUnit"; "Positivity and products" (the remark on binders);
your T1 and T2.

Where you write it: your toolkit file, below your D1, T1 and T2.

### T5: Split an upper triangular matrix

Target in words: Every upper triangular matrix with nonzero diagonal is
(upper unipotent)·(its own diagonal).

Statement: If T is upper triangular and T_ii ≠ 0 for all i, put t := diagonal(T₁₁, …, Tₙₙ) and
x := T·diagonal(1/T₁₁, …, 1/Tₙₙ). Then x ∈ Uₙ and T = x·t.

Plan in mathematics:
1. Right multiplication by diagonal(1/T_jj) divides column j by T_jj: x_ij = T_ij/T_jj.
2. So x is upper triangular and x_ii = 1.
3. x·t = T·(diagonal(1/T_ii)·diagonal(T_ii)) = T·I = T.

Goldfeld: end of the proof of Prop. 1.2.6, p. 12.

Hint 1: Do not use the matrix inverse t⁻¹ here: `Matrix.inv_diagonal` gives Ring.inverse of the
whole entry function, and that form is hard to calculate with (note on M4, list above). Write the
diagonal with the entries 1/T_ii yourself. M4 has a lemma for the entries of A·diagonal(v).

Hint 2: see "Hint 2 for each node" at the end of Part C. Read it only after a second try.

Skills you need: "Sums over a finite type"; "Rewrite step by step"; "Transpose and inverse rules"
(for `Matrix.mul_assoc`); node M4 (list above).

Where you write it: your toolkit file, below your D1.

### T6: Sign matrices

Target in words: A diagonal matrix with entries ±1 is orthogonal and is its own inverse.
It turns any nonzero diagonal into a positive one.

Statement: For t = diagonal(t₁, …, tₙ) with all t_i ≠ 0, put ε := diagonal(sign t_i) and
a := diagonal(|t_i|). Then ε ∈ O(n), ε·ε = I and t = a·ε.

Plan in mathematics:
1. sign(t_i)² = 1, so ε·εᵀ = ε·ε = I.
2. |t_i|·sign(t_i) = t_i, so a·ε = t.

Hint 1: Define the sign entries with if-then-else (if t_i < 0 then −1 else 1). This is easier
than Mathlib’s `SignType.sign`.

Hint 2: see "Hint 2 for each node" at the end of Part C. Read it only after a second try.

Skills you need: "Case split on a statement or an if"; "Rewrite step by step" (the list of
absolute-value lemmas); node M2 (list above).

Where you write it: your toolkit file, for example `Toolkit.lean`
in `LeanCourse26/Projects/Iwasawa`.

### G1: Gram matrices are positive definite

Target in words: For an invertible h, the matrix h·hᵀ is positive definite.

Statement: If h is invertible, then S := h·hᵀ is positive definite.

Plan in mathematics:
1. Sᵀ = (h·hᵀ)ᵀ = (hᵀ)ᵀ·hᵀ = h·hᵀ = S. So S is symmetric.
2. vᵀ(h·hᵀ)v = |hᵀv|² ≥ 0.
3. It is 0 only when hᵀv = 0, so only when v = 0, because h is invertible.

Here |w| is the length of the vector w.

Goldfeld: p. 11.

Hint 1: Mathlib states this fact for h·hᴴ, with the conjugate transpose. Find the lemma in the M5
list and read which extra hypothesis it needs. Over ℝ, hᴴ equals hᵀ (note on M5, list above).

Hint 2: see "Hint 2 for each node" at the end of Part C. Read it only after a second try.

Skills you need: "The predicate IsUnit"; "Transpose and inverse rules";
"Read a Mathlib statement".

Where you write it: your toolkit file, for example `Toolkit.lean`
in `LeanCourse26/Projects/Iwasawa`.

### G2: The orthogonal correction

Target in words: If T·Tᵀ = g·gᵀ for an invertible T, then T⁻¹·g is orthogonal.
This is why k is orthogonal.

Statement: T invertible and T·Tᵀ = g·gᵀ ⟹ k := T⁻¹·g ∈ O(n).

Plan in mathematics:
1. k·kᵀ = T⁻¹·g·gᵀ·(T⁻¹)ᵀ.
2. Replace g·gᵀ by T·Tᵀ and (T⁻¹)ᵀ by (Tᵀ)⁻¹.
3. T⁻¹·T·Tᵀ·(Tᵀ)⁻¹ = I.

Goldfeld: p. 12.

Hint 1: Unfold membership in O(n) with a lemma from M2. Then compute (T⁻¹·g)ᵀ on paper first.
The M7 list has the rules for the transpose of a product and of an inverse.

Hint 2: see "Hint 2 for each node" at the end of Part C. Read it only after a second try.

Skills you need: "Rewrite backwards"; "The predicate IsUnit"; "Transpose and inverse rules";
node M2 (list above).

Where you write it: your toolkit file, for example `Toolkit.lean`
in `LeanCourse26/Projects/Iwasawa`.

### H1: Basic facts about points of hⁿ

Target in words: A matrix is in hⁿ exactly when it is upper triangular, has a positive diagonal
and has bottom-right entry 1. Every such matrix has a positive determinant, so it is invertible.

Statement: (There are x ∈ Uₙ and y ∈ Yₙ with z = x·y) ⟺ (z is upper triangular, z_ii > 0 for
all i, and z_nn = 1). For every such z, det z = z_11⋯z_nn > 0. So z is invertible and gives an
element of GL(n, ℝ).

Plan in mathematics:
1. (⟹) Write z = x·y. A diagonal matrix is upper triangular (M3). So z is upper triangular,
   and z_ii = x_ii·y_ii = y_ii (T1).
2. (⟸) Put y := diagonal(z_11, …, z_nn). Then y ∈ Yₙ, and T5 gives x ∈ Uₙ with z = x·y.
3. det z is the product of the diagonal entries (M3). A product of positive numbers is positive.
   So det z ≠ 0.

Your choice in D3 decides which description is the definition and which one is a lemma.

Note (from the blueprint): Both choices in D3 need the direction (⟹): U2 needs it for option A,
and F4 needs it for option B. The direction (⟸) shows that your definition agrees with
Goldfeld’s.

Mathlib names (from the blueprint): `Matrix.det_of_isUpperTriangular`, `Finset.prod_pos`,
`Matrix.blockTriangular_diagonal`, `Matrix.isUnit_iff_isUnit_det`,
`Matrix.GeneralLinearGroup.mkOfDetNeZero`.

Goldfeld: Def. 1.2.3 and Example 1.2.4, p. 10.

Hint 1: Split H1 into three lemmas: one for each direction of ⟺, and one for det z > 0. For the
determinant, M3 has the determinant of a triangular matrix. Then you need that a finite product
of positive numbers is positive.

Hint 2: see "Hint 2 for each node" at the end of Part C. Read it only after a second try.

Skills you need: "Definitions that are for-all statements"; "The predicate IsUnit";
"Positivity and products"; your T1 and T5.

Where you write it: your toolkit file, below your D1, D2, D3, T1 and T5.
-/

/-!
### Hint 2 for each node: read only after a second try

Read the Hint 2 of a node only when Hint 1 did not help you after a second try.
Do not read the Hint 2 of a node that you did not start yet.

#### T1, Hint 2

That lemma is `Fintype.sum_eq_single`. Its one side goal says: for k ≠ i the term is 0.
(`Finset.sum_eq_single` gives two side goals.) Split k ≠ i into k < i or i < k
(`lt_or_gt_of_ne`).

#### T2, Hint 2

From a·b = 1 in ℝ you get b = a⁻¹ with `eq_inv_of_mul_eq_one_right`, and a ≠ 0 with
`left_ne_zero_of_mul_eq_one`.

#### T3, Hint 2

`IsLowerTriangular` uses the order dual. The hypothesis toDual j < toDual i means i < j:
`OrderDual.toDual_lt_toDual` rewrites it.

#### T4, Hint 2

After that rewrite, the goal is a product of the diagonal entries. Mathlib has a lemma
for a product whose factors are all 1 (`Finset.prod_eq_one`). The `rw` tactic cannot change the
factors under the ∏ binder.

#### T5, Hint 2

For x·t = T, regroup the product so that the two diagonals stand next to each other.
M4 has a lemma for the product of two diagonals. Each entry of that product is
(1/T_ii)·T_ii = 1, because T_ii ≠ 0.

#### T6, Hint 2

|t_i| is −t_i when t_i < 0 (`abs_of_neg`) and t_i otherwise (`abs_of_nonneg`).
`split_ifs` gives the two cases.

#### G1, Hint 2

The extra hypothesis says that the map v ↦ vᵀ·h is injective. Why is this true when h is
invertible? The M5 list has a lemma for it. Decide yourself how G1 says that h is invertible:
F1 uses G1, and F2 applies F1 to (gᵀ)⁻¹.

#### G2, Hint 2

The goal is now a product of four matrices. Which two neighbors form g·gᵀ, and which
hypothesis tells you about them? After you use it, which neighbors cancel? Check what each
cancellation lemma in M7 needs to know about T.

#### H1, Hint 2

To turn z into an element of GL(n, ℝ), the M1 list has a constructor that takes a proof
of det z ≠ 0.
-/

/-!
## Part D: Common errors

Message in Lean          | What it means                    | What to do
-------------------------+----------------------------------+---------------------------------------
Unknown identifier       | Lean does not know this name.    | Write the full name, for example
`sum_eq_single`          | Many Mathlib names start with a  | `Fintype.sum_eq_single`. Test a name
                         | namespace.                       | with `#check`.
-------------------------+----------------------------------+---------------------------------------
Tactic `rewrite` failed: | The left side of the equation is | Read the goal in the Infoview. Maybe
Did not find an          | not in the goal.                 | you need `rw [← h]`, or `rw [h] at h2`
occurrence of the        |                                  | for a hypothesis.
pattern                  |                                  |
-------------------------+----------------------------------+---------------------------------------
unsolved goals           | A goal is still open at the end, | Add one bullet `·` for each open goal,
                         | for example the side goal from   | and prove each goal.
                         | `rw [Fintype.sum_eq_single a]`.  |
-------------------------+----------------------------------+---------------------------------------
No goals to be solved    | You wrote a tactic after the     | Delete the extra line.
                         | proof was complete. `rw` closes  |
                         | a goal of the form `x = x`       |
                         | itself.                          |
-------------------------+----------------------------------+---------------------------------------
failed to synthesize     | A lemma needs an instance, and   | Add the instance with `haveI`, in the
Invertible A             | Lean cannot find it.             | same form as the line `have :
                         |                                  | Nontrivial (Fin n) := ...` in the
                         |                                  | skill "Add an instance with have"
                         |                                  | (LeanCourse25 Lecture 12, line 50).
                         |                                  | The table in the skill "The predicate
                         |                                  | IsUnit" names the function that makes
                         |                                  | the instance.
-------------------------+----------------------------------+---------------------------------------
linarith failed to find  | `linarith` cannot prove the goal | Check the case hypothesis. Use `rw
a contradiction          | from the hypotheses in the       | [not_lt] at h` to turn `¬x < 2` into
                         | context.                         | `2 ≤ x`. Give extra facts, as in
                         |                                  | `linarith [abs_nonneg x]`.
-------------------------+----------------------------------+---------------------------------------
Application type         | You gave a lemma an argument of  | Compare the type of your hypothesis
mismatch                 | the wrong type, for example      | with the type that `#check
                         | `abs_of_nonneg h` with `h : x <  | abs_of_nonneg` shows.
                         | 0`.                              |
-------------------------+----------------------------------+---------------------------------------
Invalid field            | Dot notation, such as            | Check the spelling. Check the full
`isHermitan`             | `hS.isHermitan`, found no lemma  | name with `#check
                         | with this name in the namespace. | Matrix.PosDef.isHermitian`.
-/

/-!
## Part E: Solutions of the drills

Open only after you tried.

The solutions are AI-written practice code. Do not copy them into a project file.
-/

-- Drill 1. The `#eval` in Part B shows 4, because 1 * 2 + 2 * 1 + 3 * 0 = 4.
example (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * B) 0 2 = A 0 0 * B 0 2 + A 0 1 * B 1 2 + A 0 2 * B 2 2 := by
  -- `Matrix.mul_apply` turns the entry into ∑ j, A 0 j * B j 2.
  -- `Fin.sum_univ_three` writes this sum as three terms.
  -- Then both sides are the same, so `rw` closes the goal with `rfl`.
  rw [Matrix.mul_apply, Fin.sum_univ_three]

-- Drill 2.
example (f : Fin 4 → ℝ) : ∑ i : Fin 4, (if i = 2 then f i else 0) = f 2 := by
  -- Main goal after the rewrite: (if 2 = 2 then f 2 else 0) = f 2.
  -- Side goal: every term with i ≠ 2 is 0.
  rw [Fintype.sum_eq_single (2 : Fin 4)]
  -- `simp` knows that 2 = 2 is true.
  · simp
  -- `simp [hi]` uses hi : i ≠ 2. So it replaces the `if` by its `else` part 0.
  -- (The older lemma name if_neg is deprecated in Mathlib v4.35.)
  · intro i hi
    simp [hi]

-- Drill 3.
example (f : ℝ → ℝ) (hf : Monotone f) (x : ℝ) : f x ≤ f (x + 1) := by
  -- hf now says: ∀ ⦃a b⦄, a ≤ b → f a ≤ f b.
  rw [Monotone] at hf
  -- `apply hf` matches f a ≤ f b with the goal. Lean fills in a := x and b := x + 1.
  -- Goal now: x ≤ x + 1.
  apply hf
  -- The goal is linear, so `linarith` proves it.
  linarith

-- Drill 4.
example (a b : ℝ) (h : OrderDual.toDual a < OrderDual.toDual b) : b < a := by
  -- In the order dual ℝᵒᵈ, the order is reversed. The lemma says: toDual a < toDual b ↔ b < a.
  -- So the rewrite changes h into b < a.
  rw [OrderDual.toDual_lt_toDual] at h
  exact h

-- Drill 5.
example (x : ℝ) (hx : x ≠ 0) : 0 < x * x := by
  -- `lt_or_gt_of_ne hx` gives x < 0 ∨ 0 < x.
  rcases lt_or_gt_of_ne hx with h | h
  -- Two negative factors give a positive product.
  · exact mul_pos_of_neg_of_neg h h
  -- Two positive factors give a positive product.
  · exact mul_pos h h

-- Drill 6.
example (x : ℝ) (hx : 1 ≤ x) : |1 - x| = x - 1 := by
  -- `abs_of_nonpos` needs a proof that the number inside |·| is at most 0.
  -- `linarith` gets 1 - x ≤ 0 from hx : 1 ≤ x.
  have h : 1 - x ≤ 0 := by linarith
  -- |1 - x| becomes -(1 - x). Goal now: -(1 - x) = x - 1.
  rw [abs_of_nonpos h]
  -- `ring` proves the identity.
  ring

-- Drill 7.
example (x : ℝ) : 1 ≤ (if x < 2 then 2 else x) := by
  -- Goal 1 (h : x < 2): 1 ≤ 2. Goal 2 (h : ¬x < 2): 1 ≤ x.
  split_ifs with h
  · norm_num
  -- `rw [not_lt] at h` turns ¬x < 2 into 2 ≤ x. Then `linarith` gets 1 ≤ x.
  -- (Mathlib v4.35 marks the older tactic push_neg as deprecated.)
  · rw [not_lt] at h
    linarith

-- Drill 8.
example (x y : ℝ) (h : x ^ 2 + 1 = y) : y * 2 = 2 * x ^ 2 + 2 := by
  -- The goal contains y, the right side of h. `rw [← h]` replaces y by x ^ 2 + 1.
  rw [← h]
  -- `ring` proves (x ^ 2 + 1) * 2 = 2 * x ^ 2 + 2.
  ring

-- Drill 9.
example (x : ℝ) (hx : x ≠ 0) : IsUnit x := by
  -- In a field such as ℝ, an element is a unit exactly when it is not 0.
  -- Goal after the rewrite: x ≠ 0. A short form of this proof is `exact hx.isUnit`.
  rw [isUnit_iff_ne_zero]
  exact hx

-- Drill 10.
example (x : ℝ) (hx : x ≠ 0) : x⁻¹ * x = 1 := by
  -- `invertibleOfNonzero hx` makes the instance `Invertible x` from hx : x ≠ 0.
  -- `haveI` puts the instance into the context. It has no name, so Lean calls it `this`.
  haveI : Invertible x := invertibleOfNonzero hx
  -- `invOf_eq_inv x` says ⅟x = x⁻¹. It needs the instance.
  -- The rewrite from right to left changes x⁻¹ into ⅟x. Goal now: ⅟x * x = 1.
  rw [← invOf_eq_inv x]
  -- `invOf_mul_self x` says ⅟x * x = 1. It finds the instance in the context.
  exact invOf_mul_self x
  -- Remark: without an instance, the lemma `inv_mul_cancel₀ hx` proves the same goal.

-- Drill 11.
example (A B C : Matrix (Fin 3) (Fin 3) ℝ) : (A * B * C)ᵀ = Cᵀ * Bᵀ * Aᵀ := by
  -- The first rewrite gives Cᵀ * (A * B)ᵀ. The second rewrite gives Cᵀ * (Bᵀ * Aᵀ).
  -- `Matrix.mul_assoc` moves the brackets on the right side.
  -- Then both sides are equal, and `rw` closes the goal.
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]

-- Drill 12. The `#eval` in Part B shows 100, because 1 * 2 * 5 * 10 = 100.
example (n : ℕ) : 0 < ∏ i ∈ Finset.range n, ((i : ℝ) ^ 2 + 1) := by
  -- `positivity` reads the formula of one factor: (↑i) ^ 2 ≥ 0 because it is a square,
  -- and 1 > 0. So each factor is positive, and the product is positive.
  -- Answer to step 3: the formula is part of the goal, so `positivity` can read it.
  -- A hypothesis such as h : ∀ i, 0 < f i has the binder `∀ i,`.
  -- `positivity` does not look behind a binder, so it cannot use h.
  positivity

-- Drill 13.
example (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    S.IsHermitian ∧ Sᵀ.PosDef ∧ (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  -- The first `constructor` splits off S.IsHermitian.
  constructor
  -- hS has the type Matrix.PosDef S, so `hS.isHermitian` means Matrix.PosDef.isHermitian hS.
  · exact hS.isHermitian
  -- The second `constructor` splits the rest into two goals.
  constructor
  · exact hS.transpose
  -- `Matrix.PosDef.one` needs no hypothesis about a matrix, so you write its full name.
  · exact Matrix.PosDef.one

end Guide03
