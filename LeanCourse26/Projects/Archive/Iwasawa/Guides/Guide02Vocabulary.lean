-- Guide 02: Writing definitions (D1-D4)
-- AI-written study guide (Claude Code, 2026-10-21). It contains worked examples from the
-- LeanCourse lectures, drills and their solutions. It contains no Lean statement or proof of a
-- project node. Han writes all project code in the project files.
import Mathlib

open Matrix

namespace Guide02

/-!
# Guide 02: Writing definitions (D1-D4)

This guide teaches you how to write definitions in Lean.
You need these skills for the project nodes D1, D2, D3 and D4 of the Iwasawa blueprint.

## What you can do after this guide

* Write a predicate with `def … : Prop` and check its type with `#check`.
* Combine conditions with `∀`, `∃`, `∧` and `∨`.
* Use a Mathlib predicate, for example `Monotone`, inside your own predicate.
* Name the entries of a matrix with indices in `Fin n`, and name the last index.
* Build a diagonal matrix from a function.
* Multiply a matrix by a number with `•`.
* Test a new definition on an example and on a non-example.

## How to use this file

1. Read the file from top to bottom.
2. Put the cursor on a line and read the Infoview.
   At the end of a tactic line, the Infoview shows the goal after that line.
3. In Part B, replace each `sorry` with your own definition or proof.
4. Compare your work with Part E only after you tried.
5. Read Part C. Then write the project nodes D1-D4 yourself, in your project file.

## Facts about this file

* All code is inside `namespace Guide02`.
  A **namespace** is a family name for a group of definitions.
  So the full name of `Injective` in this file is `Guide02.Injective`.
  These names do not clash with the names in other files.
* Part A copies complete examples from the course lectures.
  LeanCourse25 is the course of 2025. LeanCourse26 is your current course.
  You do not need to open the lecture files. The code is here.
* No lecture shows triangular matrices, `Fin.last` or `Matrix.diagonal`.
  For these three skills, the examples come from Mathlib or from Lean core.
* Part B and Part E use the same names, for example `EvenFun`.
  Part B is in `namespace PartB`. Part E is in `namespace PartE`. So the names do not clash.
* Each placeholder in Part B gives a yellow warning. This is normal.
* The course project gives a yellow warning for a line with more than 100 characters.
  Lines with a web address do not get this warning.
  All other lines in this file have at most 100 characters.
* This file is for study only. Do not hand it in.
  Do not copy code from this file into a project file.

Course rule (syllabus, page 2): you can ask AI about a Lean concept or a tactic,
and you can ask for a hint. The project that you hand in must be written by you.
-/

/-!
## Words and symbols

You write Lean in VS Code. The **Infoview** is the panel on the right side.
It shows the state of your proof at the cursor. You see three words everywhere:

* A **goal** is the statement that you must prove now. It comes after `⊢`.
* A **hypothesis** is a statement that you can use. It stands above `⊢`, with a name such as `hf`.
* A **tactic** is a command that changes the goal, for example `intro` or `apply`.

Symbols and commands:

    Lean                      Meaning                                         How to type it
    ------------------------  ----------------------------------------------  --------------------
    x : ℝ                     The colon means "has type". A type is a kind    x :  and then \R
                              of object, for example ℝ (the real numbers)
                              or Prop (the statements). Here x is a real
                              number.
    :=                        "is defined as". The value comes after this     the keys : and =
                              sign.
    by                        It starts a proof that uses tactics.            the letters
    term                      An expression in Lean, for example 2 + 2, f x   (no typing)
                              or a proof.
    lemma                     A proved statement with a name, for example     (no typing)
                              two_smul. You can use it in your proofs.
                              Mathlib writes theorem or lemma before the
                              name.
    def                       It gives a name to a new object.                the letters
    Prop                      The type of statements. A def whose value has   the letters
                              type Prop is a predicate: a property that each
                              input has or does not have.
    example                   A claim with a proof, but without a name.       the letters
    abbrev                    A def that Lean unfolds more easily. You see    the letters
                              it in Mathlib.
    sorry                     A placeholder for a missing part. Lean shows a  the letters
                              yellow warning.
    #check                    It shows the type of a term in the Infoview.    the # key, letters
    #eval                     It calculates a value. The Infoview shows it.   the # key, letters
    #print                    It shows a definition in the Infoview.          the # key, letters
    --                        A comment until the end of the line. Lean       the minus key,
                              ignores it.                                     two times
    block comment             A comment over several lines. It starts with a  the keys
                              slash and a minus sign. It ends with a minus
                              sign and a slash. With a second minus sign at
                              the start, it is a doc comment: it describes
                              the next definition. With an exclamation mark
                              at the start, it is a section comment. This
                              file uses section comments for its headings.
    section … end             A block of code. A variable line or an open     the letters
                              line inside it acts only until end.
    ∀                         "for all"                                       \forall
    ∃                         "there exists"                                  \ex
    ∧                         "and"                                           \and
    ∨                         "or"                                            \or
    ¬                         "not"                                           \not
    →                         "implies". It is also the arrow in a function   \to
                              type such as ℝ → ℝ.
    ↔                         "if and only if": A ↔ B means A → B and B → A.  \iff
    ↦                         "maps to", as in fun x ↦ x + 1                  \mapsto
    ∘                         composition of functions: (g ∘ f) x = g (f x)   \comp
    ℝ, ℕ                      the real numbers, the natural numbers           \R, \N
    ≠, ≤, ≥                   "not equal", "less than or equal", "greater     \ne, \le, \ge
                              than or equal"
    |x|                       the absolute value of x                         the | key, two times
    •                         scalar multiplication: a number times a vector  \smul
                              or a matrix
    ⊤                         "top": the greatest element of an order         \top
    ⟨ ⟩                       angle brackets: they put parts together or      \< and \>
                              take them apart
    ·                         the focus dot: the indented lines after it      \.
                              work on the first goal only. They must close
                              this goal.
    ₀                         subscript zero, as in x₀                        \0
    (f : ℝ → ℝ) after a name  An input of a definition or a claim, with its   ( ) keys, \R, \to
                              type. You give it when you use the name, as in
                              Injective g.
    {n : ℕ}                   An implicit input. Lean finds it from the       { } keys and \N
                              other inputs. You do not write it.
    [NeZero n]                A type class argument: an extra input that      [ ] keys
                              Lean finds by itself. Here it says that n ≠ 0.
    ⦃ ⦄                       Brackets for inputs in Mathlib code. Lean       \{{ and \}}
                              fills these inputs itself, when you give a
                              later input in round brackets.
    Fin n                     the type of the indices 0, 1, …, n − 1          the letters
    Matrix (Fin n) (Fin n) ℝ  the type of the real n × n matrices             the letters, \R
    A i j                     the entry of the matrix A in row i and column   letters with spaces
                              j. Lean counts from 0.
    1 (as a matrix)           the identity matrix                             the 1 key
    ![a, b, c]                the vector (a, b, c). It is a function on       the keys
                              Fin 3.
    !![a, b; c, d]            a matrix, written row by row. The ; starts a    the keys
                              new row.
    ⊢                         Infoview only: the goal comes after this sign.  you do not type it

Tactics in this guide:

    Lean                      Meaning                                         How to type it
    ------------------------  ----------------------------------------------  --------------------
    intro x                   It takes the next ∀ variable or the next        the letters
                              assumption from the goal. It gives it the name
                              x.
    apply h                   If the goal is B and h says "A implies B", the  the letters
                              new goal is A.
    exact t                   It closes the goal with the term t. The term    the letters
                              must prove exactly the goal.
    assumption                It closes the goal with a hypothesis that is    the letters
                              equal to the goal.
    rfl                       It closes a goal a = b when both sides are      the letters
                              equal by definition. It also closes A ↔ A.
    rw [h]                    It replaces the left side of h by its right     letters and [ ]
                              side in the goal. rw [h] at h1 does this in
                              the hypothesis h1.
    unfold Name               It replaces Name by its definition in the       the letters
                              goal.
    use a                     It chooses a as the object in an ∃ goal.        the letters
    constructor               It splits a goal A ∧ B into the two goals A     the letters
                              and B.
    left, right               In a goal A ∨ B, left leaves the goal A. right  the letters
                              leaves the goal B.
    obtain ⟨x, hx⟩ := h       It takes a hypothesis h apart, for example an   \< and \> for the
                              ∃ or an ∧.                                      brackets
    obtain h1 | h2 := h       It takes an ∨ hypothesis h apart. It makes one  the | key
                              goal with h1 and one goal with h2.
    have h : A := by …        It proves a helper statement A and adds it as   the letters
                              the hypothesis h.
    specialize h a            It puts the value a into the ∀ hypothesis h.    the letters
    simp                      It rewrites the goal with many known            the letters
                              equations: the lemmas with the label @[simp].
                              simp only [l₁, l₂] uses only the lemmas l₁ and
                              l₂.
    ring                      It proves equations that follow from the rules  the letters
                              for + and ·.
    linarith                  It proves a linear inequality or equation from  the letters
                              the hypotheses. It also closes the goal when
                              two hypotheses contradict each other.
    norm_num                  It calculates with numbers in the goal.         the letters
                              norm_num at h calculates in the hypothesis h.
    decide                    It checks a statement by calculation, when      the letters
                              Lean has an algorithm for it.
    done                      It checks that no goal is left.                 the letters
    exact?                    It searches Mathlib for a lemma that closes     letters and ?
                              the goal.
-/

/-!
## Part A: Learn from the lectures

Each skill starts with a comment. The comment gives the source and says what the example shows.
Then the complete example follows as real Lean code. Lean checks this code.
The remark lines (they start with two minus signs) say how the goal changes.
A remark with the words "(adapted: …)" marks a change from the source text.
Some lecture proofs contain their own comment lines.
These lines are lowercase notes of the lecturer.
-/

/-!
### Skill: Write a predicate with def

Source: from LeanCourse25 Lecture 3, lines 114-126
(file `../LeanCourse25/LeanCourse25/Lectures/Lecture3.lean`).
The current course has the same definition in LeanCourse26 Lecture 2, line 415.
There, the proof is still open.

What the example shows:

* A `def` whose value has type `Prop` is a predicate.
* The example proves: the composition of two injective functions is injective.
* `intro` and `apply` look inside your definition. So you do not need to unfold it yourself.
* The old hypotheses stay in the Infoview.
-/

def Injective (f : ℝ → ℝ) : Prop := ∀ x y : ℝ, f x = f y → x = y
-- Line 114. `Injective f` is a statement (type Prop):
-- for all x y, f x = f y implies x = y.

#check Injective
-- (adapted: this line is not in the lecture.)
-- The Infoview shows the input (f : ℝ → ℝ) and the type Prop.

example (f g : ℝ → ℝ) (hg : Injective g) (hf : Injective f) :
    Injective (g ∘ f) := by
  -- Lines 117-118. `example` starts a claim without a name, with the hypotheses hg and hf.
  -- `:= by` starts the tactic proof.
  -- Start:  hg : Injective g,  hf : Injective f  ⊢ Injective (g ∘ f)
  intro x y hxy
  -- `intro` looks inside the definition. It names x, y and the hypothesis hxy.
  -- Goal now:  x y : ℝ,  hxy : (g ∘ f) x = (g ∘ f) y  ⊢ x = y
  --specialize hg (f x) (f y) hxy
  --specialize hf x y hg
  --assumption
  -- The three lines above are comments in the lecture.
  -- They show a second proof with `specialize`.
  apply hf
  -- hf says: f x = f y implies x = y. So it is enough to prove f x = f y.
  -- Goal now:  ⊢ f x = f y
  apply hg
  -- hg says: g (f x) = g (f y) implies f x = f y.
  -- Goal now:  ⊢ g (f x) = g (f y)
  assumption
  -- `assumption` looks for a hypothesis that is equal to the goal.
  -- For this comparison, Lean can unfold definitions.
  -- Here the hypothesis is hxy, because (g ∘ f) x means g (f x). No goals.
  done
  -- `done` checks that no goal is left.

/-!
### Skill: Combine conditions in a definition

Source: from LeanCourse26 Lecture 1, lines 235-242.
LeanCourse25 Lecture 1, lines 229-236, has the same three definitions.
There, `Statement1` writes `∃ p,` without the type `ℕ`.
Second source: from LeanCourse25 Lecture 3, lines 180-186.

What the examples show:

* A definition can combine `∀`, `∃` and `∧`.
* `Prime p` is a predicate from Mathlib. So your definition can use a Mathlib predicate.
* `A ∧ B ∧ C` means `A ∧ (B ∧ C)`.
* `∃ p ≥ n, P p` is short for `∃ p, p ≥ n ∧ P p`.
  The first example below proves the same rule for `∃ n > 3` with `rfl`.
  The second example proves the rule for `∀`.
* The order of `∀` and `∃` is important. In `∀ n, ∃ p, …` the choice of `p` can depend on `n`.
-/

def Statement1 : Prop :=
  ∃ p : ℕ, Prime p ∧ Prime (p + 2) ∧ Prime (p + 4)
-- Lines 235-236. Statement1 is a statement without inputs.
-- It says: there is a natural number p such that p, p + 2 and p + 4 are all prime.

def Statement2 : Prop :=
  ∀ n : ℕ, ∃ p ≥ n, Prime p ∧ Prime (p + 2) ∧ Prime (p + 4)
-- Lines 238-239. For every n, there is a p ≥ n such that p, p + 2 and p + 4 are prime.

def Statement3 : Prop :=
  ∀ n : ℕ, ∃ p ≥ n, Prime p ∧ Prime (p + 2)
-- Lines 241-242. For every n, there is a p ≥ n such that p and p + 2 are prime.

#check Statement2
-- (adapted: this line is not in the lecture.)
-- The lines above are definitions, not proofs. So there is no goal.
-- The Infoview shows the type Prop.

/- Lean supports shorthands for quantifiers
followed by an infix predicate (`<`, `≥`, `∈`, ...) -/
example (P : ℕ → Prop) : (∃ n > 3, P n) ↔ (∃ n, n > 3 ∧ P n) := by
  rfl
  -- LeanCourse25 Lecture 3, lines 182-183.
  -- `∃ n > 3, P n` is short for `∃ n, n > 3 ∧ P n`. So both sides are the same statement.
  -- `rfl` closes the goal. No goals.

example (P : ℕ → Prop) : (∀ n ≤ 10, P n) ↔ (∀ n, n ≤ 10 → P n) := by
  rfl
  -- Lines 185-186. `∀ n ≤ 10, P n` is short for `∀ n, n ≤ 10 → P n`. No goals.

/-!
### Skill: Prove an exists goal and an and goal

Source: from LeanCourse25 Lecture 3, lines 132-155, lines 160-178 and lines 195-202.

What the examples show:

* `constructor` splits an `∧` goal into two goals.
* `obtain` takes an `∧` or an `∃` hypothesis apart.
* `use` chooses the object in an `∃` goal. `use a, b` chooses two objects.
* The focus dot `·` works on one goal.
-/

/- ## Conjunction

In Lean the conjunction of two statements `P` and `Q` is denoted by `P ∧ Q`, read as "P and Q".

We can use a conjunction as follows:
* If `h : P ∧ Q` then `h.1 : P` and `h.2 : Q`.
* To prove `P ∧ Q` use the `constructor` tactic.
Note that this is the same as for `↔`.

Furthermore, we can decompose conjunction and equivalences.
* If `h : P ∧ Q`, the tactic `obtain ⟨hP, hQ⟩ := h`
  gives two new assumptions `hP : P` and `hQ : Q`.
* If `h : P ↔ Q`, the tactic `obtain ⟨hPQ, hQP⟩ := h`
  gives two new assumptions `hPQ : P → Q` and `hQP : Q → P`.
-/

example (p q r s : Prop) (h : p → r) (h' : q → s) : p ∧ q → r ∧ s := by
  -- Lines 148-155. Start:  h : p → r,  h' : q → s  ⊢ p ∧ q → r ∧ s
  intro hpq
  -- Goal now:  hpq : p ∧ q  ⊢ r ∧ s
  obtain ⟨hp, hq⟩ := hpq
  -- `obtain` takes hpq apart. New hypotheses:  hp : p,  hq : q
  constructor
  -- `constructor` splits the ∧ goal. Goal 1:  ⊢ r.  Goal 2:  ⊢ s
  · apply h hp
    -- The focus dot works on goal 1. The term h hp is a proof of r. Goal 1 is closed.
  · apply h'
    -- The focus dot works on goal 2. h' says: q implies s. Goal now:  ⊢ q
    apply hq
    -- hq proves q. Goal 2 is closed.
  done

/-
In order to prove `∃ x, P x`, we give some `x₀` using tactic `use x₀` and
then prove `P x₀`. This `x₀` can be any expression.

In order to use `h : ∃ x, P x`, we use can use
`obtain ⟨x₀, hx₀⟩ := h`
to fix one `x₀` that works.
-/

example {α : Type*} [PartialOrder α]
    (isDense : ∀ x y : α, x < y → ∃ z : α, x < z ∧ z < y)
    (x y : α) (hxy : x < y) :
    ∃ z₁ z₂ : α, x < z₁ ∧ z₁ < z₂ ∧ z₂ < y := by
  -- Lines 169-178.
  -- α : Type* means that α is some type. [PartialOrder α] gives α an order ≤ and <.
  -- isDense says: between two elements x < y there is a third element z.
  -- The claim: between x < y there are two elements z₁ < z₂.
  have := isDense x y hxy
  -- `have` without a name gives the new hypothesis the name `this`.
  -- this : ∃ z, x < z ∧ z < y
  obtain ⟨z, ⟨hxz, hzy⟩⟩ := this
  -- New hypotheses:  z : α,  hxz : x < z,  hzy : z < y
  specialize isDense x z hxz
  -- `specialize` puts x, z and hxz into isDense.
  -- isDense now says: there is an element between x and z.
  obtain ⟨z', hxz', hz'z⟩ := isDense
  -- New hypotheses:  z' : α,  hxz' : x < z',  hz'z : z' < z
  use z', z
  -- `use` chooses z₁ = z' and z₂ = z. The rest is x < z' ∧ z' < z ∧ z < y.
  -- All three parts are hypotheses. So `use` closes the goal itself. No goals.
  done

example (P : ℕ → Prop) (h : ∃ n > 42, P n) : ∃ m > 5, P m := by
  -- Line 195. P is a predicate on ℕ. h says that some n > 42 has P.
  -- The claim says that some m > 5 has P.
  -- Start:  h : ∃ n > 42, P n  ⊢ ∃ m > 5, P m
  obtain ⟨n, hn, hnP⟩ := h
  -- Line 196. `obtain` takes h apart.
  -- New hypotheses:  n : ℕ,  hn : n > 42,  hnP : P n.  Goal:  ⊢ ∃ m > 5, P m
  use n
  -- Line 197. `use n` chooses n as the object in the ∃ goal.
  -- Goal now:  ⊢ n > 5 ∧ P n
  constructor
  -- Line 198. `constructor` splits the ∧ goal. Goal 1:  ⊢ n > 5.  Goal 2:  ⊢ P n
  · linarith
    -- Line 199. The focus dot starts goal 1. `linarith` proves n > 5 from hn : n > 42.
    -- Only goal 2 is left.
  · -- exact hnP
    assumption
    -- Lines 200-201. The second focus dot starts goal 2. The comment shows another way.
    -- `assumption` proves P n with hnP. No goals.
  done
  -- Line 202. `done` checks that no goal is left.

/-!
### Skill: Prove an or goal

Source: from LeanCourse25 Lecture 3, lines 219-246.

What the example shows:

* `left` chooses the left side of an `∨` goal. Then you prove this side.
* `right` chooses the right side of an `∨` goal.
* `obtain ha | hb := hyp` takes an `∨` hypothesis apart. It makes one goal for each case.
* The Mathlib lemma `mul_eq_zero` says: `a * b = 0 ↔ a = 0 ∨ b = 0`.
  `rw [mul_eq_zero] at hyp` uses it in the hypothesis hyp.
-/

/-
Lean denotes by `∨` the logical OR operator.

In order to directly prove a goal `P ∨ Q`,
we use either the `left` tactic and prove `P` or the `right`
tactic and prove `Q`.

In order to make use of an assumption
  `h : P ∨ Q`
we use the obtain tactic:
  `obtain hP | hQ := h`
which creates two proof branches: one branch assuming `hP : P`,
and one branch assuming `hQ : Q`.
-/

example (a b : ℝ) : a = a * b → a = 0 ∨ b = 1 := by
  -- (adapted: in the lecture, a and b come from the line `variable (a b : ℝ)` (line 234).
  -- Here a and b are inputs of the example.)
  -- Line 237. Start:  a b : ℝ  ⊢ a = a * b → a = 0 ∨ b = 1
  intro h
  -- Line 238. New hypothesis:  h : a = a * b.  Goal:  ⊢ a = 0 ∨ b = 1
  have hyp : a * (b - 1) = 0 := by linarith
  -- Line 239. a * (b - 1) is a * b - a. With h, this is 0. `linarith` finds this.
  -- New hypothesis:  hyp : a * (b - 1) = 0
  rw [mul_eq_zero] at hyp
  -- Line 240. Now:  hyp : a = 0 ∨ b - 1 = 0
  obtain ha | hb := hyp
  -- Line 241. `obtain` makes two goals. Each goal is  ⊢ a = 0 ∨ b = 1.
  -- Goal 1 has  ha : a = 0.  Goal 2 has  hb : b - 1 = 0.
  · left
    -- Line 242. Goal 1. `left` chooses the left side. Goal now:  ⊢ a = 0
    assumption
    -- Line 243. ha proves a = 0. Goal 1 is closed.
  · right
    -- Line 244. Goal 2. `right` chooses the right side. Goal now:  ⊢ b = 1
    linarith
    -- Line 245. `linarith` proves b = 1 from hb : b - 1 = 0. No goals.
  done
  -- Line 246. `done` checks that no goal is left.

/-!
### Skill: Unfold a definition to test it

Source: from LeanCourse25 Lecture 3, lines 249-261.

What the example shows:

* `rw [Injective]` replaces the name `Injective` in the goal by its definition.
* `rw [StrictMono] at hf` does the same for the Mathlib definition `StrictMono`
  in the hypothesis hf.
* A strictly increasing function is injective.
  The proof uses the definition `Injective` from the first skill.

For your own definition, `unfold Name` has the same effect here as `rw [Name]`.
The current course uses `unfold` in LeanCourse26 Lecture 1, line 64.
The skill "Build on another predicate" shows `unfold` in a complete proof.

Test every new definition immediately:

1. Prove that one example has the property.
2. Prove with `¬` that one non-example does not have the property.

A wrong definition often fails one of these two tests.
-/

example (f : ℝ → ℝ) (hf : StrictMono f) : Injective f := by
  -- Line 249. Start:  hf : StrictMono f  ⊢ Injective f
  rw [Injective]
  -- Line 250. Goal now:  ⊢ ∀ (x y : ℝ), f x = f y → x = y
  rw [StrictMono] at hf
  -- Line 251. Now:  hf : ∀ ⦃a b : ℝ⦄, a < b → f a < f b
  intro x y hxy
  -- Line 252. New:  x y : ℝ,  hxy : f x = f y.  Goal:  ⊢ x = y
  have h : x < y ∨ x = y ∨ x > y := by
    exact lt_trichotomy x y
  -- Lines 253-254. `have` states a helper statement: x < y or x = y or x > y.
  -- The Mathlib lemma lt_trichotomy proves it.
  -- New hypothesis:  h : x < y ∨ x = y ∨ x > y
  obtain (h_lt | heq | h_gt) := h
  -- Line 255. `obtain` makes one goal for each of the three cases. Each goal is  ⊢ x = y.
  -- The cases have the hypotheses h_lt : x < y, or heq : x = y, or h_gt : x > y.
  · specialize hf h_lt
    -- Line 256. Case x < y. `specialize` changes hf into  hf : f x < f y
    linarith
    -- Line 257. f x < f y and f x = f y cannot both be true.
    -- `linarith` sees this. The case is closed.
  · assumption
    -- Line 258. Case x = y. `assumption` uses heq. The case is closed.
  · specialize hf h_gt
    -- Line 259. Case x > y. `specialize` changes hf into  hf : f y < f x
    linarith
    -- Line 260. `linarith` finds the contradiction again. No goals.
  done
  -- Line 261. `done` checks that no goal is left.

/-!
### Skill: Build on another predicate

Source: from LeanCourse25 Lecture 3, lines 204-208.
The current course has the same `ContinuousAtPoint` in LeanCourse26 Lecture 1, lines 55-57.
The only difference: line 57 there writes `∀ x : ℝ` instead of `∀ x`.
Second source: from LeanCourse25 Lecture 1, lines 52-54 and lines 60-82.

What the examples show:

* A new predicate can use an old predicate. `Continuous'` uses `ContinuousAtPoint`.
* A claim can use two of your own predicates.
  The lemma `foo` uses `SequenceHasLimit` and `ContinuousAtPoint`.
* `unfold` replaces your own definition by its value.
  Then `intro`, `obtain` and `use` work on the value.
* A hypothesis with a predicate can take inputs: `hf ε hε`. Lean looks inside the definition.

Line 208 has no `: Prop`, because Lean finds the type itself.
In your own definitions, write `: Prop`. Then Lean checks that your value really is a statement.
-/

/-- The function`f : ℝ → ℝ` is continuous at `x₀`.-/
def ContinuousAtPoint (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| < δ → |f x - f x₀| < ε
-- Line 204: a doc comment describes the next definition. Move the mouse over the name to see it.
-- Line 205: ContinuousAtPoint has two inputs, f and x₀. Its value is a statement (type Prop).
-- Line 206: the value is the ε-δ condition for continuity at x₀.

def Continuous' (f : ℝ → ℝ) := ∀ x, ContinuousAtPoint f x
-- Line 208: Continuous' uses ContinuousAtPoint inside a new predicate.
-- It says: f is continuous at every x.

#check Continuous'
-- (adapted: this line is not in the lecture.)
-- These lines are definitions. So there is no goal. The Infoview shows the type Prop.

/-- The sequence `u` of real numbers converges to `l`. -/
def SequenceHasLimit (u : ℕ → ℝ) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |u n - l| < ε
-- LeanCourse25 Lecture 1, lines 52-54. The sequence u converges to l.
-- (adapted: Lecture 1 also defines ContinuousAtPoint on lines 56-58, with the same text as above.
-- This file uses the definition above.)

lemma foo (f : ℝ → ℝ) (u : ℕ → ℝ) (x₀ : ℝ)
    (hu : SequenceHasLimit u x₀)
    (hf : ContinuousAtPoint f x₀) :
    SequenceHasLimit (f ∘ u) (f x₀) := by
  -- Lines 60-63. If f is continuous at x₀ and u converges to x₀, then f ∘ u converges to f x₀.
  -- Start:  hu : SequenceHasLimit u x₀,  hf : ContinuousAtPoint f x₀
  --         ⊢ SequenceHasLimit (f ∘ u) (f x₀)
  unfold SequenceHasLimit
  -- Line 64. `unfold` replaces SequenceHasLimit by its definition in the goal.
  -- Goal now:  ⊢ ∀ ε > 0, ∃ N, ∀ n ≥ N, |(f ∘ u) n - f x₀| < ε
  -- let ε > 0 be arbitrary
  intro (ε : ℝ) (hε : ε > 0)
  -- Line 66. New:  ε : ℝ,  hε : ε > 0.  Goal:  ⊢ ∃ N, ∀ n ≥ N, |(f ∘ u) n - f x₀| < ε
  -- use the fact that f is continuous at x₀ to find a δ > 0
  -- such that ∀ x, |x - x₀| < δ → |f x - f x₀| < ε
  obtain ⟨δ : ℝ, hδ : δ > 0,
    h : ∀ x, |x - x₀| < δ → |f x - f x₀| < ε⟩ := hf ε hε
  -- Lines 69-70. hf ε hε puts ε and hε into hf. Lean looks inside ContinuousAtPoint for this.
  -- `obtain` takes the result apart. New:  δ : ℝ,  hδ : δ > 0,  h : ∀ x, …
  -- use the fact that u has limit x₀ to find an N such that
  -- ∀ n ≥ N, |u n - x₀| < δ
  obtain ⟨N : ℕ, hN : ∀ n ≥ N, |u n - x₀| < δ⟩ := hu δ hδ
  -- Line 73. The same for hu with δ. New:  N : ℕ,  hN : ∀ n ≥ N, |u n - x₀| < δ
  -- we claim that this N works
  use N
  -- Line 75. `use N` chooses N. Goal now:  ⊢ ∀ n ≥ N, |(f ∘ u) n - f x₀| < ε
  -- so let n ≥ N be arbitrary
  intro (n : ℕ) (hn : n ≥ N)
  -- Line 77. New:  n : ℕ,  hn : n ≥ N.  Goal:  ⊢ |(f ∘ u) n - f x₀| < ε
  -- by hN, we know that |u_n - x₀| < δ
  have : |u n - x₀| < δ := hN n hn
  -- Line 79. New hypothesis with the name `this`:  |u n - x₀| < δ
  have : |f (u n) - f x₀| < ε := h (u n) this
  -- Line 80. h (u n) this uses the hypothesis `this` from line 79.
  -- New hypothesis, again with the name `this`:  |f (u n) - f x₀| < ε
  -- The old `this` stays. The Infoview shows its name as this✝.
  -- unfold Function.comp
  assumption
  -- Line 82. (f ∘ u) n means f (u n). So the newest `this` is equal to the goal. No goals.
  -- The lecture comment on line 81 shows: you do not need to unfold the composition.

/-!
### Skill: Read a Mathlib predicate

Source: Mathlib, file `Mathlib/LinearAlgebra/Matrix/Block.lean`, lines 61-68.
In your LeanCourse26 folder, Mathlib is in `.lake/packages/mathlib/`.
No lecture shows triangular matrices. So this skill uses the Mathlib source.
The source is quoted below in remark lines. Lean does not check the quoted lines.
After the quote, real `#check` and `#print` commands follow.

What the source shows:

* `BlockTriangular` is a predicate on a square matrix `M : Matrix m m R` and a function `b`.
  The function `b` sorts the rows and the columns into blocks.
* `IsUpperTriangular` is `BlockTriangular` with `b = id`. Here `id` is the identity function.
* So `M.IsUpperTriangular` says: if `j < i`, then the entry `M i j` is 0.
  The entry `M i j` is in row `i` and column `j`.
  In other words, the entries below the diagonal are 0.
-/

-- Quoted from Mathlib/LinearAlgebra/Matrix/Block.lean, lines 61-68.
-- (adapted: the marks of the doc comments are left out. The doc comment text starts with "doc:".)
--
--   doc: Let `b` map rows and columns of a square matrix `M` to blocks indexed by `α`s. Then
--   doc: `BlockTriangular M n b` says the matrix is block triangular.
--   def BlockTriangular (M : Matrix m m R) (b : m → α) : Prop :=
--     ∀ ⦃i j⦄, b j < b i → M i j = 0
--
--   doc: `M` is upper triangular: entries below the diagonal vanish.
--   abbrev IsUpperTriangular [LT m] (M : Matrix m m R) : Prop :=
--     M.BlockTriangular id
--
-- Line by line:
-- 61-62: the doc comment says: the function b sorts the rows and columns into blocks.
-- 63:    BlockTriangular is a predicate on a square matrix M : Matrix m m R and a function b.
-- 64:    for all i j: if b j < b i, then the entry M i j is 0.
-- 65:    this line is empty.
-- 66:    the doc comment says: upper triangular means that the entries below the diagonal are 0.
-- 67:    IsUpperTriangular is an abbrev. Its value is a statement of type Prop.
--        [LT m] asks for an order < on the index type m.
-- 68:    it is BlockTriangular with b = id.

#check Matrix.BlockTriangular
-- The Infoview shows the inputs of BlockTriangular and the type Prop.

#check Matrix.IsUpperTriangular
-- The Infoview shows the inputs of IsUpperTriangular, with [LT m], and the type Prop.

#print Matrix.IsUpperTriangular
-- `#print` shows the definition. Its value is M.BlockTriangular id.

/-!
More facts for this skill:

* A **type class argument** in square brackets is an extra input that Lean finds by itself.
  `[LT m]` gives the order `<` on `m`. `[NeZero n]` says that n ≠ 0.
* The type `Fin n` has the order `<`. So the predicate works for `Matrix (Fin n) (Fin n) ℝ`.
* Block.lean starts `namespace Matrix` at line 51. So the full name is `Matrix.IsUpperTriangular`.
* Move the mouse over a name to read its doc comment. Ctrl+click on the name opens the source file.
* The skill "Unfold a definition to test it" uses a Mathlib predicate in a proof:
  `rw [StrictMono] at hf` replaces `StrictMono` by its definition.
-/

/-!
### Skill: Dot notation

Source: from LeanCourse25 Lecture 7, lines 63-66, 73-84, 117-126, 141-149 and 160-175.
Second source: from LeanCourse25 Lecture 13, lines 283-289 and line 296.

What the examples show:

* A **structure** bundles data. The lecture defines `Point` with three real coordinates.
* The function `add` is in `namespace Point`. So its full name is `Point.add`.
* **Dot notation** (also called projection notation): `p.add q` means `Point.add p q`.
  Lean finds the function from the type of `p`.
* Lean also prints the term with dot notation. In the Infoview, `Point.add p q` is `p.add q`.
* The same rule works for matrices. A matrix `A` has a type `Matrix …`.
  So `A.det` means `Matrix.det A`, and `A.IsSymm` means `Matrix.IsSymm A`.
* With `open Matrix` at the top of your file, `IsSymm A` also works.
  All three forms give the same statement.
  The rule works for every predicate in namespace `Matrix`, for example `Matrix.IsUpperTriangular`.
-/

noncomputable section PointExample
-- (adapted: the lecture file starts `noncomputable section` on line 4, for the whole file.
-- Here the section has a name and ends after this skill.)
-- A definition with real numbers often cannot run as a program. `noncomputable` tells Lean this.

@[ext] structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
-- Lecture 7, lines 63-66. A Point has three real coordinates x, y and z.
-- @[ext] is an attribute: a label that gives a technical instruction to Lean.
-- Here it lets the tactic ext prove that two points are equal. You can ignore it here.

section

/- Given a point, we get access to its coordinates / projections. -/
variable (a : Point)
#check a.x
#check a.y
#check a.z
#check Point.x a
-- Lines 73-80. `variable (a : Point)` gives a point a for this section.
-- a.x is the coordinate x of a. The Infoview shows a.x : ℝ.
-- Point.x a is the same term without dot notation.
-- The Infoview shows a.x : ℝ also for Point.x a, because Lean prints the term with dot notation.

example : a.x = Point.x a := rfl
-- Line 82. Both sides are the same term. So rfl proves the equation.

end

def myPoint1 : Point where
  x := 1
  y := 2
  z := 3
-- Lines 117-120. The point (1, 2, 3).

def myPoint2 : Point := {
  x := 1
  y := 2
  z := 3
}
-- Lines 122-126. The same point, written in a second way.
-- (The text is the official text of the course repository. It was checked with
-- git show master:LeanCourse25/Lectures/Lecture7.lean.
-- The local copy adds only a trailing space on line 125.)

namespace Point

/- We can define operations on points, like addition. -/

def add (a b : Point) : Point := {
  x := a.x + b.x
  y := a.y + b.y
  z := a.z + b.z
}
-- Lines 141-149. The function add is in namespace Point. Its full name is Point.add.
-- (adapted: lines 151-158 define the same function in three other ways. They are left out.)

/- We define these operations in `namespace Point`.
This means that if this namespace is open we can write `add p q`.
If the namespace isn't open, we have to write `Point.add p q`.

In either case, we can use the *projection notation*,
`p.add q` where `p q : Point`.
Lean knows that we mean the function `Point.add`,
by looking at the type of `p`, which is `Point`. -/

#check add myPoint1 myPoint2
-- Line 169. Inside the namespace, the short name add works.
-- The Infoview shows: myPoint1.add myPoint2 : Point
-- Lean always prints Point.add p q with dot notation, as p.add q.
#check myPoint1.add myPoint2
-- Line 170. Dot notation: myPoint1.add means Point.add myPoint1.

end Point

#check Point.add myPoint1 myPoint2
-- Line 174. Outside the namespace, you write the full name Point.add.
-- The Infoview shows myPoint1.add myPoint2 : Point again.
#check myPoint1.add myPoint2
-- Line 175. Dot notation works also outside the namespace.

end PointExample

section
-- (adapted: in the lecture, the entries are in a type M from line 166,
-- and line 285 adds [CommRing M]. Here the entries are in ℝ, so [CommRing M] is left out.)
variable {m : Type*} (A : Matrix m m ℝ) [DecidableEq m] [Fintype m]
-- Lecture 13, line 285. A is a square matrix with rows and columns indexed by m.
-- [DecidableEq m]: Lean can decide i = j for two indices. [Fintype m]: the type m is finite.
-- Matrix.det needs both.

#check A.det
-- Line 287. A.det is dot notation for Matrix.det A, the determinant of A.
-- The Infoview shows A.det : ℝ.

#check A.trace
-- Line 289. A.trace is Matrix.trace A, the sum of the diagonal entries.

#check A.IsSymm
-- (adapted: this line is not in the lecture.)
-- A.IsSymm is the Mathlib predicate Matrix.IsSymm A. Its type is Prop.

end
-- Line 296. (adapted: lines 291-294 about linear maps are left out.)

/-!
### Skill: Indices in Fin n

Source: from LeanCourse25 Lecture 20, lines 184-192.

What the examples show:

* `Fin n` is a type for each natural number `n`.
* `val x` is the natural number that the index `x` stands for.
* `isLt x` is the proof that `val x < n`.
* So `Fin n` is the type of the indices 0, 1, …, n − 1.

For matrices:

* A real n × n matrix has the type `Matrix (Fin n) (Fin n) ℝ`.
* For `i j : Fin n`, its entry is `A i j`.
* Write a space between a function and its argument (LeanCourse26 Lecture 1, lines 204-205).
* In the Infoview, `↑i` is the number of the index `i`.
-/

section FinIndices
-- (adapted: the lines are inside a section. So `open Fin` acts only in this section.)

open Fin
-- Line 184. `open Fin` makes the short names val and isLt available.
#check Fin
-- Line 185. The Infoview shows that Fin n is a type for each natural number n.
#check val
-- Line 186. val x is the natural number of the index x.
#check isLt
-- Line 187. isLt x is the proof that val x < n.

example {n : ℕ} (x : Fin n) : val x < n := isLt x
-- Line 189. Every x : Fin n has val x < n, and isLt x is the proof.
-- This line has no `by`. It is a **proof term**: a proof written as one expression.
-- The goal is val x < n. The term isLt x has exactly this type. So nothing is left to prove.

example (f : (n : ℕ) → Fin n) : ∀ n : ℕ, val (f n) < n :=
  fun n ↦ (f n).isLt
-- Lines 191-192. f gives an index f n in Fin n for each n.
-- (f n).isLt is dot notation for isLt (f n). It proves val (f n) < n.
-- `fun n ↦ …` proves the statement for all n.

end FinIndices

/-!
### Skill: The last index

Source: Lean core, file `src/lean/Init/Data/Fin/Basic.lean`, lines 283-290.
The file is in the folder `C:\Users\Anwender\.elan\toolchains\leanprover--lean4---v4.35.0-rc3`.
To open it, Ctrl+click on `Fin.last` in VS Code.
No lecture shows `Fin.last`. So this skill uses the Lean core source.
The source is quoted below in remark lines. After the quote, real Lean code follows.

What the source shows:

* `Fin.last n` is the greatest element of `Fin (n + 1)`, namely `n`.
* The output type is `Fin (n + 1)`, not `Fin n`.
* The labels in `@[…]` are attributes (see the skill "Dot notation"). You can ignore them here.
-/

-- Quoted from Lean core, src/lean/Init/Data/Fin/Basic.lean, lines 283-290.
-- (adapted: the marks of the doc comment are left out. The doc comment text starts with "doc:".)
--
--   doc: The greatest value of `Fin (n+1)`, namely `n`.
--   doc:
--   doc: Examples:
--   doc:  * `Fin.last 4 = (4 : Fin 5)`
--   doc:  * `(Fin.last 0).val = (0 : Nat)`
--   @[inline, implicit_reducible] def last (n : Nat) : Fin (n + 1) := ⟨n, n.lt_succ_self⟩
--
-- Line by line:
-- 283:     the doc comment starts.
-- 284:     Fin.last n is the greatest element of Fin (n+1), namely n.
-- 286-288: examples. Fin.last 4 is the number 4 in Fin 5. Fin.last 0 has the value 0.
-- 289:     the doc comment ends.
-- 290:     the input is n, and the output type is Fin (n + 1).
--          The value is the pair of n and a proof of n < n + 1.

#check Fin.last
-- The Infoview shows: Fin.last (n : ℕ) : Fin (n + 1)

example : Fin.last 4 = (4 : Fin 5) := by decide
-- (adapted: the doc comment lists this example. Here Lean checks it.)
-- `decide` checks it by calculation.

example : (Fin.last 0).val = (0 : Nat) := rfl
-- (adapted: the second example of the doc comment, checked by Lean.)
-- The value of Fin.last 0 is 0 by definition. So rfl proves it.

#eval (Fin.last 6 : Fin 7)
-- (adapted: this line is not in the source.) The Infoview shows 6.

#check Fin.top_eq_last
-- Mathlib, Order/Fin/Basic.lean, line 99: in Fin (n + 1), the top element ⊤ is Fin.last n.

/-!
More facts for this skill:

For the index type `Fin n`, Lean does not know that n ≥ 1.
The type `Fin 0` is empty, so it has no last element. You have two options:

    Option  Index type              Last index   Its value   Lemma (where)
    ------  ----------------------  -----------  ----------  ------------------------
    A       Fin (m + 1)             Fin.last m   m           Fin.val_last (Lean core)
    B       Fin n with [NeZero n]   ⊤            n − 1       Fin.val_top (Mathlib)

* `[NeZero n]` is a type class argument. It says that n ≠ 0.
* With `[NeZero n]`, Mathlib gives `Fin n` a greatest element `⊤`
  (`Mathlib/Order/Fin/Basic.lean`, lines 65-66).
* `Fin.val_top` is at line 112 of the same file. It says that the value of `⊤` is n − 1.
* `Fin.top_eq_last` (line 99) says that `⊤ = Fin.last n` in `Fin (n + 1)`.

In a project, choose one option and use it in all files. Then all index types agree.
-/

/-!
### Skill: Diagonal matrices from a function

Source: Mathlib, file `Mathlib/Data/Matrix/Diagonal.lean`, lines 50-63.
No lecture shows `Matrix.diagonal`. So this skill uses the Mathlib source.
The source is quoted below in remark lines.
After the quote, the same definitions follow as real Lean code.

What the source shows:

* `diagonal` takes a function `d : n → α` (one value for each index) and gives a square matrix.
* The entry `(i, j)` is `d i` when `i = j`, and 0 in all other cases.
* `of` changes a function of two indices into a matrix.
* `[Zero α]` asks for a 0 in `α`.
* `@[simp]` is an attribute. It tells the `simp` tactic to use the next lemma automatically.
* The file starts `namespace Matrix` at line 35. So the full names are `Matrix.diagonal`,
  `Matrix.diagonal_apply_eq` and `Matrix.diagonal_apply_ne`.
* Line 39 asks for `[DecidableEq n]`: Lean must be able to decide `i = j`.
  `Fin n` has this property.
* You can write a function `Fin 3 → ℝ` as a vector, for example `![2, 3, 5]`.
-/

-- Quoted from Mathlib/Data/Matrix/Diagonal.lean, lines 50-63.
-- (adapted: lines 54 and 62 are long. Here each of them is broken into two lines.)
--
--   def diagonal [Zero α] (d : n → α) : Matrix n n α :=
--     of fun i j => if i = j then d i else 0
--
--   -- TODO: set as an equation lemma for `diagonal`, see https://github.com/leanprover-community/mathlib4/pull/3024
--   theorem diagonal_apply [Zero α] (d : n → α) (i j) :
--       diagonal d i j = if i = j then d i else 0 :=
--     rfl
--
--   @[simp]
--   theorem diagonal_apply_eq [Zero α] (d : n → α) (i : n) : (diagonal d) i i = d i := by
--     simp [diagonal]
--
--   @[simp]
--   theorem diagonal_apply_ne [Zero α] (d : n → α) {i j : n} (h : i ≠ j) :
--       (diagonal d) i j = 0 := by
--     simp [diagonal, h]
--
-- Line by line:
-- 50:    diagonal takes a function d : n → α and gives a square matrix.
-- 51:    the entry (i, j) is d i when i = j, and 0 in all other cases.
-- 53:    a note for Mathlib developers. You can ignore it.
-- 54-55: diagonal_apply gives the formula for every entry. The proof is rfl: true by definition.
-- 57-59: diagonal_apply_eq: the diagonal entry (i, i) is d i.
-- 61-63: diagonal_apply_ne: an entry (i, j) with i ≠ j is 0. You must give a proof h : i ≠ j.

#check Matrix.diagonal
-- The Infoview shows the inputs of Matrix.diagonal and the output type Matrix n n α.

-- (adapted: in the next three examples, `example` replaces `theorem`.
-- The file variables of Diagonal.lean (lines 31-39) are written as inputs.
-- The full name Matrix.diagonal replaces the short name diagonal.
-- The binder (i j) gets the type n: (i j : n).)
example {n α : Type*} [DecidableEq n] [Zero α] (d : n → α) (i j : n) :
    Matrix.diagonal d i j = if i = j then d i else 0 :=
  rfl
-- Lines 54-55. The formula holds by definition. So the proof is rfl.

example {n α : Type*} [DecidableEq n] [Zero α] (d : n → α) (i : n) :
    (Matrix.diagonal d) i i = d i := by
  simp [Matrix.diagonal]
  -- Lines 58-59. `simp` unfolds Matrix.diagonal. The condition i = i is true.
  -- So the entry is d i. No goals.

example {n α : Type*} [DecidableEq n] [Zero α] (d : n → α) {i j : n} (h : i ≠ j) :
    (Matrix.diagonal d) i j = 0 := by
  simp [Matrix.diagonal, h]
  -- Lines 62-63. `simp` unfolds Matrix.diagonal. With h : i ≠ j, the entry is 0. No goals.

#eval Matrix.diagonal ![(7 : ℤ), 8]
-- (adapted: this line is not in the source.) The Infoview shows !![7, 0; 0, 8].

/-!
### Skill: Scalar multiplication

Source: from LeanCourse25 Lecture 13, lines 298-303.
Second source: Mathlib, file `Mathlib/LinearAlgebra/Matrix/Defs.lean`, lines 306-308.
Third source: Mathlib, file `Mathlib/Data/Matrix/Mul.lean`, lines 333-340.

What the examples show:

* `•` is scalar multiplication (LeanCourse25 Lecture 13, line 44).
* A vector in ℝⁿ is a function `ι → ℝ`, where `ι` has n elements.
* `ι : Type*` says that `ι` is a type.
* `two_smul` is the Mathlib lemma `(2 : R) • x = x + x`.
* For a matrix, `c • A` multiplies every entry of `A` by `c`.
  Mathlib states this as `Matrix.smul_apply`: `(r • A) i j = r • A i j`.
* For two numbers, `smul_eq_mul` changes `a • b` into `a * b`.
* Do not confuse `•` and `*`.
  `c • A` is a number times a matrix. `A * B` is a matrix times a matrix.
* `Matrix.smul_mul` and `Matrix.mul_smul` move a scalar out of a product of two matrices.
  The last lines of this skill show their statements.
-/

/- We use `ι → ℝ` to denote `ℝ^n` if `ι` has `n` elements.
However, it is nicer to work over an abstract (finite-dimensional)
vector space. -/
example {ι : Type*} (v : ι → ℝ) : v + v = 2 • v := by rw [two_smul]
-- Line 301. Start:  ⊢ v + v = 2 • v
-- `rw [two_smul]` rewrites 2 • v into v + v. The goal becomes v + v = v + v.
-- `rw` then closes this goal with rfl. No goals.
example {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (v : V) : v + v = 2 • v := by rw [two_smul]
-- Lines 302-303. The same statement for a vector v in an abstract real vector space V.
-- The proof is the same.

-- Quoted from Mathlib/LinearAlgebra/Matrix/Defs.lean, lines 306-308:
--
--   @[simp]
--   theorem smul_apply [SMul β α] (r : β) (A : Matrix m n α) (i : m) (j : n) :
--       (r • A) i j = r • (A i j) := rfl
--
-- (adapted: in the next example, `example` replaces `theorem`.
-- The file variables of Defs.lean are written as inputs.)
example {m n α β : Type*} [SMul β α] (r : β) (A : Matrix m n α) (i : m) (j : n) :
    (r • A) i j = r • (A i j) := rfl
-- The entry (i, j) of r • A is r • A i j. This is true by definition. So the proof is rfl.

#check Matrix.smul_mul
-- (adapted: this line is not in a source.) The output ends with a • M * N = a • (M * N).
-- Lean prints (a • M) * N as a • M * N. The scalar a moves out of the left factor.
#check Matrix.mul_smul
-- (adapted: this line is not in a source.) The output ends with M * a • N = a • (M * N).
-- Here M * a • N means M * (a • N). The scalar a moves out of the right factor.
-- This lemma is protected: `open Matrix` does not give it a short name.
-- So always write the full name Matrix.mul_smul.
-- The short name mul_smul is a different lemma about group actions.

/-!
## Part B: Drills

Practice the skills of Part A here. The drills are practice. They are not project nodes.

1. Read the drill comment. It names the skills and gives the steps to try.
2. Replace each `sorry` with your own definition or proof.
3. Put the cursor at the end of each line and read the Infoview.

Two tools help in every drill: `exact?` and `#eval`.
If `exact?` finds a lemma, the Infoview shows `Try this: exact …`.
Click it to put this line into your proof.
Compare your work with Part E only after you tried.
-/

namespace PartB

/-!
### Drill 1: Write a predicate

Skills: "Write a predicate with def" and "Unfold a definition to test it".
You write a predicate with `def … : Prop` and test it on one example.

What to try:

1. Replace the first `sorry` by the condition. Use `∀`, as in `Injective`.
2. In the example, write `unfold EvenFun` and read the new goal.
3. Introduce `x`. Then find the lemma about `cos (-x)` with `exact?`.
-/

-- Drill 1. A function f : ℝ → ℝ is even when f (-x) = f x for every real x.
def EvenFun (f : ℝ → ℝ) : Prop := sorry

example : EvenFun Real.cos := by
  sorry

/-!
### Drill 2: Test with a non-example

Skill: "Unfold a definition to test it".
You prove that a function does not have the property.
So you see that the definition is not always true. This drill uses `EvenFun` from Drill 1.

What to try:

1. `¬ P` means "P implies False". So start with `intro h`.
2. Apply `h` to one number where the two sides are different.
3. Let `norm_num` calculate in that new hypothesis.
-/

-- Drill 2. The function x ↦ x + 1 is not even.
example : ¬ EvenFun (fun x : ℝ ↦ x + 1) := by
  sorry

/-!
### Drill 3: A definition with exists

Skills: "Combine conditions in a definition" and "Prove an exists goal and an and goal".
You write a definition with `∃` and prove it with `use`.

What to try:

1. Write the definition with `∃ C : ℝ` first, then `∀ n : ℕ`.
2. In the example, unfold the definition and choose `C` with `use`.
3. Find the lemma for `|sin x| ≤ 1` with `exact?`.
-/

-- Drill 3. A sequence u is bounded when some C satisfies |u n| ≤ C for every n.
def SeqBounded (u : ℕ → ℝ) : Prop := sorry

example : SeqBounded (fun n : ℕ ↦ Real.sin n) := by
  sorry

/-!
### Drill 4: A Mathlib predicate inside your own

Skills: "Build on another predicate" and "Prove an or goal".
You put two Mathlib predicates, `Monotone` and `Antitone`, into your own predicate.
You join them with `∨`.

What to try:

1. Write `Monotone f`, then `∨`, then `Antitone f`.
2. In the example, unfold the definition. Then choose the true side with `left` or `right`.
3. Find the lemma for the new goal with `exact?`.
-/

-- Drill 4. f is monotone or f is antitone.
-- Monotone f means: for all a b, a ≤ b implies f a ≤ f b.
-- Antitone f means: for all a b, a ≤ b implies f b ≤ f a.
def MonoOrAnti (f : ℝ → ℝ) : Prop := sorry

example : MonoOrAnti Real.exp := by
  sorry

/-!
### Drill 5: Matrix entries with Fin indices

Skills: "Indices in Fin n" and "Dot notation".
You write a matrix condition with two indices. You also use dot notation for a Mathlib predicate.

What to try:

1. Write the definition with `∀ i j : Fin 3` and the entries `A i j` and `A j i`.
2. For 5a: unfold, introduce `i` and `j`, then try `simp`.
3. For 5b: use `exact?` and read the name of the lemma that it finds.
-/

-- Drill 5a. A 3 × 3 real matrix A is symmetric when A i j = A j i for all indices i, j.
def SymmMat (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop := sorry

example : SymmMat 0 := by
  sorry

-- Drill 5b. Mathlib has its own predicate Matrix.IsSymm. Here you use it with dot notation.
example : (0 : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by
  sorry

/-!
### Drill 6: The last index

Skill: "The last index".
You name the last index with `Fin.last`, and with `⊤` under `[NeZero n]`.

What to try:

1. Predict the two `#eval` results before you look at the Infoview.
2. For 6b and 6c, use `exact?` and read the lemma names.
3. Delete `[NeZero n]` in 6c and read the error. Then put `[NeZero n]` back.
-/

-- Drill 6a. Look at the results in the Infoview.
#eval (Fin.last 4 : Fin 5)
#eval ![(10 : ℕ), 20, 30] (Fin.last 2)

-- Drill 6b. The value of the last index of Fin (m + 1) is m.
example (m : ℕ) : (Fin.last m : ℕ) = m := by
  sorry

-- Drill 6c. With [NeZero n], the type Fin n has a greatest element ⊤. Its value is n - 1.
example (n : ℕ) [NeZero n] : ((⊤ : Fin n) : ℕ) = n - 1 := by
  sorry

/-!
### Drill 7: Diagonal matrices

Skill: "Diagonal matrices from a function".
You build a diagonal matrix from a vector and read its entries.

What to try:

1. Predict the `#eval` result first.
2. For 7b, try `simp`.
3. For 7c, write `apply Matrix.diagonal_apply_ne` and read the new goal. Then try `decide`.
-/

-- Drill 7a. Look at the matrix in the Infoview.
#eval Matrix.diagonal ![(2 : ℤ), 3, 5]

-- Drill 7b. An entry on the diagonal.
example : Matrix.diagonal ![(2 : ℝ), 3, 5] 1 1 = 3 := by
  sorry

-- Drill 7c. An entry off the diagonal.
example (d : Fin 3 → ℝ) : Matrix.diagonal d 0 2 = 0 := by
  sorry

/-!
### Drill 8: Scalar multiplication

Skill: "Scalar multiplication".
You see that `•` acts on each entry of a vector and of a matrix.

What to try:

1. For 8a, write `simp only [Pi.smul_apply, smul_eq_mul]` and read the goal. Then try `ring`.
2. For 8b, use `rw` with `Matrix.smul_apply` and `smul_eq_mul`.
-/

-- Drill 8a. Scalar multiplication on a vector (a function Fin 3 → ℝ) acts entry by entry.
example (v : Fin 3 → ℝ) (i : Fin 3) : ((2 : ℝ) • v) i = v i + v i := by
  sorry

-- Drill 8b. Scalar multiplication on a matrix multiplies every entry.
example (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    ((5 : ℝ) • A) i j = 5 * A i j := by
  sorry

end PartB

/-!
## Part C: Your project nodes

You write the four definitions D1-D4 yourself, in your project files.
This part gives the mathematics and the skills. It contains no Lean code.
Part F at the end of this file has the blueprint hints. Read them one at a time.

A definition has no proof. So the blueprint has no proof steps for D1-D4.
Use this general plan in mathematics for each node:

1. Read the statement and the note. Write each condition in your own words.
2. Read the Part A skills and do the Part B drills that "Skills you need" names.
3. Write the definition yourself, in your project file.
4. Test the definition. Prove that one example has the property.
   Then prove that one non-example does not have the property.

When you are stuck:

1. Open `blueprint.html` in a browser and select the node.
2. Click "Show the first move".
3. If you are still stuck, click "Still stuck? Show one more hint".
4. You can also send the file name and the line number to Claude for one hint.

Names in the blueprint hints:

* "Lecture 3" means LeanCourse25 Lecture 3. Part A of this guide quotes many of its examples.
* H1, T1 and T5 are later nodes of the project. You do not need them to write D1-D4.
  H1 is "Basic facts about points of hⁿ".
  T1 is "Products of upper triangular matrices".
  T5 is "Split an upper triangular matrix".
-/

/-!
### D1: Upper unipotent matrices Uₙ

Target in words: a real n × n matrix x is upper unipotent when x is upper triangular
and every diagonal entry is 1. Goldfeld calls these matrices x (Def. 1.2.3, p. 10).

Statement: Uₙ = { x : x is upper triangular and xᵢᵢ = 1 for all i }.

The blueprint suggests the name IsUpperUnipotent. You can choose another name.

Plan in mathematics: use the general plan at the top of Part C.

Hint 1 and Hint 2: this guide does not print them.
Show them one at a time in `blueprint.html` (see "When you are stuck").

Skills you need:

* Part A: "Write a predicate with def", "Combine conditions in a definition",
  "Read a Mathlib predicate", "Dot notation", "Indices in Fin n",
  "Unfold a definition to test it", "Prove an exists goal and an and goal".
* Part B: Drill 1, Drill 5.

Where you write it: in your own project file for the vocabulary nodes D1-D4,
in the folder `LeanCourse26/Projects/Iwasawa`.
`Warmup.lean` is for the warm-up nodes W1-W4.
If you have no file for D1-D4 yet, make one yourself, for example `Vocabulary.lean`.
Put `import Mathlib` and `open Matrix` at its top, as in `Warmup.lean`.
Do not write project code in this guide file or in `Playground.lean`.
-/

/-!
### D2: Normalized positive diagonals Yₙ

Target in words: a real n × n matrix y is in Yₙ when y = diagonal(y₁, …, yₙ),
every yᵢ > 0, and the last entry yₙ = 1.
These are Goldfeld's matrices y (Def. 1.2.3, p. 10).

Statement: Yₙ = { diagonal(y₁, …, yₙ) : yᵢ > 0 for all i, and yₙ = 1 }.

Note from the blueprint: Goldfeld writes the entries as products y₁y₂⋯yₙ₋₁, …, y₁, 1.
That is only a change of coordinates. The project can use the plain entries.

The blueprint suggests the name IsNormPosDiag. You can choose another name.

Plan in mathematics: use the general plan at the top of Part C.

Hint 1 and Hint 2: this guide does not print them.
Show them one at a time in `blueprint.html` (see "When you are stuck").

Skills you need:

* Part A: "Write a predicate with def", "Combine conditions in a definition",
  "Indices in Fin n", "The last index", "Diagonal matrices from a function",
  "Prove an exists goal and an and goal".
* Part B: Drill 3, Drill 6, Drill 7.

Where you write it: in the same project file as D1 (see D1).
-/

/-!
### D3: The generalized upper half-plane hⁿ

Target in words: hⁿ is the set of all products x·y with x ∈ Uₙ and y ∈ Yₙ.
For n = 2 this is the upper half-plane (Goldfeld, Def. 1.2.3 and Example 1.2.4, p. 10).

Statement: hⁿ = { x·y : x ∈ Uₙ, y ∈ Yₙ }.
Equivalently: upper triangular, all diagonal entries > 0, and the bottom-right entry is 1.

Note from the blueprint: the two descriptions agree, and H1 proves this.
Choose one description as the definition.
H1 is a later node, "Basic facts about points of hⁿ". You do not need H1 to write D3.

The blueprint suggests the name IsHn. You can choose another name.

Plan in mathematics: use the general plan at the top of Part C.

Hint 1 and Hint 2: this guide does not print them.
Show them one at a time in `blueprint.html` (see "When you are stuck").

Skills you need:

* Part A: "Build on another predicate", "Combine conditions in a definition",
  "Read a Mathlib predicate", "The last index", "Prove an exists goal and an and goal".
* Part B: Drill 3, Drill 6.

Where you write it: in the same project file as D1 and D2 (see D1).
-/

/-!
### D4: Scalar matrices Zₙ

Target in words: Zₙ is the set of the nonzero multiples of the identity matrix.
These matrices form the center of GL(n, ℝ) (Goldfeld, p. 9).

Statement: Zₙ = { δ·I : δ ∈ ℝ, δ ≠ 0 }.

The blueprint suggests the name IsScalar. You can choose another name.

Plan in mathematics: use the general plan at the top of Part C.

Hint 1 and Hint 2: this guide does not print them.
Show them one at a time in `blueprint.html` (see "When you are stuck").

Skills you need:

* Part A: "Write a predicate with def", "Combine conditions in a definition",
  "Scalar multiplication", "Prove an exists goal and an and goal".
  The skill "Scalar multiplication" ends with two `#check` lines.
  They show the statements of `Matrix.smul_mul` and `Matrix.mul_smul`.
* Part B: Drill 3, Drill 8.

Where you write it: in the same project file as D1, D2 and D3 (see D1).
-/

/-!
## Part D: Common errors

    Message in Lean               What it means                   What to do
    ----------------------------  ------------------------------  --------------------------------
    Unknown identifier `EvenFun`  Lean does not know this name.   Check the spelling. Put the def
                                  The name has a spelling error,  above its first use. Fix the
                                  or the file defines it further  first red error in the file
                                  down, or its definition has an  first.
                                  error.

    `Guide02.PartB.EvenFun` has   The file defines the same name  Rename one of the two names, or
    already been declared         two times in the same           delete one of the two blocks.
    (Lean shows the full name)    namespace.

    declaration uses `sorry`      A placeholder is still in the   This is normal while you work.
    (yellow warning)              definition or in the proof.     A finished definition or proof
                                                                  has no placeholder.

    unsolved goals                The proof ends, but a goal is   Put the cursor at the end of the
                                  still open.                     proof. Read the goal in the
                                                                  Infoview. Add the next tactic.

    No goals to be solved         A tactic runs after the proof   Delete the extra line. For
                                  is already complete.            example, simp can close a goal
                                                                  earlier than you expect.

    failed to synthesize ...      You wrote ⊤ in Fin n, but Lean  Add [NeZero n] to the inputs,
    Top (Fin n)                   does not know that n ≠ 0.       or use option A of the skill
                                                                  "The last index".

    Application type mismatch     You used Fin.last m as an       Use one index type everywhere:
    ... Fin (m + 1) ... Fin n     index of a matrix whose         option A or option B of the
                                  indices are in Fin n.           skill "The last index".

    Did not find an occurrence    rw cannot find the left side    Read the goal again. For
    of the pattern                of the lemma in the goal.       example, the lemma
                                                                  Matrix.diagonal_apply_eq fits
                                                                  only an entry (i, i). For an
                                                                  entry (i, j) with i ≠ j, use
                                                                  Matrix.diagonal_apply_ne.
-/

/-!
## Part E: Solutions of the drills

Open only after you tried.

These solutions are AI-written practice code. They are not project nodes.
Compare them with your own work in Part B.
Do not copy this code into a project file.
-/

namespace PartE

-- Drill 1.
def EvenFun (f : ℝ → ℝ) : Prop := ∀ x : ℝ, f (-x) = f x

example : EvenFun Real.cos := by
  unfold EvenFun
  -- `unfold` shows the ∀ statement. Goal:  ⊢ ∀ (x : ℝ), Real.cos (-x) = Real.cos x
  intro x
  -- `intro x` fixes one real number x. Goal:  ⊢ Real.cos (-x) = Real.cos x
  exact Real.cos_neg x
  -- The lemma Real.cos_neg x proves cos (-x) = cos x. No goals.

-- Drill 2.
example : ¬ EvenFun (fun x : ℝ ↦ x + 1) := by
  intro h
  -- ¬ P means P → False. So `intro h` gives h : EvenFun (fun x ↦ x + 1). Goal:  ⊢ False
  have h1 := h 1
  -- h 1 puts x = 1 into h. The Infoview shows
  --   h1 : (fun x ↦ x + 1) (-1) = (fun x ↦ x + 1) 1
  -- This means (−1) + 1 = 1 + 1, so 0 = 2. Lean does not put the numbers into the functions yet.
  norm_num at h1
  -- `norm_num at h1` puts the numbers into the functions and calculates 0 = 2. This is false.
  -- A false hypothesis closes the goal. No goals.

-- Drill 3.
def SeqBounded (u : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ n : ℕ, |u n| ≤ C

example : SeqBounded (fun n : ℕ ↦ Real.sin n) := by
  unfold SeqBounded
  -- Goal: there is a C such that |sin n| ≤ C for every natural number n.
  use 1
  -- `use 1` chooses C = 1. Goal: |sin n| ≤ 1 for every n.
  intro n
  -- `intro n` fixes one natural number n.
  exact Real.abs_sin_le_one n
  -- Real.abs_sin_le_one says |sin x| ≤ 1 for every real x.
  -- Lean changes the natural number n into a real number automatically. No goals.

-- Drill 4.
def MonoOrAnti (f : ℝ → ℝ) : Prop := Monotone f ∨ Antitone f

example : MonoOrAnti Real.exp := by
  unfold MonoOrAnti
  -- Goal:  ⊢ Monotone Real.exp ∨ Antitone Real.exp
  left
  -- `left` chooses the left side of ∨. Goal:  ⊢ Monotone Real.exp
  exact Real.exp_monotone
  -- Real.exp_monotone says that exp is monotone. No goals.

-- Drill 5a.
def SymmMat (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop := ∀ i j : Fin 3, A i j = A j i

example : SymmMat 0 := by
  unfold SymmMat
  -- Goal:  ⊢ ∀ (i j : Fin 3), 0 i j = 0 j i
  intro i j
  -- Goal: the entry (i, j) of the zero matrix equals the entry (j, i).
  simp
  -- Every entry of the zero matrix is 0. `simp` knows this from the lemma Matrix.zero_apply.
  -- No goals.

-- Drill 5b.
example : (0 : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by
  exact Matrix.isSymm_zero
  -- .IsSymm finds Matrix.IsSymm, because 0 has a Matrix type here.
  -- Matrix.isSymm_zero is the Mathlib lemma for the zero matrix.

-- Drill 6a.
#eval (Fin.last 4 : Fin 5)
-- The result is 4.
#eval ![(10 : ℕ), 20, 30] (Fin.last 2)
-- The result is 30. Lean counts from 0, so index 2 is the third entry.

-- Drill 6b.
example (m : ℕ) : (Fin.last m : ℕ) = m := by
  exact Fin.val_last m
  -- Fin.val_last is a lemma in Lean core.

-- Drill 6c.
example (n : ℕ) [NeZero n] : ((⊤ : Fin n) : ℕ) = n - 1 := by
  exact Fin.val_top n
  -- Fin.val_top is a lemma in Mathlib.
  -- Without [NeZero n], Lean cannot find ⊤ in Fin n, because Fin 0 is empty.

-- Drill 7a.
#eval Matrix.diagonal ![(2 : ℤ), 3, 5]
-- The result is !![2, 0, 0; 0, 3, 0; 0, 0, 5].

-- Drill 7b.
example : Matrix.diagonal ![(2 : ℝ), 3, 5] 1 1 = 3 := by
  simp
  -- `simp` uses Matrix.diagonal_apply_eq, because this lemma has @[simp].
  -- Then `simp` reads entry 1 of the vector, which is 3. No goals.

-- Drill 7c.
example (d : Fin 3 → ℝ) : Matrix.diagonal d 0 2 = 0 := by
  apply Matrix.diagonal_apply_ne
  -- `apply` leaves the goal  ⊢ 0 ≠ 2  in Fin 3.
  decide
  -- `decide` checks this goal by calculation. No goals.

-- Drill 8a.
example (v : Fin 3 → ℝ) (i : Fin 3) : ((2 : ℝ) • v) i = v i + v i := by
  simp only [Pi.smul_apply, smul_eq_mul]
  -- Pi.smul_apply moves the entry inside: (2 • v) i = 2 • v i.
  -- smul_eq_mul changes • between two numbers into *. Goal:  ⊢ 2 * v i = v i + v i
  ring
  -- `ring` proves 2 · v i = v i + v i. No goals.

-- Drill 8b.
example (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    ((5 : ℝ) • A) i j = 5 * A i j := by
  rw [Matrix.smul_apply, smul_eq_mul]
  -- Matrix.smul_apply moves the entry inside: (5 • A) i j = 5 • A i j.
  -- smul_eq_mul changes • into *. Then `rw` closes the goal with rfl. No goals.

end PartE

/-!
## Part F: The Lean hints of your project nodes

Read these hints only when you are stuck on a project node.
Read Hint 1 first. Try the next step yourself. Read Hint 2 only if you are still stuck.
The hints come from the blueprint. They name Mathlib lemmas and tactics. They are not proofs.

### D1: Upper unipotent matrices Uₙ

Hint 1: Define a predicate on `Matrix (Fin n) (Fin n) ℝ` as a conjunction of two properties. Reuse
`Matrix.IsUpperTriangular` for the first part.

Hint 2: A predicate is a function to `Prop` (Lecture 3). Test the definition at once: state that the
identity matrix satisfies it.

### D2: Normalized positive diagonals Yₙ

Hint 1: The last index needs n ≥ 1. One option: use `Fin (m + 1)` with the index `Fin.last m`. The
other option: assume `[NeZero n]` and use the index ⊤ : Fin n, whose value is n − 1 (`Fin.val_top`).
`Fin.last` does not work for Fin n.

Hint 2: Describe the matrix by its entry function v : Fin n → ℝ and use `Matrix.diagonal v`. The
conditions are then statements about v.

### D3: The generalized upper half-plane hⁿ

Hint 1: Choose the definition. Option A follows Goldfeld (there exist x and y). Option B uses the
property (upper triangular, positive diagonal, last entry 1). Option B is easier to use in proofs.

Hint 2: Whichever option you choose, the other one becomes a lemma (H1). It needs T1 and T5.

### D4: Scalar matrices Zₙ

Hint 1: Describe d ∈ Zₙ by a real number δ ≠ 0 with d = δ • 1. This is often easier than a set of
matrices.

Hint 2: Scalar matrices commute with every matrix: `Matrix.smul_mul` and `Matrix.mul_smul` move the
scalar.

-/
end Guide02
