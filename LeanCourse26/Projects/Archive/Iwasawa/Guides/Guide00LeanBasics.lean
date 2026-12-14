-- Guide 00: Lean basics for this project
-- AI-written study guide (Claude Code, 2026-10-21). It contains worked examples from the
-- LeanCourse lectures, drills and their solutions. It contains no Lean statement or proof of a
-- project node. Han writes all project code in the project files.
import Mathlib

open Real

namespace Guide00

/-!
# Guide 00: Lean basics for this project

This guide teaches the first Lean skills for the Iwasawa project.
The guide is self-contained. You do not need to open another file to learn these skills.

Course policy (syllabus, page 2, Generative AI Policy):
* You may ask an AI about Lean concepts and tactics. You may ask an AI for a hint.
* You must not ask an AI for a complete proof.
* You write all project work that you hand in.

This guide contains no Lean statement and no Lean proof of a project node.
Han writes every theorem, definition and proof of the project.

## What you can do after this guide

* You can name the parts of a Lean file: comments, `import` lines and `open` lines.
* You can write a statement with `example` or `theorem`. You can end it with `:= by sorry`.
* You can read the Infoview: the hypotheses above the `⊢` sign and the goal after it.
* You can use the first tactics `rw`, `ring`, `exact`, `intro` and `apply`.
  You can say how each tactic changes the goal.
* You can find a lemma with `#check`, `exact?` and `apply?`.
* You can type Unicode symbols. Unicode symbols are special characters, such as ℝ and →.

## How to use this file

1. Read this file from top to bottom.
2. Put the cursor on a line and read the Infoview.
   The Infoview is the panel on the right side of VS Code.
3. In Part B, replace each `sorry` with your own tactics.
4. Compare your proof with Part E only after you tried.
5. In Part C, read a hint only when you are stuck.
6. Do not hand in this file. It is practice, not project work.

The parts of this file:
* "Words and symbols" explains the words and the symbols of this guide.
* Part A shows worked examples from the lectures, with remarks.
* Part B has drills for practice.
* Part C describes the project node that this guide prepares. Part C contains no Lean code.
* Part D lists common error messages.
* Part E has the solutions of the drills.
-/

/-!
## Words and symbols

These words come back in every section.
* Lean is a language for mathematics. Lean checks every step of a proof.
* Mathlib is the large library of mathematics for Lean. It contains definitions and lemmas.
* A lemma is a proved statement with a name, for example `mul_comm`.
* VS Code is the program in which you write Lean files.
* A type tells what kind of object a thing is. `x : ℝ` means "x is a real number".
* A variable is a name for an object, for example x in `x : ℝ`.
* A hypothesis is a fact that you can use in a proof. It has a name, for example `h`.
* The goal is the statement that you must still prove.
* A tactic is a command that changes the goal, for example `rw` or `ring`.
* The Infoview is the panel on the right side of VS Code. It shows the hypotheses and the goal.
* The blueprint is the plan of the project, in the file blueprint.html.
  It divides the project into steps.
* A project node is one step of the blueprint. Each node has a short name, such as W1 or M9.

To type a symbol, type a backslash, then the letters in the table, then a space.
VS Code then replaces the letters with the symbol.

```text
Lean             Meaning                                         How to type it in VS Code
---------------  ----------------------------------------------  -----------------------------------
--               A comment until the end of the line. Lean       Type two dashes.
                 ignores it.
/ then -         A comment over several lines. It starts with    Type the signs without a space.
                 the sign / and directly after it the sign -.
                 It ends with the sign - and directly after it
                 the sign /. Lean ignores the text between.
/ then - then !  A comment for a section heading. It starts      Type the signs without a space.
                 with the signs /, - and !, with no space
                 between them. It ends like a comment over
                 several lines. Each part of this file starts
                 with one.
/ then - then -  A documentation comment. It stands directly     Type the signs without a space.
                 above a definition and describes it. Part A
                 has two.
import           Load a part of a library. "import Mathlib"      Type the word.
                 loads all of Mathlib.
open             Use short names. A namespace is the first part  Type the word.
                 of a long name, such as Real in Real.exp.
                 After "open Real", you can write exp.
namespace, end   "namespace Guide00" puts the names of this      Type the words.
                 file into the namespace Guide00. "end Guide00"
                 closes it. So the names of this file cannot
                 clash with names in other files.
variable         Declares variables for the commands that        Type the word.
                 follow it.
section, end     A section limits the variables of a "variable"  Type the words.
                 line. After "end", these variables do not
                 exist.
example          A statement with a proof, but without a name.   Type the word.
theorem, lemma   A statement with a proof and a name. The two    Type the words.
                 words mean the same.
def              A definition: a name for a new object.          Type the word.
:                "has type". "h : a = b" means "h is a proof of  Type the colon.
                 a = b".
:=               "is given by". After the statement, the proof   Type a colon and an equals sign.
                 starts here.
by               "The proof uses tactics." The tactics follow,   Type the word.
                 2 spaces in from the left.
sorry            A hole in a proof. Lean accepts it and shows a  Type the word.
                 warning.
rw, ring, ...    The first tactics: rw, ring, ring_nf, rfl,      Type the word.
                 exact, assumption, intro, apply and done. Part
                 A explains them.
⊢                The goal sign in the Infoview. The goal is      \vdash (you seldom type it)
                 after it.
ℝ                The real numbers.                               \R
ℕ                The natural numbers 0, 1, 2, ...                \N
ℤ                The integers ..., -1, 0, 1, ...                 \Z
Prop             The type of all statements.                     Type the word.
→                "if ... then ..." between statements. Between   \to or \r
                 types, a function: ℕ → ℝ.
←                In rw [← h]: use the equation h from right to   \l or \<-
                 left.
↦                "maps to" in a function: fun x ↦ x + 1.         \mapsto
∘                Composition of functions: f ∘ u means "first    \o or \comp
                 u, then f".
₀                A subscript zero in a name, as in x₀.           \0
∀                "for all".                                      \forall or \all
∃                "there exists".                                 \ex or \exists
≠                "is not equal to".                              \ne
≤                "is less than or equal to".                     \le
≥                "is greater than or equal to".                  \ge
ε, δ             The Greek letters epsilon and delta.            \e and \de
⟨ ⟩              Angle brackets. "obtain ⟨x, hx⟩ := h" splits    \< and \>
                 the hypothesis h into its parts.
|x|              The absolute value of x.                        Type the key |. On a German
                                                                 keyboard, press AltGr and the <
                                                                 key.
^                A power. Write a ^ 2 for a².                    Type ^. On a German keyboard, press
                                                                 ^ and then the space bar.
·                A focus dot. It starts the proof of one goal    \. or \cdot
                 when there are several goals. In the
                 mathematics text, a·b means a product. In
                 Lean, write a * b.
ᵀ                The transpose of a matrix. The rows of the      \^T
                 matrix become the columns of its transpose.
                 It needs "open Matrix".
π                The number pi. It needs "open Real".            \pi
#check           Show the type of a name or of a statement.      Type it.
#eval            Calculate a value and show it.                  Type it.
exact?, apply?   Ask Lean to search Mathlib for a lemma that     Type them.
                 fits the goal.
```
-/

/-!
## Part A: Learn from the lectures

Each skill below starts with a comment. The comment gives the source of each example.
It also says what the examples show. Then the complete examples follow as Lean code.
Lean checks this code. So you can put the cursor on each line and read the Infoview.

How to read the remarks:
* A remark is a line that starts with `--`. Lean ignores it.
* A remark next to a tactic says what the tactic does.
* A remark with the sign `⊢` shows the goal at that point, as the Infoview shows it.
* A remark shows a hypothesis only when it is new or when it changes.
* "No goals" means that the proof is complete.

Sources:
* LeanCourse26 is the current course, in the folder `LeanCourse26`.
* LeanCourse25 is the course of last year, in the folder `../LeanCourse25`.
* The line numbers of LeanCourse25 are the line numbers of the official course files:
  upstream/master, commit a6bf37f of github.com/fpvandoorn/LeanCourse25.
  A commit is a saved version of the files in Git.
  Your own copy of LeanCourse25 has local changes in some lecture files,
  for example in Lecture 2 and in Lecture 4.
  So a line number in your copy can be different.
  In your copy, Lecture 1 has the same line numbers.
  In Lecture 2, the line numbers up to 246 are the same. Add 9 to the line numbers 332-378.
  In Lecture 4, add 23 to the line numbers 263-327, and add 24 to the line numbers 385-387.
  This file copies no line that your local changes edited.
* Some lecture lines are comments that start with `--`. This file keeps them.
* The text "(adapted: ...)" marks each change from the lecture text.

The Infoview can show small differences from the remarks.
For example, it can show `fun x => x` in place of `fun x ↦ x`. The meaning is the same.
-/

/-!
### Skill: Parts of a Lean file

Source: LeanCourse26 Assignment 1, lines 1-5, and LeanCourse26 Lecture 2, lines 84-85.

The first five lines of LeanCourse26 Assignment 1 are:

    -- Name: <insert your name here>
    import Mathlib.Analysis.Complex.Exponential
    import Mathlib.Algebra.Group.Commutator

    open Real

* Line 1 is a comment. Lean ignores the text after `--`. You write your name here.
* Line 2 has `import`. It loads the Mathlib file about the exponential function.
* Line 3 has `import`. It loads the Mathlib file about commutators in groups.
* Line 4 is an empty line. Lean ignores it.
* Line 5 has `open Real`. After this line, you can write `exp` in place of `Real.exp`.

The `import` lines come before all other commands. Only comments can stand above them.
So this file shows the lines above only as text.

The top of this file has the same parts:
* Lines 1-4 are comments.
* Line 5 is `import Mathlib`. This line loads all of Mathlib.
* Line 7 is `open Real`. So this file can write `exp`, `sin` and `π`.
* Line 9 is `namespace Guide00`. The last line of the file is `end Guide00`.

Your project file Warmup.lean has `import Mathlib` and `open Matrix`.
`open Matrix` gives short matrix names and the transpose sign `ᵀ`.

The example below shows a second form of `open`: `open Real in`.
This form opens the namespace only for the next command.
The lecture needs it for π, because the lecture opens only four names of Real
(LeanCourse26 Lecture 2, line 5).
This file opens all of Real at line 7. So here the line `open Real in` changes nothing.
-/

-- Source: LeanCourse26 Lecture 2, lines 84-85.
open Real in
#check fun x : ℝ ↦ x < π
-- The Infoview shows: fun x ↦ x < π : ℝ → Prop
-- So this function takes a real number and gives a statement.

/-!
### Skill: Write a statement with example

Source: LeanCourse26 Lecture 2, lines 173-176, and LeanCourse25 Lecture 2, lines 189-196.

The keyword `example` starts a statement without a name.
A keyword is a word with a fixed meaning in Lean, such as `example` or `theorem`.
Every statement has these parts:

    example   (a b c d e : ℝ) (h : a = b + c) (h' : e = d - b)   :      a + e = d + c   :=  by
    keyword   variables and hypotheses, each in parentheses      colon  claim           proof

In mathematics, the first example below says:
"Let a, b, c, d, e ∈ ℝ with a = b + c and e = d − b. Then a + e = d + c."
* `(a b c d e : ℝ)` means "let a, b, c, d, e be real numbers".
* `(h : a = b + c)` is a hypothesis with the name `h`.
* `(h' : e = d - b)` is a second hypothesis. Read the name as "h prime".
* The colon before the claim says "the claim follows".
* The 4 spaces at the start of the second line show that the statement continues.
* `:= by` says "a proof with tactics follows".
-/

-- Source: LeanCourse26 Lecture 2, lines 173-176.
example (a b c d e : ℝ) (h : a = b + c) (h' : e = d - b) :
    a + e = d + c := by
  -- a b c d e : ℝ
  -- h : a = b + c
  -- h' : e = d - b
  -- ⊢ a + e = d + c
  -- `rw [h, h']` replaces a with b + c. Then it replaces e with d - b.
  rw [h, h']
  -- ⊢ b + c + (d - b) = d + c
  -- `ring` proves this equation with the usual rules of +, - and multiplication.
  -- The skill "Calculate with ring" explains `ring`.
  ring
  -- No goals.

/-!
The next three examples are from LeanCourse25 Lecture 2.
* The first example has variables, but no hypotheses.
* The second and the third example have no variables.
  Their colon comes directly after `example`.
* Lean reads `2 + 2 = 4` as a statement about natural numbers.
  To make the numbers real numbers, write `(2 : ℝ)`. This tells Lean the type of the number.
-/

-- Source: LeanCourse25 Lecture 2, lines 189-191.
example (a b c : ℝ) : a * b + c = a * b + c := by
  -- ⊢ a * b + c = a * b + c
  -- `rfl` proves an equation when the two sides are the same.
  rfl
  -- No goals. `done` checks that no goal is left. It does not change anything.
  done

-- Source: LeanCourse25 Lecture 2, line 194.
example : 2 + 2 = 4 := by rfl
-- Here the whole proof is on one line, after `by`.
-- Lean calculates 2 + 2 in ℕ and gets 4. So the two sides are the same.

-- Source: LeanCourse25 Lecture 2, lines 195-196.
example : (2 : ℝ) + (2 : ℝ) = (4 : ℝ) := by
  -- ⊢ 2 + 2 = 4   (here 2 and 4 are real numbers)
  -- `norm_num` proves calculations with concrete numbers.
  norm_num
  -- No goals.

/-!
### Skill: Give a statement a name with theorem or lemma

Source: LeanCourse25 Lecture 2, lines 205-207; LeanCourse25 Lecture 4, lines 316-327;
LeanCourse25 Lecture 1, lines 52-82.

`theorem` and `lemma` start a statement with a name. The two words mean the same.
Mathlib makes `lemma` a second word for `theorem`.
With a name, a later proof can use the result.
An `example` has no name. So no later proof can use it.
Your project file asks for a `theorem`.
Give it a clear name in lower case with underscores, like the Mathlib names.

This skill has three examples:
1. A short lemma with a name.
2. A lemma with a name. A later example uses this name.
3. A long lemma from the first lecture. It uses two definitions from the same lecture.
-/

-- Source: LeanCourse25 Lecture 2, lines 205-207.
-- (adapted: the lecture calls this lemma foo. This file also has the lemma foo of
--  Lecture 1, below. So this lemma has the name foo_ring here.)
lemma foo_ring (a b : ℝ) : a * (a + b) = a^2 + a*b := by
  -- ⊢ a * (a + b) = a ^ 2 + a * b
  -- `ring` expands the left side and compares the two sides.
  ring
  -- No goals.
  done

/-!
The next lemma has its variables in curly brackets: `{a b c : ℝ}`.
Curly brackets make the variables implicit.
An implicit variable is a variable that Lean finds by itself when you use the lemma.
The lecture says that `rw? at h` found the first step.
The skill "Search with exact? and apply?" explains `rw?`.

`rw` can also use an "if and only if" lemma.
Then it replaces the statement on the left side with the statement on the right side.
-/

-- Source: LeanCourse25 Lecture 4, lines 321-324.
lemma cancel_addition {a b c : ℝ} (h : a + b = a + c) : b = c := by
  -- h : a + b = a + c
  -- ⊢ b = c
  -- `add_left_cancel_iff` is the Mathlib lemma "a + b = a + c if and only if b = c".
  -- `rw [add_left_cancel_iff] at h` uses this lemma to change the hypothesis h.
  rw [add_left_cancel_iff] at h -- found by `rw? at h`
  -- h : b = c
  -- ⊢ b = c
  -- `assumption` closes the goal with a hypothesis that is the goal, here h.
  assumption
  -- No goals.
  done
-- Note: LeanCourse26 Assignment 1 (line 287) has an exercise with this statement,
-- for a ring R in place of ℝ.
-- That exercise has a restriction: use `calc` and the ring axioms, and do not use `ring`.
-- (`calc` writes a proof as a chain of equations. Assignment 1 teaches it.)
-- This lecture proof does not meet the restriction. Do that exercise yourself.

-- Source: LeanCourse25 Lecture 4, lines 326-327.
example {b c : ℝ} (h : 2 + b = 2 + c) : b = c := by
  -- ⊢ b = c
  -- `cancel_addition h` uses the lemma above. Lean finds a = 2 by itself.
  exact cancel_addition h
  -- No goals.

/-!
The last example of this skill is the first example of the course.
It needs two definitions from the same lecture. This file copies them.
The keyword `def` starts a definition. A definition gives a name to a new object.
* `SequenceHasLimit u l` means: the sequence u converges to l.
* `ContinuousAtPoint f x₀` means: the function f is continuous at x₀.
* `|x|` is the absolute value of x.
* `∀ ε > 0, ...` means `∀ ε, ε > 0 → ...`.

The proof uses tactics that later guides explain in more detail:
`unfold`, `intro`, `obtain`, `use`, `have` and `assumption`.
Here, read the remarks. They say how the goal changes.
In this proof, the comments of the lecture stand above the tactics.
The remarks of this guide stand below the tactics.
-/

-- Source: LeanCourse25 Lecture 1, lines 52-54.
/-- The sequence `u` of real numbers converges to `l`. -/
def SequenceHasLimit (u : ℕ → ℝ) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |u n - l| < ε

-- Source: LeanCourse25 Lecture 1, lines 56-58.
/-- The function`f : ℝ → ℝ` is continuous at `x₀`.-/
def ContinuousAtPoint (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| < δ → |f x - f x₀| < ε

-- Source: LeanCourse25 Lecture 1, lines 60-82.
lemma foo (f : ℝ → ℝ) (u : ℕ → ℝ) (x₀ : ℝ)
    (hu : SequenceHasLimit u x₀)
    (hf : ContinuousAtPoint f x₀) :
    SequenceHasLimit (f ∘ u) (f x₀) := by
  unfold SequenceHasLimit
  -- `unfold` replaces the name SequenceHasLimit in the goal with its definition.
  -- ⊢ ∀ ε > 0, ∃ N, ∀ n ≥ N, |(f ∘ u) n - f x₀| < ε
  -- let ε > 0 be arbitrary
  intro (ε : ℝ) (hε : ε > 0)
  -- New variable ε : ℝ and new hypothesis hε : ε > 0.
  -- ⊢ ∃ N, ∀ n ≥ N, |(f ∘ u) n - f x₀| < ε
  -- use the fact that f is continuous at x₀ to find a δ > 0
  -- such that ∀ x, |x - x₀| < δ → |f x - f x₀| < ε
  obtain ⟨δ : ℝ, hδ : δ > 0,
    h : ∀ x, |x - x₀| < δ → |f x - f x₀| < ε⟩ := hf ε hε
  -- `hf ε hε` is a proof of: ∃ δ > 0, ∀ x, |x - x₀| < δ → |f x - f x₀| < ε.
  -- `obtain` splits this proof into three parts: a new variable δ : ℝ and two new hypotheses, hδ
  -- and h.
  -- The goal does not change.
  -- use the fact that u has limit x₀ to find an N such that
  -- ∀ n ≥ N, |u n - x₀| < δ
  obtain ⟨N : ℕ, hN : ∀ n ≥ N, |u n - x₀| < δ⟩ := hu δ hδ
  -- New variable N : ℕ and new hypothesis hN. The goal does not change.
  -- we claim that this N works
  use N
  -- `use N` chooses N for "there exists N" in the goal.
  -- ⊢ ∀ n ≥ N, |(f ∘ u) n - f x₀| < ε
  -- so let n ≥ N be arbitrary
  intro (n : ℕ) (hn : n ≥ N)
  -- New variable n : ℕ and new hypothesis hn : n ≥ N.
  -- ⊢ |(f ∘ u) n - f x₀| < ε
  -- by hN, we know that |u_n - x₀| < δ
  have : |u n - x₀| < δ := hN n hn
  -- `have` adds the hypothesis this : |u n - x₀| < δ. Its proof is hN n hn.
  have : |f (u n) - f x₀| < ε := h (u n) this
  -- `have` adds a second hypothesis with the name this.
  -- The Infoview now shows the first one as this✝.
  -- unfold Function.comp
  assumption
  -- The line `-- unfold Function.comp` is a comment in the lecture. Lean does not run it.
  -- (f ∘ u) n means f (u n). So the last hypothesis is the goal.
  -- `assumption` closes the goal with it.
  -- No goals.

/-!
### Skill: Read the Infoview

Source: LeanCourse26 Lecture 2, lines 35-40; LeanCourse26 Assignment 1, lines 82-86;
LeanCourse25 Lecture 2, lines 237-241.

LeanCourse26 Lecture 2 says this about the Infoview:
* You write the code in the left part of the window.
* Lean checks the file while you type.
* Lean shows its output in the Infoview, the panel on the right.
* You can close the Infoview. The `∀` button at the top right of the window opens it again.

The tactic state is the list of hypotheses and the goal at the cursor.
Use this procedure to read the Infoview:
1. Put the cursor in a proof, at the end of a tactic line.
2. Find the tactic state in the Infoview.
3. Read each line above `⊢`. Each line has one or more names, a colon and a type.
4. Read the line after `⊢`. This is the goal.
5. If the Infoview shows "No goals", the proof is complete.

LeanCourse26 Assignment 1 gives two more tips:
* Put the cursor between `h` and `h'` in `rw [h, h']`.
  The Infoview then shows the state after `rw [h]` only.
* Green marks new parts of the tactic state. Red marks parts that the next step changes.

Errors and warnings also show in the Infoview, below the tactic state.

The example below changes a hypothesis and the goal.
Put the cursor at the end of each line and compare the Infoview with the remarks.
-/

-- Source: LeanCourse25 Lecture 2, lines 237-241.
example (a b c d : ℝ) (h : a = b + c) (h' : b = 0) : a + d = d + c + b := by
  -- The Infoview shows this tactic state:
  --   a b c d : ℝ
  --   h : a = b + c
  --   h' : b = 0
  --   ⊢ a + d = d + c + b
  -- Variables of the same type share one line, for example `a b c d : ℝ`.
  -- `rw [h'] at h ⊢` replaces b with 0 in h and in the goal.
  -- The sign `⊢` after `at` means "the goal".
  rw [h'] at h ⊢
  --   a b c d : ℝ
  --   h : a = 0 + c
  --   h' : b = 0
  --   ⊢ a + d = d + c + 0
  -- `rw [h]` replaces a with 0 + c in the goal.
  rw [h]
  --   ⊢ 0 + c + d = d + c + 0
  -- `ring` proves the equation.
  ring
  -- No goals.
  done

/-!
### Skill: Leave a hole with sorry

Source: LeanCourse26 Assignment 1, lines 40-46.

`sorry` stands for a proof that you do not know yet.
Lean accepts it and closes the goal without a proof.
Lean then shows the warning: declaration uses `sorry`.
A declaration is a statement with its proof, such as an `example` or a `theorem`.
VS Code marks the declaration with a yellow wavy line.
The rest of the file still works. So you can write a statement first and prove it later.
A finished project file must not contain `sorry`.

LeanCourse26 Assignment 1 has an exercise of this form (lines 45-46):

    example (a b : ℝ) : (a+b)^2 = a^2 + 2*a*b + b^2 := by
      sorry

The comment above it (lines 40-43) tells you to replace `sorry` with a proof.
It also says: when the proof is complete, the Infoview shows "No goals".

The tactic state before `sorry`:

    a b : ℝ
    ⊢ (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2

After `sorry`: no goals, and the warning: declaration uses `sorry`.
Lean shows `a^2` as `a ^ 2`. The spaces do not change the meaning.

The method, with the first example of the skill "Write a statement with example":
1. Write the statement first. End it with `:= by` and `sorry`.
   (adapted: the lecture proof is replaced by `sorry` in this text.)

       example (a b c d e : ℝ) (h : a = b + c) (h' : e = d - b) :
           a + e = d + c := by
         sorry

2. Make sure that Lean shows only the yellow warning and no red error.
3. Put the cursor after `by`. Read the variables, the hypotheses and the goal in the Infoview.
4. Replace `sorry` with tactics, one line at a time.
   The lecture proof is `rw [h, h']` and then `ring`.

This file has `sorry` only in Part B. Each drill in Part B starts with `sorry`.
Go to Drill 1 and look at the yellow warning there.
-/

/-!
### Skill: Rewrite with rw

Source: LeanCourse26 Assignment 1, lines 65-80; LeanCourse25 Lecture 2, lines 243-246;
LeanCourse26 Lecture 2, lines 199-205.

`rw [h]` needs an equation `h`. It finds the left side of `h` in the goal.
Then it replaces the left side with the right side.
* `rw [← h]` replaces the right side of `h` with the left side.
* `rw [h] at h2` rewrites in the hypothesis `h2`, not in the goal.
* `rw [h1, h2]` does two rewrites: first with `h1`, then with `h2`.
* `rw` can also use a lemma, such as `add_zero`, in place of a hypothesis.
After a rewrite, `rw` closes the goal by itself when the two sides are the same.

LeanCourse26 Assignment 1 (lines 70-74) tells you how to read the first step below.
(adapted: a shorter form of the assignment text, without quotation marks.)
To prove a + e = d + c, it is enough to prove b + c + e = d + c, because h says a = b + c.
-/

-- Source: LeanCourse26 Assignment 1, lines 65-68.
example (a b c d e : ℝ) (h : a = b + c) (h' : b = d - e) : a + e = d + c := by
  -- ⊢ a + e = d + c
  -- `rw [h]` replaces each a in the goal with b + c.
  rw [h]
  -- ⊢ b + c + e = d + c
  -- `rw [h']` replaces each b in the goal with d - e.
  rw [h']
  -- ⊢ d - e + c + e = d + c
  -- `ring` proves the remaining equation.
  ring
  -- No goals.

-- Source: LeanCourse26 Assignment 1, lines 78-80.
example (a b c d e : ℝ) (h : a = b + c) (h' : b = d - e) : a + e = d + c := by
  -- One `rw` does the two rewrites of the example above.
  -- Put the cursor between `h` and `h'` to see the state between the two rewrites.
  rw [h, h']
  -- ⊢ d - e + c + e = d + c
  ring
  -- No goals.

/-!
The next example uses only `rw`. It rewrites with hypotheses and with three Mathlib lemmas:
* `add_zero x : x + 0 = x`
* `zero_add x : 0 + x = x`
* `add_comm x y : x + y = y + x`
An argument is a value that you give to a function or to a lemma.
The arguments in the proof, such as `(d + c)` in `add_zero (d + c)`, tell `rw` where to rewrite.
-/

-- Source: LeanCourse25 Lecture 2, lines 243-246.
example (a b c d : ℝ) (h : a = b + c) (h' : b = 0) : a + d = d + c + b := by
  -- ⊢ a + d = d + c + b
  -- The list has six rewrites. The goal after each rewrite is:
  --   h'               ⊢ a + d = d + c + 0
  --   add_zero (d + c) ⊢ a + d = d + c
  --   h                ⊢ b + c + d = d + c
  --   h'               ⊢ 0 + c + d = d + c
  --   zero_add c       ⊢ c + d = d + c
  --   add_comm d c     ⊢ c + d = c + d
  -- The last goal has two equal sides. So `rw` closes it by itself.
  rw [h', add_zero (d + c), h, h', zero_add c,
    add_comm d c]
  -- No goals.
  done

-- Source: LeanCourse26 Lecture 2, lines 199-205.
/- You can use `rw [← h]` to rewrite backwards. -/

example (a b c : ℝ) (h : a + 1 = b) (h' : a + b = c) :
    c * 2 = a * 4 + 2 := by
  -- ⊢ c * 2 = a * 4 + 2
  -- `← h'` replaces c, the right side of h', with a + b.
  -- Then `← h` replaces b, the right side of h, with a + 1.
  rw [← h', ← h]
  -- ⊢ (a + (a + 1)) * 2 = a * 4 + 2
  -- rw [← h] at h'
  -- The line above is a comment in the lecture. It shows a second way: rewrite in h' first.
  ring
  -- No goals.

/-!
### Skill: Calculate with ring

Source: LeanCourse26 Lecture 2, lines 131-151.
LeanCourse25 Lecture 2, lines 200-218, has the first three examples too.

A commutative ring is a number system with +, − and multiplication, where the usual rules hold.
ℝ is an example.
`ring` proves an equation that follows from these rules only.
`ring` works with +, −, multiplication and powers with natural exponents.
It can do only simple steps with division. It never uses a fact such as `b ≠ 0`.
`ring` does not use your hypotheses (LeanCourse26 Assignment 1, lines 88-89).
If the goal needs a hypothesis, use `rw` with it first, and then `ring`.

`rfl` proves an equation when the two sides are the same, possibly after Lean unfolds
definitions. In the third example below, the brackets are different. So `rfl` fails there.

Lines 149-151 of the lecture show a false claim: (ab)c = (ab)³.
There, `ring_nf` writes both sides in a normal form. A normal form is a fixed standard form.
`ring_nf` cannot prove the false claim. So the goal stays open.
The lecture closes the goal with `sorry`. This file does not copy that example,
because this file has `sorry` only in Part B. Drill 2 shows you the messages of a failed `ring`.

Lean does not show brackets that it does not need. So `(a * b) * c` shows as `a * b * c`
(LeanCourse26 Assignment 1, lines 48-53).
-/

-- Source: LeanCourse26 Lecture 2, lines 138-139.
example (a b : ℝ) : a * (a + b) = a^2 + a*b := by
  -- ⊢ a * (a + b) = a ^ 2 + a * b
  ring
  -- No goals.

-- Source: LeanCourse26 Lecture 2, lines 142-143.
example (a b c : ℝ) : (a * b) * c = b * (a * c) := by
  -- ⊢ a * b * c = b * (a * c)
  ring
  -- No goals.
-- Note: LeanCourse26 Assignment 1 (line 139) has an exercise with this statement.
-- That exercise has a restriction: use `rw` only.
-- This lecture proof uses `ring`. So it does not meet the restriction. Do that exercise yourself.

-- Source: LeanCourse26 Lecture 2, lines 145-147.
example (a b c : ℝ) : (a * b) * c = a * (b * c) := by
  -- ⊢ a * b * c = a * (b * c)
  -- rfl fails
  ring
  -- The line `-- rfl fails` is a comment in the lecture.
  -- No goals.

/-!
### Skill: Close the goal with exact

Source: LeanCourse26 Assignment 1, lines 200-207; LeanCourse25 Lecture 4, lines 385-387.

`exact` proves the current goal with an explicit proof term (Assignment 1, line 200).
A proof term is an expression whose type is a statement. It is a proof of that statement.
A hypothesis name, such as `h`, is the simplest proof term.
`exact h` works only when the type of `h` is the goal. Otherwise Lean reports `Type mismatch`.
A lemma with its arguments is also a proof term, for example `le_refl x`.
-/

-- Source: LeanCourse26 Assignment 1, lines 203-207.
example (a b c d : ℝ) (h : c = b + d*a) (h' : b = d + a) : c = d + a + d*a := by
  -- h : c = b + d * a
  -- ⊢ c = d + a + d * a
  -- `rw [h'] at h` replaces b with d + a inside h. The goal does not change.
  rw [h'] at h
  -- h : c = d + a + d * a
  -- ⊢ c = d + a + d * a
  -- Our assumption `h` is now exactly what we have to prove
  exact h
  -- `exact h` closes the goal with h.
  -- No goals. `done` checks that no goal is left.
  done

/-!
LeanCourse25 Lecture 4 proves x ≤ x in three ways.
`le_refl` is the Mathlib lemma `le_refl a : a ≤ a`.
-/

-- Source: LeanCourse25 Lecture 4, line 385.
example (x : ℝ) : x ≤ x := by exact le_refl x
-- `le_refl x` is a proof of x ≤ x. This is the goal. So `exact` closes it.

-- Source: LeanCourse25 Lecture 4, line 386.
example (x : ℝ) : x ≤ x := by apply le_refl
-- `apply le_refl` works backwards. The skill "Work backwards with apply" explains `apply`.

-- Source: LeanCourse25 Lecture 4, line 387.
example (x : ℝ) : x ≤ x := by rfl
-- `rfl` also proves x ≤ x. Mathlib marks the lemma `le_refl` with the attribute `@[refl]`.
-- The `rfl` tactic can use each lemma with this mark. So `rfl` works for ≤, not only for =.

/-!
### Skill: Assume with intro

Source: LeanCourse26 Lecture 2, lines 324-330; LeanCourse25 Lecture 2, lines 332-345.

`p → q` is an implication: "if p, then q".
`p → s → q` means `p → (s → q)`: "if p, then (if s, then q)".
To prove an implication, use `intro` to assume the "if" part.
You can write `intro hs hp` without the types, or `intro (hs : s) (hp : p)` with them.
To use an implication `h : p → q`, give it a proof `hp : p`. Then `h hp` is a proof of q.
So an implication works like a function.
`assumption` closes the goal with a hypothesis that is the goal.
`have` adds a new hypothesis together with its proof.
LeanCourse25 Lecture 2 calls this "forwards reasoning".
-/

-- Source: LeanCourse26 Lecture 2, lines 324-330.
example (p q r s : Prop) (hq : p → s → q) (hr : q → r) : s → p → r := by
  -- p q r s : Prop
  -- hq : p → s → q
  -- hr : q → r
  -- ⊢ s → p → r
  -- `intro` assumes s with the name hs, and p with the name hp.
  intro (hs : s) (hp : p)
  -- hs : s
  -- hp : p
  -- ⊢ r
  -- `hq hp hs` is a proof of q. So `hr (hq hp hs)` is a proof of r.
  exact hr (hq hp hs)
  -- No goals.
  -- apply hr
  -- apply hq
  -- · assumption
  -- · assumption
  -- The four lines above are comments in the lecture. They show a second proof.
  -- The skill "Work backwards with apply" explains this proof.

-- Source: LeanCourse25 Lecture 2, lines 339-345.
example (p q r : Prop) (hq : p → q) (hr : p → q → r) : p → r := by
  -- ⊢ p → r
  -- `intro (h : p)` assumes p with the name h.
  intro (h : p)
  -- h : p
  -- ⊢ r
  -- `have h2 : q := hq h` adds the hypothesis h2 : q. Its proof is hq h.
  have h2 : q := hq h
  -- h2 : q
  have h3 : q → r := hr h
  -- h3 : q → r
  have h4 : r := h3 h2
  -- h4 : r
  -- ⊢ r
  -- The hypothesis h4 is the goal.
  exact h4
  -- No goals.
  done

/-!
### Skill: Work backwards with apply

Source: LeanCourse25 Lecture 2, lines 365-378; LeanCourse26 Lecture 2, lines 345-367.

The conclusion of a lemma is the part after the last `→`.
`apply h` compares the conclusion of `h` with the goal.
If they fit, each hypothesis of `h` becomes a new goal.
When there are several goals, a focus dot `·` starts the proof of one goal.
Use `rw` with equations inside the goal.
Use `apply` with implications and "for all" statements (LeanCourse26 Lecture 2, lines 361-367).
-/

-- Source: LeanCourse25 Lecture 2, lines 372-378.
example (p q r s : Prop) (hq : p → s → q) (hr : q → r) : s → p → r := by
  -- ⊢ s → p → r
  intro hs hp
  -- hs : s
  -- hp : p
  -- ⊢ r
  -- The conclusion of hr : q → r is r. This is the goal.
  -- So `apply hr` changes the goal r into q.
  apply hr
  -- ⊢ q
  -- The conclusion of hq : p → s → q is q.
  -- So `apply hq` makes two new goals: p and s.
  apply hq
  -- Two goals: ⊢ p and ⊢ s.
  -- The first dot works on the first goal, p.
  · exact hp
  -- The second dot works on the second goal, s. `assumption` finds hs.
  · assumption
  -- No goals.
  done

/-!
`apply` also works with Mathlib lemmas.
LeanCourse26 Lecture 2 first shows four lemmas with `#check`.
The section below makes f and g functions from ℝ to ℝ.
LeanCourse26 Lecture 2 opens only four names of `Real` (line 5).
This file opens all of `Real` at the top. So `sin` and `continuous_sin` work here.
-/

section
-- Source: LeanCourse26 Lecture 2, lines 346-352.
-- (adapted: `section` and `end` are added, so that f and g exist only in this section)
variable (f g : ℝ → ℝ)
#check (Continuous.add : Continuous f → Continuous g →
  Continuous (fun x : ℝ ↦ f x + g x))
-- If f and g are continuous, then x ↦ f x + g x is continuous.
#check (Continuous.mul : Continuous f → Continuous g →
  Continuous (fun x : ℝ ↦ f x * g x))
-- If f and g are continuous, then x ↦ f x * g x is continuous.
#check (continuous_id : Continuous (fun x : ℝ ↦ x))
-- The function x ↦ x is continuous.
#check (continuous_sin : Continuous (fun x : ℝ ↦ sin x))
-- The function x ↦ sin x is continuous.
end

-- Source: LeanCourse26 Lecture 2, lines 354-359.
example : Continuous (fun x : ℝ ↦ x + x * sin x) := by
  -- ⊢ Continuous fun x ↦ x + x * sin x
  -- `apply Continuous.add` finds f = (x ↦ x) and g = (x ↦ x * sin x).
  -- The two hypotheses of Continuous.add become two goals.
  apply Continuous.add
  -- Two goals:
  --   ⊢ Continuous fun x ↦ x
  --   ⊢ Continuous fun x ↦ x * sin x
  -- Lean can also show a line such as `case hf` above a goal. This is only a name for the goal.
  -- The first dot proves the first goal with continuous_id.
  · exact continuous_id
  -- The second dot works on the second goal.
  -- `apply Continuous.mul` makes two new goals, one for each factor.
  · apply Continuous.mul
    -- Two goals:
    --   ⊢ Continuous fun x ↦ x
    --   ⊢ Continuous fun x ↦ sin x
    -- Lean can show `Continuous sin` in place of `Continuous fun x ↦ sin x`.
    -- The two mean the same.
    · exact continuous_id
    · exact continuous_sin
  -- No goals.

/-!
### Skill: Show a statement with #check

Source: LeanCourse25 Lecture 2, lines 41-47; LeanCourse26 Lecture 2, lines 7 and 191-195;
LeanCourse26 Assignment 1, line 136; LeanCourse25 Lecture 1, lines 113-116.

`#check` shows the type of a name or of an expression.
`#check` is a command, not a tactic. It does not change a goal.
The colon in its output means "has type" (LeanCourse26 Lecture 1, lines 150-151).
* Put the cursor on a `#check` line. The Infoview shows the result.
* To hover means to hold the mouse pointer over a word.
  Hover over a lemma name to see its statement and its documentation.
* Hold the Ctrl key and click a name. VS Code opens the Mathlib file with its proof
  (LeanCourse25 Lecture 4, lines 301-303).
* You can write the expected statement next to the name, as in `#check (mul_assoc : ...)`.
  Then Lean reports an error if the statement is wrong.
* `#eval` is a related command. It calculates a value and shows it.
-/

-- Source: LeanCourse25 Lecture 2, lines 41-47.
/- Every expression in Lean has a type. -/

#check 1
-- 1 : ℕ   (Lean reads a number without a type as a natural number.)
#check (1 : ℝ)
-- 1 : ℝ

#check fun x : ℝ ↦ x^2
-- fun x ↦ x ^ 2 : ℝ → ℝ
#check fun n : ℤ ↦ n^2
-- fun n ↦ n ^ 2 : ℤ → ℤ

section
-- Source: LeanCourse26 Lecture 2, line 7.
-- (adapted: `section` and `end` are added, so that a and b exist only in this section)
variable (a b : ℝ)

-- Source: LeanCourse26 Lecture 2, lines 191-195.
/- Instead of `ring`, we can also rewrite with lemmas manually. -/

#check add_zero a
-- add_zero a : a + 0 = a
#check zero_add a
-- zero_add a : 0 + a = a
#check add_comm a b
-- add_comm a b : a + b = b + a
end

-- Source: LeanCourse26 Assignment 1, line 136.
#check (mul_assoc : ∀ a b c : ℝ, a * b * c = a * (b * c))
-- The statement after the colon is correct. So Lean reports no error.

-- Source: LeanCourse25 Lecture 1, lines 113-116.
/- Lean is a calculator and programming language -/
#eval 2 + 3
-- 5

#eval 2 ^ 3 + 4 * 5 - 6
-- 22

/-!
### Skill: Search with exact? and apply?

Source: LeanCourse25 Lecture 4, lines 263-313.

LeanCourse25 Lecture 4 (lines 266-270) lists tactics with a question mark.
These tactics search Mathlib for a lemma.
* `exact?` searches for one lemma that proves the goal at once.
* `apply?` lists lemmas that `apply` can use on the goal.
* `rw?` lists lemmas that `rw` can use on the goal.
* `rw? at h` does the same for a hypothesis `h`.

Use this procedure:
1. Write `exact?` where you would write `sorry`.
2. Wait a few seconds. The search takes time.
3. Read the Infoview. A successful search shows `Try this: exact ...`.
4. Click the suggestion. VS Code puts it into your file in place of `exact?`.
5. Hover over the new lemma name and read its statement.

Do not keep `exact?` in a file. Lean runs the search again each time it checks the file.
After a failed search, the goal stays open, and Lean reports an error.

The lecture also gives tips to guess a lemma name (lines 285-299):
* Type the start of a name. VS Code shows a list of names that complete it.
* Press Ctrl+Space to see the list of suggestions.
* A Mathlib name describes the statement.
  For example, the name of a lemma about x + y ≤ ... probably starts with `add_le`.

The example below shows the result of a search.
The comments of the lecture say which tactic found each step.
This file contains only the result, not the search tactics.
The Infoview shows `Real.exp` as `rexp`, because this file opens `Real`.
-/

-- Source: LeanCourse25 Lecture 4, lines 307-313.
example (a b x y : ℝ) (h : a < b) (h2 : x ≤ y) : a + exp x < b + exp y := by
  -- ⊢ a + rexp x < b + rexp y
  -- `add_lt_add_of_lt_of_le` says: if a < b and c ≤ d, then a + c < b + d.
  -- `refine` works like `exact`, but `?_` marks a hole. The hole becomes a new goal.
  -- Here h gives a < b. The hole asks for exp x ≤ exp y.
  refine add_lt_add_of_lt_of_le h ?_ -- found by `apply?`
  -- ⊢ rexp x ≤ rexp y
  -- another option: use apply
  -- have : exp x ≤ exp y := by
  --   exact exp_le_exp.mpr h2
  -- apply?
  exact exp_le_exp.mpr h2 -- found by `exact?`
  -- `exp_le_exp` says: exp x ≤ exp y if and only if x ≤ y.
  -- `.mpr` uses the direction from right to left: from x ≤ y it gives exp x ≤ exp y.
  -- No goals.

/-!
### Skill: Type Unicode symbols

Source: LeanCourse26 Assignment 1, lines 168-186.

Some symbols, such as ←, are not on your keyboard (Assignment 1, lines 182-186).
Hover over the symbol in a Lean file. A tooltip, a small box, tells you how to type it.
For ←, type a backslash, the letter l and a space.
An abbreviation is the short text that you type after the backslash, such as `l` in `\l`.
The Lean 4 extension of VS Code replaces the abbreviation with the symbol.
The table in "Words and symbols" lists the abbreviations for this guide.

The example below uses ←. Hover over ← in the example and read the tooltip.
-/

-- Source: LeanCourse26 Assignment 1, lines 178-180.
example (a b c d e : ℝ) (h : a = b + c) (h' : a + e = d + c) : b + c + e = d + c := by
  -- ⊢ b + c + e = d + c
  -- `← h` replaces b + c, the right side of h, with a.
  -- Then `h'` replaces a + e, the left side of h', with d + c.
  rw [← h, h']
  -- The goal is now d + c = d + c. So `rw` closes it by itself.
  -- No goals.
  done

/-!
## Part B: Drills

The drills are practice only. They are not parts of the project.
Use this procedure for each drill:
1. Read the drill comment: the skill and the steps to try.
2. Replace `sorry` with your own tactics. You can do this in this file.
   You can also copy the drill to `LeanCourse26/Projects/Iwasawa/Playground.lean`.
   That file has `import Mathlib` and `open Matrix` already. Do not write these lines again.
3. Read the Infoview after each line.
4. Open Part E only after you tried.
5. Do not copy code from Part E. Type your own proof.
6. Do not hand in the drills. They are practice, not project work.
-/

/-!
### Drill 1: rw with a hypothesis

Skill: Rewrite with rw. You replace a variable in the goal with an equal expression.

What to try:
1. Find the hypothesis that tells what `s` is.
2. Rewrite the goal with this hypothesis.
3. If "No goals" does not show, read the goal again.
-/

example (s t : ℝ) (h : s = t + 1) : s * 2 = (t + 1) * 2 := by
  sorry

/-!
### Drill 2: ring

Skill: Calculate with ring. You prove a polynomial identity without hypotheses.

What to try:
1. Expand the left side on paper.
2. Use the tactic for calculations in a commutative ring.
3. Change `- 6` to `- 5`, read the messages, and then change it back.
-/

example (x : ℝ) : (x - 2) * (x + 3) = x ^ 2 + x - 6 := by
  sorry

/-!
### Drill 3: exact with a hypothesis

Skill: Close the goal with exact. You choose the hypothesis that is the goal.

What to try:
1. Compare each hypothesis with the goal.
2. Try `exact h1` first and read the error.
3. Then close the goal with the correct hypothesis.
-/

example (x : ℝ) (h1 : 0 < x) (h2 : x < 5) : x < 5 := by
  sorry

/-!
### Drill 4: intro

Skill: Assume with intro. The last step uses `exact` from Drill 3.

What to try:
1. The goal is an implication. Use `intro` with a new name for the proof of p.
2. Build a proof of r from the hypotheses. An implication works like a function.
3. Close the goal with `exact`.
-/

example (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  sorry

/-!
### Drill 5: apply

Skill: Work backwards with apply. You work backwards from the goal with implications.

What to try:
1. Find the hypothesis whose conclusion is r. Apply it.
2. Read the new goal. Do step 1 again for this goal.
3. Close the last goal with `exact`.
-/

example (p q r : Prop) (hpq : p → q) (hqr : q → r) (hp : p) : r := by
  sorry

/-!
### Drill 6: #check of a lemma

Skill: Show a statement with #check. The last step uses `exact` from Drill 3.

What to try:
1. Put the cursor on each `#check` line, and read the result in the Infoview.
2. Read the first result. It is `mul_comm.{u_1} {G : Type u_1} [CommMagma G] (a b : G) : a * b = b *
a`.
   The parts `.{u_1}`, `{G : Type u_1}` and `[CommMagma G]` only say this:
   the lemma holds for every type G with a commutative multiplication, for example ℝ.
   `(a b : G)` are the two elements of G that you give to `mul_comm`.
3. Close the goal with `exact`.
-/

#check mul_comm
#check (mul_comm : ∀ a b : ℝ, a * b = b * a)

example (u v : ℝ) : u * v = v * u := by
  sorry

/-!
## Part C: Your project nodes

This guide prepares one project node: W1.
Part C contains no Lean code. You write all Lean code for W1 yourself.

### W1: The 2 × 2 Gram matrix

Words for W1:
* A Gram matrix is the product g·gᵀ of a matrix g and its transpose gᵀ.
* The transpose gᵀ has the rows of g as its columns.
* det g is the determinant of g. For g with the rows (a, b) and (c, d), det g = ad − bc.
* Lean numbers the rows and the columns of a 2 × 2 matrix with the type `Fin 2`.
  `Fin 2` has the two elements 0 and 1. So Lean counts the rows and the columns from 0.
  In the lemmas below, A i j is the entry of the matrix A in row i and column j.
* The blueprint lists the node M9, "Tools for 2 × 2 matrices", as a tool for W1.
  M9 names three Mathlib lemmas:
  * `Matrix.eta_fin_two`: a 2 × 2 matrix A is equal to the matrix with the rows
    (A 0 0, A 0 1) and (A 1 0, A 1 1).
  * `Matrix.mul_fin_two`: it gives the four entries of a product of two 2 × 2 matrices
    that are written with their four entries.
  * `Matrix.det_fin_two`: det A = A 0 0 · A 1 1 − A 0 1 · A 1 0.
  Guide 01 shows how to write these matrices in Lean.

Target in words:
Let g be the real 2 × 2 matrix with the rows (a, b) and (c, d).
Then g·gᵀ is the matrix with the rows (a² + b², ac + bd) and (ac + bd, c² + d²).
Also, c² + d² > 0 when det g = ad − bc ≠ 0.

Statement in mathematics (from the blueprint):

    g·gᵀ = ( a²+b²  ac+bd ; ac+bd  c²+d² ), and c² + d² > 0 when det g ≠ 0.

In this notation, the semicolon separates the two rows of the matrix.

Plan in mathematics:
1. Multiply the two matrices entry by entry.
2. If c = d = 0, then det g = ad − bc = 0. So det g ≠ 0 gives (c, d) ≠ (0, 0).
3. A sum of two squares that are not both zero is positive.

Read a hint only when you are stuck. The hints contain only mathematics.
Hint 1 is for part 1, the matrix equation. Hint 2 is for part 2, the claim c² + d² > 0.

Hint 1: Two matrices are equal when their entries are equal in each row and in each column.
A 2 × 2 matrix has four entries. So the matrix equation is the same as four equations of
real numbers. Calculate each entry of g·gᵀ on paper as a sum of two products. Then ask Claude
for one hint about the Lean tactic that changes a matrix equation into entry equations.

Hint 2: The square of a real number is never negative. If a sum of two such squares is 0,
then each square is 0. A real number whose square is 0 is 0. Use this fact to find c and d
when c² + d² = 0. Then calculate det g.

More hints: you can ask Claude for one hint. Part F at the end of this file has the two
blueprint hints for W1.
Open node W1 in blueprint.html and click "Show the first move".
Open the second hint only when the first hint did not help.

Skills you need:
* Part A of this guide: "Write a statement with example", "Give a statement a name with
  theorem or lemma", "Leave a hole with sorry", "Read the Infoview", "Calculate with ring",
  "Show a statement with #check" and "Type Unicode symbols".
* Part B of this guide: Drill 2 (ring) and Drill 6 (#check of a lemma).
* Guide 01: the matrix skills. Guide 01 shows how to write a matrix, its entries,
  its transpose and a product. It also shows how to compare two matrices entry by entry.

Where you write it: `LeanCourse26/Projects/Iwasawa/Warmup.lean`.
Step 3 of Warmup.lean asks for the first part of W1: the matrix equation.
Write it below the comment "Step 3: W1, part 1".

How this guide prepares W1:
Step 3 asks you to write the first part of W1 as a `theorem` that ends with `:= by sorry`.
Use the parts from Part A: the keyword, a name, the variables in parentheses, a colon,
the claim, and `:= by sorry`. Do the work in this order:
1. Calculate g·gᵀ by hand on paper for a = 1, b = 2, c = 3, d = 4.
   Compare your result with the formula in "Target in words".
2. Read Guide 01. It teaches the matrix notation.
3. Write Step 3 as a `theorem` that ends with `:= by sorry`.

After step 3, check two things:
1. Make sure that Lean shows only the warning "declaration uses `sorry`" and no red error.
2. Put the cursor after `by`. Make sure that the Infoview shows each variable of your
   statement above `⊢`, and your claim after `⊢`.

When you are stuck: read the hint for your part. Or send the file name and the line number
to Claude, and ask for one hint.
-/

/-!
## Part D: Common errors

```text
Message in Lean             What it means                       What to do
--------------------------  ----------------------------------  ----------------------------------
declaration uses `sorry`    The proof still has a hole. Lean    Continue with your work. Replace
(yellow warning)            accepts the rest of the file.       each sorry with tactics before you
                                                                hand in the project.

unsolved goals (red error)  The proof ends, but a goal is       Put the cursor after the last
                            still open. The message shows this  tactic. Read the goal and add a
                            goal after ⊢.                       tactic.

Tactic `rewrite` failed:    The left side of the equation is    Compare the goal with the left
Did not find an occurrence  not in the goal in exactly this     side, symbol by symbol. Try
of the pattern              form.                               rw [← h], or rw [h] at h2 for a
                                                                hypothesis.

Try this: ring_nf and The   ring could not prove the equation.  Check the claim on paper. If the
`ring` tactic failed to     ring_nf wrote the goal in normal    goal needs a hypothesis, use rw
close the goal. (blue       form, but the goal is still open.   with it first, and then ring.
information), together
with unsolved goals (red
error)

Type mismatch ... has type  The proof term after exact proves   Compare the type of the term with
... but is expected to      a different statement than the      the goal. Choose another
have type                   goal.                               hypothesis or lemma.

Unknown identifier `...`    Lean does not know this name. The   Check the spelling with #check.
                            name has a typo, or its namespace   Write the full name, such as
                            is not open.                        Real.exp, or add an open line.

No goals to be solved       A tactic comes after the proof is   Delete the extra tactic.
                            complete. For example, rw can
                            close a goal by itself.

unexpected token ...        Lean cannot read the text at this   Look for a missing := or by.
                            place.                              Indent each tactic by 2 spaces.
                                                                Write a space between a function
                                                                and its argument (LeanCourse26
                                                                Lecture 1, lines 204-206).

unused variable `h1`        The proof does not use the          Nothing. This warning does not
(yellow warning)            hypothesis h1.                      stop the proof. Check that you did
                                                                not forget a hypothesis.
```
-/

/-!
## Part E: Solutions of the drills

Open only after you tried.
Each solution has short remarks. Compare the remarks with your own proof.
-/

-- Solution of Drill 1.
example (s t : ℝ) (h : s = t + 1) : s * 2 = (t + 1) * 2 := by
  -- ⊢ s * 2 = (t + 1) * 2
  -- `rw [h]` replaces s with t + 1.
  rw [h]
  -- The goal is now (t + 1) * 2 = (t + 1) * 2. The two sides are the same.
  -- So `rw` closes the goal by itself.
  -- No goals.

-- Solution of Drill 2.
example (x : ℝ) : (x - 2) * (x + 3) = x ^ 2 + x - 6 := by
  -- The two sides are equal as polynomials in x.
  -- `ring` checks this with the ring rules only.
  ring
  -- No goals.
  -- With `- 5`, the claim is false, and `ring` cannot close the goal.
  -- Lean then shows the blue message `Try this: ring_nf` and the red error `unsolved goals`.

-- Solution of Drill 3.
example (x : ℝ) (h1 : 0 < x) (h2 : x < 5) : x < 5 := by
  -- Lean shows a yellow note: h1 is not used. That is fine here. The drill trains the choice.
  -- The type of h2 is x < 5, and this is the goal.
  -- `exact h1` gives `Type mismatch`, because 0 < x is a different statement.
  exact h2
  -- No goals.
  -- If Lean shows the warning "unused variable `h1`", this warning only tells you
  -- that the proof does not use h1.

-- Solution of Drill 4.
example (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  -- ⊢ p → r
  intro hp
  -- hp : p
  -- ⊢ r
  -- `hpq hp` is a proof of q. So `hqr (hpq hp)` is a proof of r.
  exact hqr (hpq hp)
  -- No goals.

-- Solution of Drill 5.
example (p q r : Prop) (hpq : p → q) (hqr : q → r) (hp : p) : r := by
  -- ⊢ r
  -- `apply hqr` changes the goal r into q, because q implies r.
  apply hqr
  -- ⊢ q
  -- `apply hpq` changes the goal q into p.
  apply hpq
  -- ⊢ p
  exact hp
  -- No goals.

-- Solution of Drill 6.
#check mul_comm
-- mul_comm.{u_1} {G : Type u_1} [CommMagma G] (a b : G) : a * b = b * a
-- See Drill 6, step 2, for the meaning of the parts.
#check (mul_comm : ∀ a b : ℝ, a * b = b * a)

example (u v : ℝ) : u * v = v * u := by
  -- ⊢ u * v = v * u
  -- `mul_comm u v` is a proof of u * v = v * u. This is the goal.
  exact mul_comm u v
  -- No goals.

/-!
## Part F: The Lean hints of your project nodes

Read these hints only when you are stuck on a project node.
Read Hint 1 first. Try the next step yourself. Read Hint 2 only if you are still stuck.
The hints come from the blueprint. They name Mathlib lemmas and tactics. They are not proofs.

### W1: The 2 × 2 Gram matrix

Hint 1: Turn the matrix equation into entry equations. The `ext` tactic gives one goal with
arbitrary indices i j : Fin 2. Split i and j into their cases (the `fin_cases` tactic) to get four
concrete goals. Then use the 2 × 2 lemmas of M9 and calculate with `ring`.

Hint 2: For c² + d² > 0, argue by contradiction: from c² + d² = 0 get c = 0 and d = 0 (squares are ≥
0; `nlinarith` or `pow_eq_zero_iff` can help), then compute det g = 0.

-/
end Guide00
