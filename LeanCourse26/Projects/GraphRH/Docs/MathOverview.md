# The Riemann hypothesis for regular graphs: the complete mathematics

> Written by Claude Code on 30 November 2026 as reading material (course rule: AI explanations are allowed). It contains the mathematics on paper and no Lean code. The node names (Q1, C2, T1, …) are the names in `Plan.md`.
> Sources: A. Terras, *Zeta Functions of Graphs*, Theorem 3 and its proof; TauCeti roadmap `IharaZetaFunction`, §5.1 and §5.3.

## 0. The result in one paragraph

Let G be a finite (q+1)-regular graph with q ≥ 2. Its Ihara zeta function is the inverse of a polynomial, det(1 − uB)⁻¹, where B is the non-backtracking matrix. With the substitution u = q^(−s), the "critical strip" 0 < Re s < 1 becomes the annulus 1/q < |u| < 1. **Ihara's theorem:** all zeros of det(1 − uB) in this annulus lie on the circle |u| = q^(−1/2) (the Riemann hypothesis) if and only if every nontrivial adjacency eigenvalue λ satisfies |λ| ≤ 2√q (G is Ramanujan). The proof is elementary. A factorisation reduces it to the roots of one real quadratic, 1 − λu + qu², for each eigenvalue λ.

## 1. Setting and notation

| Symbol | Meaning |
|---|---|
| G = (V, E) | a finite simple graph; n = \|V\| vertices, e = \|E\| edges |
| (q+1)-regular | every vertex has exactly q + 1 neighbours; then 2e = (q+1)n, so e ≥ n when q ≥ 1 |
| A | the adjacency matrix (V × V, real symmetric, entries 0 and 1) |
| λ_v (v ∈ V) | the n real eigenvalues of A, with multiplicity (A is symmetric, so they are real) |
| dart | a directed edge (a, b) with a ~ b; there are 2e darts |
| B | the Hashimoto matrix on darts: B_{(a,b),(c,d)} = 1 if b = c and d ≠ a, else 0 ("go on, but do not turn back") |

**The Ihara zeta function.** A closed non-backtracking walk without tail is a *cycle*. A *prime* is an equivalence class of primitive cycles under rotation. Then

  ζ_G(u) = ∏_{primes P} (1 − u^{ℓ(P)})⁻¹ = exp( Σ_{m≥1} N_m u^m / m ) = det(1 − uB)⁻¹,

where N_m = tr(B^m) counts the closed non-backtracking walks of length m. TauCeti already proves the last equality (`iharaZeta_mul_charpolyRev`). **The project uses only the polynomial det(1 − uB).**

## 2. The factorisation (TauCeti; plan node B2)

**Theorem (Ihara, Bass).** For a (q+1)-regular graph with q ≥ 1,

  det(1 − uB) = (1 − u²)^{e−n} · det((1 + qu²)I − uA) = (1 − u²)^{e−n} · ∏_{v∈V} (1 − λ_v u + q u²).

The first equality is Bass's three-term formula; the second diagonalises the symmetric matrix A. TauCeti states this as an identity of real polynomials (`charpolyRev_hashimotoMatrix_of_isRegularOfDegree`). **Node B2** moves it to complex u: map the real polynomial to ℂ[X] and evaluate it at u. Node B1 is the small fact that the real matrix B, mapped to ℂ, is the complex matrix B.

**Consequence.** A complex number u is a zero of det(1 − uB) if and only if
- u² = 1 (only possible when e > n), or
- 1 − λ_v u + q u² = 0 for some vertex index v.

So the zeros are ±1 and, for each λ_v, the two roots of the quadratic

  f_λ(u) = 1 − λu + qu²,  with root product 1/q and root sum λ/q.

## 3. The two definitions (plan nodes D1, D2, A1)

**D1. Ramanujan.** G is *Ramanujan* if every eigenvalue λ_v with |λ_v| ≠ q+1 satisfies |λ_v| ≤ 2√q.
The eigenvalues ±(q+1) are the *trivial* eigenvalues: q+1 always occurs (constant vector), and −(q+1) occurs exactly for bipartite components. **Both** signs must be exempt (see §8, K₃,₃).

**D2. Riemann hypothesis.** G satisfies the *Riemann hypothesis* if every s ∈ ℂ with 0 < Re s < 1 and det(1 − q^(−s) B) = 0 has Re s = 1/2. Here q^(−s) = exp(−s log q) is the complex power with the real base q.

**A1. Annulus form (helper).** Every zero u of det(1 − uB) with 1/q < |u| < 1 has |u| = q^(−1/2).

Why "Riemann hypothesis": in the variable s, the critical strip is 0 < Re s < 1 and the critical line is Re s = 1/2, as for the Riemann zeta function. The analogy is closest to Weil's Riemann hypothesis for a curve over 𝔽_q, where the zeta function is also a rational function of u = q^(−s).

## 4. The eigenvalue bound (plan node S1)

**Lemma S1.** Every eigenvalue satisfies |λ_v| ≤ q + 1.

*Proof.* Let Ax = λx with x ≠ 0, and pick a vertex i where |x_i| is maximal. Then
  |λ| |x_i| = |Σ_{j~i} x_j| ≤ Σ_{j~i} |x_j| ≤ (q+1) |x_i|,
and |x_i| > 0. ∎

In Lean, TauCeti's `Matrix.norm_le_of_mulVec_le_smul` gives this directly: A has non-negative entries, the all-ones vector 𝟙 is positive, and A𝟙 = (q+1)𝟙. You still must give it an eigenvector for λ_v (from `Matrix.IsHermitian.mulVec_eigenvectorBasis`) as a complex vector.

## 5. Three facts about one real quadratic (plan nodes Q1, Q2, Q3)

Fix real λ and q > 0, and let f(u) = 1 − λu + qu². The discriminant is λ² − 4q.

**Q1 (small λ). If λ² ≤ 4q, every complex root u of f has |u|² = 1/q.**
*Proof.* If λ² < 4q, the two roots are complex conjugates, u and ū, and their product is 1/q, so |u|² = u ū = 1/q. If λ² = 4q, the double root is u = λ/(2q), and u² = λ²/(4q²) = 1/q. ∎
(Elementary Lean route without the quadratic formula: write u = x + iy and take the real and imaginary parts of f(u) = 0. The imaginary part is y(2qx − λ) = 0. If y ≠ 0, then λ = 2qx, and the real part gives q(x² + y²) = 1. If y = 0, then u is a real root, and λ² ≤ 4q forces the double root.)

**Q3 (trivial λ). If λ = ε(q+1) with ε = ±1, then f(u) = (1 − εu)(1 − εqu).**
So the roots are ε and ε/q, with moduli 1 and 1/q: both lie on the **boundary** of the annulus, not inside it. *Proof:* expand. ∎

**Q2 (bad λ). Let q ≥ 2 and 4q < λ² < (q+1)². Then f has a real root u with 1/q < |u| < 1 and |u| ≠ q^(−1/2).**
*Proof.* First let λ > 0, so 2√q < λ < q + 1.
- f(1/q) = (q + 1 − λ)/q > 0 and f(1) = q + 1 − λ > 0.
- The vertex λ/(2q) lies in (1/q, 1), because 2 < 2√q < λ < q + 1 ≤ 2q.
- The minimum value f(λ/(2q)) = 1 − λ²/(4q) is negative.
So f has two distinct real roots u₋ < u₊, both in (1/q, 1). Their product is 1/q. If both were equal to q^(−1/2), they would be equal to each other, which is false. So one root u has u ≠ q^(−1/2), and this u satisfies the claim.
If λ < 0, apply this to −λ: then u ↦ −u maps the roots of 1 + λu + qu² to the roots of f, and |−u| = |u|. ∎
(Explicit Lean route: d = √(λ² − 4q) > 0, u± = (λ ± d)/(2q). Then d < λ − 2 and d < 2q − λ, by comparing squares.)

**Summary table.** For each eigenvalue λ, where the two roots of f_λ lie:

| Case | Roots of 1 − λu + qu² | Relation to the open annulus 1/q < \|u\| < 1 |
|---|---|---|
| \|λ\| = q+1 | ±1 and ±1/q | on the boundary: no effect |
| \|λ\| ≤ 2√q | modulus q^(−1/2) | on the critical circle: good |
| 2√q < \|λ\| < q+1 | two real roots in the annulus, with different moduli | at least one root is off the circle: bad |

By S1, no other case is possible.

## 6. The change of variables (plan nodes C1, C2, C3)

Let q > 1 be real and u = q^(−s).

**C1.** |q^(−s)| = q^(−Re s). (For a positive real base, |q^z| = q^(Re z).)

**C2.** Since t ↦ q^(−t) is strictly decreasing:
- 0 < Re s < 1 ⟺ 1/q < |u| < 1;
- Re s = 1/2 ⟺ |u| = q^(−1/2).

**C3.** Every u ≠ 0 has the form q^(−s): take s = −(log u)/(log q), where log is the principal branch, so that q^(−s) = exp(log u) = u.

## 7. The proof of the main theorem (plan nodes T1, T2, T3)

**T1. For q ≥ 2: G is Ramanujan ⟺ G satisfies the annulus form A1.**

(⇒) Let det(1 − uB) = 0 with 1/q < |u| < 1. By §2, either u² = 1 or f_{λ_v}(u) = 0 for some v.
- u² = 1 gives |u| = 1: impossible in the open annulus.
- If |λ_v| = q+1, Q3 gives |u| ∈ {1, 1/q}: impossible in the open annulus.
- Otherwise, Ramanujan gives |λ_v| ≤ 2√q, so λ_v² ≤ 4q, and Q1 gives |u|² = 1/q, that is, |u| = q^(−1/2). ✓

(⇐) Let v be a vertex with |λ_v| ≠ q+1. Suppose, for a contradiction, that |λ_v| > 2√q. Then 4q < λ_v², and S1 with |λ_v| ≠ q+1 gives λ_v² < (q+1)². Q2 gives a root u of f_{λ_v} with 1/q < |u| < 1 and |u| ≠ q^(−1/2). By §2, det(1 − uB) = 0, because one factor of the product is 0. The annulus form then gives |u| = q^(−1/2): a contradiction. ✓

**T2. Annulus form ⟺ Riemann hypothesis (q > 1).**

(⇒) Let 0 < Re s < 1 and det(1 − q^(−s)B) = 0. Put u = q^(−s). By C2, 1/q < |u| < 1, so the annulus form gives |u| = q^(−1/2), and C2 gives Re s = 1/2.

(⇐) Let det(1 − uB) = 0 with 1/q < |u| < 1. Then u ≠ 0. By C3, u = q^(−s) for some s. By C2, 0 < Re s < 1, so the Riemann hypothesis gives Re s = 1/2, and C2 gives |u| = q^(−1/2).

**T3 (main theorem).** For q ≥ 2: IsRamanujan ⟺ SatisfiesRiemannHypothesis. *Proof:* T1 and T2. ∎

**Proof map.**

```
TauCeti factorisation ─► B1 ─► B2 ─┐
Q1, Q2, Q3 (quadratics) ───────────┼─► T1 ─┐
S1 (eigenvalue bound, TauCeti) ────┘       ├─► T3
C1 ─► C2, C3 (complex powers) ─────► T2 ───┘
D1, D2, A1 (definitions) are used by T1, T2 and T3.
```

## 8. Checks: why each hypothesis is there

| Example | What it shows |
|---|---|
| K₄ (q = 2), eigenvalues 3, −1, −1, −1 | Ramanujan (1 ≤ 2√2). det(1 − uB) has the zeros ±1, 1/2 and the roots of 1 + u + 2u², of modulus 2^(−1/2). Both properties hold. |
| K₃,₃ (q = 2), eigenvalues 3, 0, 0, 0, 0, −3 | For λ = −3: 1 + 3u + 2u² = (1 + u)(1 + 2u), zeros −1 and −1/2, on the boundary. The RH holds. If D1 exempted only +(q+1), K₃,₃ would count as non-Ramanujan, and the theorem would be false. |
| C₅ (q = 1) | Ramanujan, because \|λ\| ≤ 2. But q^(−s) = 1 for every s, and det(1 − uB) = (1 − u⁵)² vanishes at u = 1, so every s in the strip violates the RH. **So q ≥ 2 is necessary.** |
| K₄ ⊔ K₄ | The eigenvalue 3 occurs twice; both properties hold. **Connectivity is not needed.** |
| Two copies of K₆ minus an edge, joined by two edges (5-regular, q = 4) | It has the eigenvalue 1 + 2√3 > 4 = 2√q, so it is not Ramanujan. Q2 gives two real zeros in (1/4, 1) with product 1/4, so the RH fails. |

## 9. Context (for the talk, not for the formalization)

- **Alon–Boppana:** for a family of (q+1)-regular graphs whose size grows, the second eigenvalue is at least 2√q − o(1). So Ramanujan graphs are the optimal expanders, and the RH means "best possible spectral gap".
- **Lubotzky–Phillips–Sarnak, Margulis:** they built infinite families of Ramanujan graphs. Their proof uses Deligne's proof of the Weil conjectures (the Ramanujan–Petersson conjecture). This is the deep link between the two "Riemann hypotheses".
- **Marcus–Spielman–Srivastava:** bipartite Ramanujan graphs exist for every degree (interlacing polynomials).
- **Functional equation:** ξ(u) = ξ(1/(qu)) with ξ(u) = (1+u)^{e−n}(1−u)^e(1−qu)^n ζ(u). The map u ↦ 1/(qu) is s ↦ 1 − s. TauCeti proved this on 28 November 2026. It is not part of your project, but you can mention it in the talk.

## 10. What is new in your project

TauCeti already has §1 and §2 (the zeta function and the factorisation) and the functional equation. Nobody has formalized §3–§7 yet. Your project adds:
- the two definitions,
- the general facts about quadratics and complex powers,
- the theorem that connects them.
