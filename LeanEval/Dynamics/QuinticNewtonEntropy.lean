import Mathlib
import EvalTools.Markers

/-!
# Monotonicity of entropy in a quintic Newton family

This module formalizes Theorem 2.1 from:
Francisco Balibrea and Henrique M. Oliveira,
*Monotonicity of entropy in a quintic Newton family*,
arXiv:2612.50816v1 (31 December 2026).

Theorem 2.1:
"The function h is nondecreasing on (0, c_*)."

Here `F_c(x) = (4x^5 - 1)/(5x^4 - c)` is the Newton map of `p_c(x) = x^5 - c x + 1`,
`0 < c < c_* := 5 · 2^{-8/5}`, and `h(c)` is the topological entropy of
`F_c` on the real projective line, in the Bowen sense:
`h(c) = lim_{δ ↓ 0} limsup_{n → ∞} (1/n) log s_n(c, δ)`,
where `s_n(c, δ)` is the largest cardinality of an `(n, δ)`-separated set.
-/

namespace QuinticNewtonEntropy

open Filter
open scoped Topology

/-- The Newton map `F_c(x) = (4x^5 - 1)/(5x^4 - c)` of `p_c(x) = x^5 - c x + 1`. -/
noncomputable def newtonMap (c x : ℝ) : ℝ :=
  (4 * x ^ 5 - 1) / (5 * x ^ 4 - c)

/-- The real projective line, modelled as the one-point compactification of `ℝ`. -/
abbrev ProjectiveLine := OnePoint ℝ

/-- Chordal distance on the real projective line. -/
noncomputable def chordalDist : ProjectiveLine → ProjectiveLine → ℝ
  | OnePoint.infty, OnePoint.infty => 0
  | OnePoint.infty, (y : ℝ) => 1 / Real.sqrt (1 + y ^ 2)
  | (x : ℝ), OnePoint.infty => 1 / Real.sqrt (1 + x ^ 2)
  | (x : ℝ), (y : ℝ) => |x - y| / Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2))

/-- The continuous extension of the Newton map to the real projective line.
At a pole and at infinity the value is the limiting value in the circle topology.
If the expression is undefined we send the point to infinity, which is the
projective convention for a pole of a rational map. -/
noncomputable def newtonCircle (c : ℝ) (x : ProjectiveLine) : ProjectiveLine :=
  match x with
  | OnePoint.infty => OnePoint.infty
  | (y : ℝ) =>
      if 5 * y ^ 4 - c = 0 then OnePoint.infty else (newtonMap c y : ProjectiveLine)

/-- The Bowen dynamical metric `d_{n,c}(x,y) = max_{0 ≤ j < n} d(F_c^j(x), F_c^j(y))`. -/
noncomputable def dynamicalDist (c : ℝ) (n : ℕ) (x y : ProjectiveLine) : ℝ :=
  ((Finset.range n).image fun j => chordalDist ((newtonCircle c)^[j] x) ((newtonCircle c)^[j] y)).max.getD 0

/-- `s_n(c, δ)`: the largest cardinality of an `(n, δ)`-separated subset. -/
noncomputable def separatedCard (c : ℝ) (n : ℕ) (δ : ℝ) : ℕ :=
  sSup {m : ℕ | ∃ s : Finset ProjectiveLine,
    s.card = m ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ < dynamicalDist c n x y}

/-- Bowen topological entropy `h(c)`. -/
noncomputable def entropy (c : ℝ) : ℝ :=
  liminf (fun δ : ℝ =>
    limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (separatedCard c n δ)) atTop) (𝓝[>] 0)

/-- `c_* = 5 · 2^{-8/5}`. -/
noncomputable def cStar : ℝ := 5 * (2 : ℝ) ^ (-(8 : ℝ) / 5)

/--
Theorem 2.1 (Balibrea–Oliveira 2026):
The topological entropy `h` of the real Newton maps associated with `x^5 - c x + 1`
is nondecreasing on `(0, c_*)`.
-/
@[eval_problem]
theorem quintic_newton_entropy_monotone :
    MonotoneOn entropy (Set.Ioo 0 cStar) := by
  sorry

end QuinticNewtonEntropy
