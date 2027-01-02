import Mathlib
import EvalTools.Markers

/-!
# Dimension drop for Salem Bernoulli convolutions

This module formalizes Theorem A from:
Guozheng Cheng, Xiang Fang, Xueqing Ma and Hongli Zhang,
*Dimension Drop and Entropy Rigidity for Salem Bernoulli Convolutions*,
arXiv:2612.50719v1 (31 December 2026).

Theorem A:
For a Salem number `β ∈ (1, 2)` and `0 < p < 1`, for every `1 ≤ s < q ≤ ∞`,
exactly one of the following alternatives holds:
`D_q = D_s = 1` or `0 < D_q < D_s ≤ 1`.

Here `ν_{β,p}` is the law of `∑_{j ≥ 0} U_j β^{-j}`, with independent digits
`U_j ∈ {0, 1}` and `P(U_j = 1) = p`. The dimension `D_q` is `h_q(p) / log β`,
where `h_q(p)` is the order-`q` entropy rate of `S_n = ∑_{j=0}^{n-1} U_j β^j`.
-/

namespace SalemBernoulliDimensionDrop

open Polynomial

/-- A Salem number: a real algebraic integer `β > 1` whose minimal polynomial
has degree at least 4, all of whose conjugates other than `β` have modulus at most 1,
and at least one of whose conjugates has modulus exactly 1. -/
def IsSalemNumber (β : ℝ) : Prop :=
  1 < β ∧ IsIntegral ℤ β ∧
    4 ≤ (minpoly ℤ β).natDegree ∧
    (∀ z ∈ ((minpoly ℤ β).map (Int.castRingHom ℂ)).roots, z ≠ (β : ℂ) → ‖z‖ ≤ 1) ∧
    (∃ z ∈ ((minpoly ℤ β).map (Int.castRingHom ℂ)).roots, z ≠ (β : ℂ) ∧ ‖z‖ = 1)

/-- The finite sum `S_n = ∑_{j=0}^{n-1} U_j β^j` attached to a binary word `U`. -/
noncomputable def partialSum (β : ℝ) (n : ℕ) (U : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, (if U j then (1 : ℝ) else 0) * β ^ (j : ℕ)

/-- The probability of a binary word of length `n` under independent Bernoulli(`p`) digits. -/
noncomputable def wordProb (p : ℝ) (n : ℕ) (U : Fin n → Bool) : ℝ :=
  ∏ j : Fin n, if U j then p else 1 - p

/-- The finite set of values of `S_n`. -/
noncomputable def valueSet (β : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.univ : Finset (Fin n → Bool)).image (partialSum β n)

/-- The mass function `a_{n,p}(x) = P(S_n = x)`. -/
noncomputable def mass (β p : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ U ∈ (Finset.univ.filter fun U : Fin n → Bool => partialSum β n U = x), wordProb p n U

/-- Order-`q` Rényi entropy of the law of `S_n`, for `1 < q < ∞`. -/
noncomputable def renyiEntropy (β p : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  (1 / (1 - q)) * Real.log (∑ x ∈ valueSet β n, mass β p n x ^ q)

/-- Shannon entropy of the law of `S_n`. -/
noncomputable def shannonEntropy (β p : ℝ) (n : ℕ) : ℝ :=
  -∑ x ∈ valueSet β n, mass β p n x * Real.log (mass β p n x)

/-- Min-entropy of the law of `S_n`. -/
noncomputable def minEntropy (β p : ℝ) (n : ℕ) : ℝ :=
  -Real.log ((valueSet β n).sup' (by
    classical
    exact ⟨partialSum β n (fun _ => false), by
      simp [valueSet]⟩) (mass β p n))

/-- The order-`q` entropy rate `h_q(p) = lim H_{q,p}(n) / n`, for finite `q > 1`. -/
noncomputable def entropyRate (β p q : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ => renyiEntropy β p n q / (n : ℝ)) Filter.atTop

/-- The Shannon entropy rate `h_1(p)`. -/
noncomputable def entropyRateOne (β p : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ => shannonEntropy β p n / (n : ℝ)) Filter.atTop

/-- The min-entropy rate `h_∞(p)`. -/
noncomputable def entropyRateInf (β p : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ => minEntropy β p n / (n : ℝ)) Filter.atTop

/-- `D_q(ν_{β,p}) = h_q(p) / log β`, including the endpoint orders `q = 1` and `q = ∞`. -/
noncomputable def renyiDim (β p : ℝ) (q : WithTop ℝ) : ℝ :=
  (if q = ⊤ then entropyRateInf β p
    else if q = (1 : ℝ) then entropyRateOne β p
    else entropyRate β p (q.untopD 0)) / Real.log β

/--
Theorem A (Cheng–Fang–Ma–Zhang 2026):
For a Salem number `β ∈ (1, 2)` and `0 < p < 1`, for every `1 ≤ s < q ≤ ∞`,
exactly one of `D_q = D_s = 1` and `0 < D_q < D_s ≤ 1` holds.
-/
@[eval_problem]
theorem salem_bernoulli_dimension_drop (β p : ℝ) (hβ : IsSalemNumber β) (hβ2 : β < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (s q : WithTop ℝ)
    (hs : (1 : WithTop ℝ) ≤ s) (hsq : s < q) :
    (renyiDim β p q = renyiDim β p s ∧ renyiDim β p s = 1) ∨
      (0 < renyiDim β p q ∧ renyiDim β p q < renyiDim β p s ∧ renyiDim β p s ≤ 1) := by
  sorry

end SalemBernoulliDimensionDrop
