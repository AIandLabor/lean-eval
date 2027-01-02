import Mathlib
import EvalTools.Markers

/-!
# Spectrality of Moran measures with three digits in the plane

This module formalizes the main theorem from:
Meng-Meng Zhang, *Spectrality of Moran measures with three digits in ℝ²*,
arXiv:2612.50647v1 (31 December 2026).

Under the standing assumptions (1.2), the Moran measure (1.1) is a spectral
measure if and only if `(k_i - k_j)(k̃_i - k̃_j) > 0` for all `i ≠ j ≥ 1`.
The necessity is Theorem 3.1, and the converse is proved in Section 4.
-/

namespace MoranThreeDigitSpectrality

open MeasureTheory
open scoped BigOperators ENNReal

/-- The plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The three digits `D_n = {(0,0), (a_n, 0), (0, b_n)}`. -/
def digit (a b : ℕ) : Fin 3 → Plane
  | 0 => 0
  | 1 => WithLp.toLp 2 ![(a : ℝ), 0]
  | 2 => WithLp.toLp 2 ![0, (b : ℝ)]

/-- The partial sum `∑_{n=1}^N (M_1 ⋯ M_n)^{-1} d_n`, with `M_n = diag(p_n, q_n)`. -/
noncomputable def partialPoint (p q a b : ℕ → ℕ) (d : ℕ → Fin 3) (N : ℕ) : Plane :=
  ∑ n ∈ Finset.range N,
    WithLp.toLp 2 ![
      (digit (a (n + 1)) (b (n + 1)) (d (n + 1))) 0 /
        ∏ k ∈ Finset.range (n + 1), (p (k + 1) : ℝ),
      (digit (a (n + 1)) (b (n + 1)) (d (n + 1))) 1 /
        ∏ k ∈ Finset.range (n + 1), (q (k + 1) : ℝ)]

/-- The uniform probability measure on the three choices of each digit. -/
noncomputable def digitLaw : Measure (ℕ → Fin 3) :=
  Measure.infinitePi fun _ : ℕ => Measure.uniformOfFinset (Finset.univ : Finset (Fin 3))

/-- The Moran measure (1.1), as the law of the infinite digit series. -/
noncomputable def moranMeasure (p q a b : ℕ → ℕ) : Measure Plane :=
  digitLaw.map fun d => Filter.limUnder Filter.atTop (partialPoint p q a b d)

/-- The character `x ↦ exp(2π i ⟨λ, x⟩)`. -/
noncomputable def character (lam x : Plane) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((∑ i, lam i * x i : ℝ) : ℂ))

/-- `μ` is a spectral measure if some countable `Λ` makes the characters an orthonormal basis of `L²(μ)`. -/
def IsSpectralMeasure (μ : Measure Plane) : Prop :=
  ∃ Λ : Set Plane, Λ.Countable ∧
    (∀ ⦃lam⦄, lam ∈ Λ → ∀ ⦃nu⦄, nu ∈ Λ → lam ≠ nu →
      ∫ x, character lam x * star (character nu x) ∂μ = 0) ∧
    (∀ ⦃lam⦄, lam ∈ Λ → ∫ x, ‖character lam x‖ ^ 2 ∂μ = 1) ∧
    (∀ f : Plane → ℂ, MemLp f 2 μ →
      (∀ lam ∈ Λ, ∫ x, f x * star (character lam x) ∂μ = 0) →
        f =ᵐ[μ] 0)

/-- The 3-adic valuation of a nonzero rational, `v_3(u/v) = v_3(u) - v_3(v)`. -/
def padicValRat3 (x : ℚ) : ℤ :=
  (padicValNat 3 x.num.natAbs : ℤ) - (padicValNat 3 x.den : ℤ)

/-- `k_n = v_3(p_1 ⋯ p_n / (3 a_n))`, with indices starting at 1. -/
noncomputable def kSeq (p a : ℕ → ℕ) (n : ℕ) : ℤ :=
  padicValRat3 (((∏ k ∈ Finset.range n, p (k + 1) : ℕ) : ℚ) / (3 * (a n : ℚ)))

/-- The standing assumptions (1.2). -/
def StandingAssumptions (p q a b : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < p n ∧ 0 < q n ∧ 0 < a n ∧ 0 < b n) ∧
  ∃ U V A0 B0 : ℕ, 0 < U ∧ 0 < V ∧ 0 < A0 ∧ 0 < B0 ∧
    ∀ n, 1 ≤ n →
      1 ≤ a n ∧ a n < p n ∧ p n ≤ U ∧
      1 ≤ b n ∧ b n < q n ∧ q n ≤ V ∧
      a n ≤ A0 ∧ b n ≤ B0

/--
Main theorem (Zhang 2026): under the standing assumptions (1.2),
the Moran measure `μ_{M_n},{D_n}` is a spectral measure if and only if
`(k_i - k_j)(k̃_i - k̃_j) > 0` for all `i ≠ j ≥ 1`.
-/
@[eval_problem]
theorem moran_three_digit_spectrality (p q a b : ℕ → ℕ)
    (h : StandingAssumptions p q a b) :
    IsSpectralMeasure (moranMeasure p q a b) ↔
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j →
        0 < (kSeq p a i - kSeq p a j) * (kSeq q b i - kSeq q b j) := by
  sorry

end MoranThreeDigitSpectrality
