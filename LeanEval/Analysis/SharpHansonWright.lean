import Mathlib
import EvalTools.Markers

/-!
# A Sharp Hanson–Wright Inequality by Diagonal Tilting (Skórski)

The Hanson–Wright inequality bounds the tails of a quadratic form `Xᵀ A X` in independent
sub-Gaussian coordinates. For positive semidefinite forms, Gaussian comparison gives sharp
upper-tail constants. Maciej Skórski obtains the same constants for both tails of an arbitrary
real symmetric form, under the normalization that each coordinate has second moment one and
moment generating function at most that of a standard Gaussian.

The Laplace-transform bound has optimal variance proxy `2 ‖A‖_F²` and scale `2 ‖A‖_op`. Both
parameters are forced by Gaussian inputs: the second derivative at zero is `2 ‖A‖_F²`, and the
moment generating function diverges at `t = 1 / (2λ)` for an eigenvalue `λ` of maximal modulus.

## Reference
* Maciej Skórski, *A sharp Hanson–Wright inequality by diagonal tilting*,
  arXiv:2612.51047v1 (31 December 2026), Theorem (unnumbered; the Laplace bound and the
  Chernoff tail bound stated in the theorem).
-/

namespace SharpHansonWright

open MeasureTheory

/-- The quadratic form `xᵀ A x`. -/
def quadraticForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- The Frobenius norm `‖A‖_F = (∑_{i,j} A_{ij}²)^{1/2}`. -/
noncomputable def frobeniusNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-- The operator norm of `A`, as the operator norm of the induced map on Euclidean space. -/
noncomputable def operatorNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖

/-- **Skórski (2026), Theorem**: Let `X_i` be independent real random variables with
`𝔼 X_i² = 1` and `𝔼 exp(u X_i) ≤ exp(u² / 2)` for every real `u`. For every real symmetric
matrix `A` and every real `t` with `2 |t| ‖A‖_op < 1`,
`log 𝔼 exp(t (Xᵀ A X - tr A)) ≤ t² ‖A‖_F² / (1 - 2 |t| ‖A‖_op)`.
Consequently, for every `x > 0` and every `A ≠ 0`,
`Pr{|Xᵀ A X - tr A| ≥ 2 ‖A‖_F √x + 2 ‖A‖_op x} ≤ 2 e^{-x}`. -/
@[eval_problem]
theorem sharp_hanson_wright_mgf
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (X : Fin n → Ω → ℝ)
    (h_indep : ProbabilityTheory.iIndepFun X μ)
    (h_sq : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1)
    (h_mgf : ∀ i u, ∫ ω, Real.exp (u * X i ω) ∂μ ≤ Real.exp (u ^ 2 / 2))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (t : ℝ) (ht : 2 * |t| * operatorNorm A < 1)
    (h_int : Integrable (fun ω => Real.exp (t * (quadraticForm A (fun i => X i ω) - A.trace))) μ) :
    Real.log (∫ ω, Real.exp (t * (quadraticForm A (fun i => X i ω) - A.trace)) ∂μ) ≤
        t ^ 2 * frobeniusNorm A ^ 2 / (1 - 2 * |t| * operatorNorm A) ∧
      (A ≠ 0 → ∀ x : ℝ, 0 < x →
        μ.real {ω | 2 * frobeniusNorm A * Real.sqrt x + 2 * operatorNorm A * x ≤
            |quadraticForm A (fun i => X i ω) - A.trace|} ≤
          2 * Real.exp (-x)) := by
  sorry

end SharpHansonWright
