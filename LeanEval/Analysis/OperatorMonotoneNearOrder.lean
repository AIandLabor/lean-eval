import Mathlib
import EvalTools.Markers

/-!
# Operator Monotone Functions and the Near Order (Stanković)

A continuous function `f` on `[0, ∞)` is operator monotone if `A ≤ B` implies `f(A) ≤ f(B)` for
positive semidefinite matrices of every size. If `f` is non-constant and operator monotone on
`[0, ∞)`, and `X, Y` are positive operators with `f(X) ≤ f(Y)`, Hranislav Stanković proved
`(Y^s X^{2s} Y^s)^{1/2} ≤ Y^{2s}` for every `s ≥ 1/2`, equivalently `|X^s Y^s| ≤ Y^{2s}`.
The range `s ≥ 1/2` is optimal among positive exponents. For invertible `Y`, the case `s = 1/2`
is the near order `X ≼ Y` of Dumitru and Franco.

## Reference
* Hranislav Stanković, *Operator monotone functions, the near order, and extensions of the
  Fong–Tsui theorem*, arXiv:2612.10021v1 (6 December 2026), Theorem 3.2.
-/

namespace OperatorMonotoneNearOrder

/-- A continuous real function on `[0, ∞)` is operator monotone if, for every size `n` and all
positive semidefinite complex matrices `A, B` of that size, `A ≤ B` implies `f(A) ≤ f(B)`.
Positivity and the Loewner order are read on the Euclidean operator algebra. -/
def IsOperatorMonotoneNonneg (f : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    0 ≤ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) A :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →
    0 ≤ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) B :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) A :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ≤
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) B →
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (cfc f A) :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ≤
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (cfc f B)

/-- **Stanković (2026), Theorem 3.2**: Let `f` be a non-constant continuous operator monotone
function on `[0, ∞)`, and let `X, Y` be positive bounded operators on a complex Hilbert space
with `f(X) ≤ f(Y)`. Then `(Y^s X^{2s} Y^s)^{1/2} ≤ Y^{2s}` for every `s ≥ 1/2`. -/
@[eval_problem]
theorem operator_monotone_near_order
    (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_nonconst : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ f x ≠ f y)
    (hf_mono : IsOperatorMonotoneNonneg f)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X Y : H →L[ℂ] H) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hfXY : cfc f X ≤ cfc f Y)
    (s : ℝ) (hs : (1 / 2 : ℝ) ≤ s) :
    CFC.sqrt (cfc (fun t : ℝ => t ^ s) Y * cfc (fun t : ℝ => t ^ (2 * s)) X *
        cfc (fun t : ℝ => t ^ s) Y) ≤
      cfc (fun t : ℝ => t ^ (2 * s)) Y := by
  sorry

end OperatorMonotoneNearOrder
