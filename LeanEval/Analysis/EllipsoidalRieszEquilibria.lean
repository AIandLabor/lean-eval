import Mathlib
import EvalTools.Markers

/-!
# Ellipsoidal equilibria for anisotropic Riesz energies with quadratic confinement

This module formalizes Theorem A from:
Thierry Goudon, *Ellipsoidal equilibria for anisotropic Riesz energies with quadratic confinement*,
arXiv:2612.50968v1 (31 December 2026).

Theorem A:
"Let N ≥ 2 and s ∈ (0,1). For every Λ ∈ Sym⁺, we can find α = (α₁, …, α_N) ∈ (0, ∞)^N such that
  ϱ_α(x) = 1/(m_{N,s} ∏_k α_k^{1/2}) [1 - ∑_{k=1}^N x_k²/α_k]_+^{1-s},
where m_{N,s} = π^{N/2} Γ(2-s) / Γ(N/2 + 2 - s),
defines the minimizer of ℰ_Λ over 𝒫(ℝ^N) as x ↦ ϱ_α(Rᵀ x), with R an orthogonal matrix
such that Rᵀ Λ R is diagonal."

The energy is
  ℰ_Λ(μ) = (1/2) ∬ |x - y|^{2s - N} dμ(x) dμ(y) + ∫ Λx · x dμ(x).
-/

namespace EllipsoidalRieszEquilibria

open MeasureTheory
open scoped BigOperators

/-- The Riesz kernel `E_s(x) = |x|^{2s - N}`. -/
noncomputable def rieszKernel {N : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖x‖ ^ (2 * s - N)

/-- The quadratic confinement `Λx · x`. -/
noncomputable def confinement {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i, ∑ j, Λ i j * x i * x j

/-- The energy `ℰ_Λ(μ)`. -/
noncomputable def energy {N : ℕ} (s : ℝ) (Λ : Matrix (Fin N) (Fin N) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : ℝ :=
  (1 / 2) * ∫ z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N),
      rieszKernel s (z.1 - z.2) ∂(μ.prod μ) +
    ∫ x, confinement Λ x ∂μ

/-- `m_{N,s} = π^{N/2} Γ(2-s) / Γ(N/2 + 2 - s)`. -/
noncomputable def massConstant (N : ℕ) (s : ℝ) : ℝ :=
  Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (2 - s) / Real.Gamma ((N : ℝ) / 2 + 2 - s)

/-- The Barenblatt-type profile `ϱ_α`. -/
noncomputable def barenblatt {N : ℕ} (s : ℝ) (α : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (massConstant N s * ∏ k, Real.sqrt (α k))⁻¹ *
    (max (1 - ∑ k, x k ^ 2 / α k) 0) ^ (1 - s)

/-- Symmetric positive definite matrices. -/
def IsSymPosDef {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Λ.IsSymm ∧ ∀ x : Fin N → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * Λ i j * x j

/--
Theorem A (Goudon 2026):
Let `N ≥ 2` and `s ∈ (0,1)`. For every symmetric positive definite `Λ`, there exist
positive semi-axes `α` and an orthogonal matrix `R` diagonalizing `Λ` such that the
rotated Barenblatt profile `x ↦ ϱ_α(Rᵀ x)` is the density of the unique minimizer of
`ℰ_Λ` among probability measures.
-/
@[eval_problem]
theorem ellipsoidal_riesz_equilibria {N : ℕ} (hN : 2 ≤ N) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (Λ : Matrix (Fin N) (Fin N) ℝ) (hΛ : IsSymPosDef Λ) :
    ∃ (α : Fin N → ℝ) (R : Matrix (Fin N) (Fin N) ℝ),
      (∀ k, 0 < α k) ∧
      R ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧
      (R.transpose * Λ * R).IsDiag ∧
      ∃ μ : Measure (EuclideanSpace ℝ (Fin N)),
        IsProbabilityMeasure μ ∧
        μ = volume.withDensity (fun x =>
          ENNReal.ofReal (barenblatt s α (WithLp.toLp 2 (R.transpose.mulVec (WithLp.ofLp x))))) ∧
        ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsProbabilityMeasure ν →
          energy s Λ μ ≤ energy s Λ ν := by
  sorry

end EllipsoidalRieszEquilibria
