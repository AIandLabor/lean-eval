import Mathlib
import EvalTools.Markers

/-!
# The `C^{p′}`-Regularity Conjecture for the `p`-Poisson Equation (Lee–Oh)

For `p > 2` and an open set `Ω ⊆ ℝⁿ` with `n ≥ 2`, weak solutions of the `p`-Poisson equation
`-div(|Du|^{p-2} Du) = f` are locally `C^{1,η}` for some `η ∈ (0, 1)` depending only on `n` and
`p`, whenever the right-hand side is bounded. The model solution `|x|^{p′}`, with
`p′ = p / (p - 1)`, has gradient Hölder continuous of exponent `1/(p - 1)` and of no larger
exponent. The `C^{p′}`-regularity conjecture asserts that this exponent is attained: every weak
solution with bounded right-hand side belongs to `C^{1, 1/(p-1)}_loc`.

Taehun Lee and Jehan Oh proved the conjecture in every dimension `n ≥ 2` and for every `p > 2`,
together with the scale-invariant estimate on the half ball. The planar case was already known;
the remaining range was `n ≥ 3` and intermediate exponents `p`.

## Reference
* Taehun Lee and Jehan Oh, *Proof of the `C^{p′}`-regularity conjecture*,
  arXiv:2612.21067v1 (13 December 2026), Theorem 1.1.
-/

namespace CpRegularityPPoisson

open MeasureTheory

/-- The Euclidean space `ℝⁿ`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The open unit ball `B₁`. -/
noncomputable def unitBall (n : ℕ) : Set (Euc n) := Metric.ball 0 1

/-- The closed half ball `B̄_{1/2}`. -/
noncomputable def closedHalfBall (n : ℕ) : Set (Euc n) := Metric.closedBall 0 (1 / 2)

/-- The vector field `|ξ|^{p-2} ξ`. -/
noncomputable def pFlux (p : ℝ) {n : ℕ} (ξ : Euc n) : Euc n :=
  ‖ξ‖ ^ (p - 2) • ξ

/-- `u` is a weak solution of `-div(|Du|^{p-2} Du) = f` on the unit ball if
`∫_{B₁} |Du|^{p-2} Du · Dφ = ∫_{B₁} f φ` for every smooth compactly supported test function. -/
def IsWeakSolution (n : ℕ) (p : ℝ) (u f : Euc n → ℝ) : Prop :=
  ∀ φ : Euc n → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ unitBall n →
    ∫ x in unitBall n, inner ℝ (pFlux p (gradient u x)) (gradient φ x) =
      ∫ x in unitBall n, f x * φ x

/-- The `C^{1,α}` norm on a set `K`: `sup_K |u| + sup_K |Du| + [Du]_{C^{0,α}(K)}`. -/
noncomputable def c1HolderNorm (n : ℕ) (α : ℝ) (u : Euc n → ℝ) (K : Set (Euc n)) : ℝ :=
  sSup ((fun x => |u x|) '' K) +
    sSup ((fun x => ‖gradient u x‖) '' K) +
      sSup { r : ℝ | ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
        r = ‖gradient u x - gradient u y‖ / ‖x - y‖ ^ α }

/-- **Lee–Oh (2026), Theorem 1.1** (`C^{p′}`-regularity conjecture): Let `n ≥ 2` and `p > 2`.
If `u ∈ W^{1,p}(B₁)` is a weak solution of `-div(|Du|^{p-2} Du) = f` in `B₁` with
`f ∈ L^∞(B₁)`, then `u ∈ C^{1, 1/(p-1)}_loc(B₁)` and
`‖u‖_{C^{1, 1/(p-1)}(B̄_{1/2})} ≤ C (‖u‖_{L^p(B₁)} + ‖f‖_{L^∞(B₁)}^{1/(p-1)})`,
where `C > 0` depends only on `n` and `p`. -/
@[eval_problem]
theorem cp_regularity_p_poisson
    (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u f : Euc n → ℝ),
        MemLp u (ENNReal.ofReal p) (volume.restrict (unitBall n)) →
        MemLp (gradient u) (ENNReal.ofReal p) (volume.restrict (unitBall n)) →
        MemLp f ⊤ (volume.restrict (unitBall n)) →
        ContDiffOn ℝ 1 u (unitBall n) →
        IsWeakSolution n p u f →
        (∀ K : Set (Euc n), IsCompact K → K ⊆ unitBall n →
            ∃ Cα : NNReal, HolderOnWith Cα (Real.toNNReal (1 / (p - 1))) (gradient u) K) ∧
          c1HolderNorm n (1 / (p - 1)) u (closedHalfBall n) ≤
            C * ((∫ x in unitBall n, |u x| ^ p) ^ (1 / p) +
              (eLpNorm f ⊤ (volume.restrict (unitBall n))).toReal ^ (1 / (p - 1))) := by
  sorry

end CpRegularityPPoisson
