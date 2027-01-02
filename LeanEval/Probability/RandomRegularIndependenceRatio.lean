import Mathlib
import EvalTools.Markers

/-!
# The independence ratio of random regular graphs

This module formalizes Theorem 1.1 from:
Endre Csóka and Viktor Harangi,
*The independence ratio of random regular graphs and the limits of factors of iid*,
arXiv:2612.51040v1 (31 December 2026).

Theorem 1.1:
"For every d ≥ 20 we have ρ_d = A_d."

For n > d with nd even, G_{n,d} is chosen uniformly from the simple d-regular graphs
on {1, …, n}. I(G) is the maximum cardinality of an independent set in G.
There is a constant ρ_d such that I(G_{n,d}) / n → ρ_d in probability as n → ∞.
The 1-RSB prediction is
  A_d = min_{λ > 1, 0 ≤ u ≤ 1}
    [log(1 + (λ - 1)(1 - u)^d) - (d/2) log(1 - (1 - λ^{-1}) u^2)] / log λ.
-/

namespace RandomRegularIndependenceRatio

open Filter
open scoped Topology

/-- Simple d-regular graphs on `Fin n`. -/
noncomputable def RegularGraphs (n d : ℕ) : Set (SimpleGraph (Fin n)) := by
  classical
  exact {G | G.IsRegularOfDegree d}

/-- Independence number: maximum cardinality of an independent set. -/
noncomputable def independenceNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact sSup {k : ℕ | ∃ s : Finset (Fin n), s.card = k ∧ G.IsIndepSet (s : Set (Fin n))}

/-- The 1-RSB prediction `A_d`. -/
noncomputable def rsbPrediction (d : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ lam u : ℝ, 1 < lam ∧ 0 ≤ u ∧ u ≤ 1 ∧
    r = (Real.log (1 + (lam - 1) * (1 - u) ^ d) -
          ((d : ℝ) / 2) * Real.log (1 - (1 - lam⁻¹) * u ^ 2)) / Real.log lam}

/-- `I(G_{n,d}) / n` converges to `ρ` in probability, where `G_{n,d}` is uniform
among simple d-regular graphs on n vertices, along n with nd even and n > d. -/
def IndependenceRatioLimit (d : ℕ) (ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto
      (fun n : ℕ =>
        if n ≤ d ∨ ¬ Even (n * d) then 0 else
          (((RegularGraphs n d).toFinite.toFinset.filter fun G =>
              ε < |((independenceNumber G : ℝ) / (n : ℝ)) - ρ|).card : ℝ) /
            ((RegularGraphs n d).toFinite.toFinset.card : ℝ))
      atTop (𝓝 0)

/--
Theorem 1.1 (Csóka–Harangi 2026):
For every `d ≥ 20`, the limiting independence ratio `ρ_d` equals the 1-RSB prediction `A_d`.
-/
@[eval_problem]
theorem random_regular_independence_ratio :
    ∀ d : ℕ, 20 ≤ d →
      ∃ ρ : ℝ, IndependenceRatioLimit d ρ ∧ ρ = rsbPrediction d := by
  sorry

end RandomRegularIndependenceRatio
