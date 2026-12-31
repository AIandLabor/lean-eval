import Mathlib
import EvalTools.Markers

/-!
# High-girth Steiner triple systems

A *Steiner triple system* of order `N` is a collection `S` of 3-element subsets
(triples) of an `N`-element set such that every pair of distinct elements lies
in a unique triple of `S`. Necessary and sufficient divisibility conditions for
existence are `N ≡ 1 (mod 6)` or `N ≡ 3 (mod 6)`.

A `(j, j - 2)`-configuration in `S` is a collection of `j - 2` triples of `S`
spanning at most `j` vertices, and the *girth* of `S` is the smallest `j ≥ 4`
for which `S` contains a `(j, j - 2)`-configuration. Erdős (1973) conjectured
that for every `g`, there exist Steiner triple systems of arbitrarily large
order with girth greater than `g`.

Kwan, Sah, Sawhney, and Simkin proved Erdős's conjecture: for every `g : ℕ`,
every sufficiently large admissible `N` (`N ≡ 1` or `3 (mod 6)`) admits a
Steiner triple system of order `N` containing no `(j, j - 2)`-configuration
for any `4 ≤ j ≤ g`.

Reference: Matthew Kwan, Ashwin Sah, Mehtaab Sawhney, and Michael Simkin,
*High-Girth Steiner Triple Systems*, Annals of Mathematics 200 (2024),
1059–1156 (arXiv:2201.04554), Theorem 1.1.
https://arxiv.org/abs/2201.04554
-/

set_option autoImplicit false

namespace LeanEval.Combinatorics.HighGirthSteinerTripleSystems

/-- **Kwan–Sah–Sawhney–Simkin theorem on high-girth Steiner triple systems**
(Theorem 1.1, proving Erdős's 1973 conjecture): for every `g : ℕ`, there
exists `N₀ : ℕ` such that every `N ≥ N₀` with `N ≡ 1` or `3 (mod 6)`
admits a Steiner triple system on `Fin N` with no `(j, j - 2)`-configuration
for any `4 ≤ j ≤ g`. -/
@[eval_problem]
theorem high_girth_steiner_triple_systems (g : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 1 ∨ N % 6 = 3) →
      ∃ S : Finset (Finset (Fin N)),
        (∀ e ∈ S, e.card = 3) ∧
        (∀ u v : Fin N, u ≠ v → ∃! e, e ∈ S ∧ u ∈ e ∧ v ∈ e) ∧
        (∀ j : ℕ, 4 ≤ j → j ≤ g →
          ¬ ∃ C : Finset (Finset (Fin N)), C ⊆ S ∧ C.card = j - 2 ∧
            (C.biUnion id).card ≤ j) := by
  sorry

end LeanEval.Combinatorics.HighGirthSteinerTripleSystems
