import Mathlib
import EvalTools.Markers

/-!
# Ringel's tree packing conjecture for large $n$

Ringel (1963) conjectured that for every positive integer `n` and every tree
`T` with `n` edges (i.e. `n + 1` vertices), the complete graph `K_{2n+1}` can
be decomposed into `2n + 1` edge-disjoint copies of `T`.

Montgomery, Pokrovskiy, and Sudakov proved Ringel's conjecture for all
sufficiently large `n` (establishing at the same time Kotzig's conjecture on
cyclic decompositions for large `n`).

Reference: Richard Montgomery, Alexey Pokrovskiy, and Benny Sudakov,
*A proof of Ringel's conjecture*, Geom. Funct. Anal. 31 (2021), 663–720
(arXiv:2001.02665), Theorem 1.2.
https://arxiv.org/abs/2001.02665
-/

set_option autoImplicit false

namespace LeanEval.Combinatorics.RingelTreePacking

open SimpleGraph

/-- Whether `u` and `v` are joined by an edge in the copy of `T` embedded via
the injective map `f : Fin (n + 1) ↪ Fin (2 * n + 1)`. -/
def copyAdj {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (f : Fin (n + 1) ↪ Fin (2 * n + 1)) (u v : Fin (2 * n + 1)) : Prop :=
  ∃ a b : Fin (n + 1), T.Adj a b ∧ f a = u ∧ f b = v

/-- **Montgomery–Pokrovskiy–Sudakov theorem (Ringel's conjecture for large
`n`)** (Theorem 1.2): there exists `n₀ : ℕ` such that for every `n ≥ n₀`
and every tree `T` on `n + 1` vertices, the complete graph on `2n + 1`
vertices admits an edge-decomposition into `2n + 1` edge-disjoint copies of
`T`. -/
@[eval_problem]
theorem ringel_tree_packing_large_n :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (T : SimpleGraph (Fin (n + 1))), T.IsTree →
        ∃ f : Fin (2 * n + 1) → (Fin (n + 1) ↪ Fin (2 * n + 1)),
          (∀ u v : Fin (2 * n + 1), u ≠ v →
            ∃ i : Fin (2 * n + 1), copyAdj T (f i) u v) ∧
          (∀ i j : Fin (2 * n + 1), i ≠ j →
            ∀ u v : Fin (2 * n + 1), copyAdj T (f i) u v → ¬ copyAdj T (f j) u v) := by
  sorry

end LeanEval.Combinatorics.RingelTreePacking
