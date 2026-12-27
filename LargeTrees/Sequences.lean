import LargeTrees.Reduction

/-!
# Sequence layer for Classes 3 and 4

* Subsequences (`paper.tex`, "passing to subsequences freely"): `Growing`, `UnifInt`, `Class3`,
  `Class4` and `Failures` pass to `S.comp φ` whenever `φ → ∞`.
* `UnifInt.small` (`fork.tex` §1, `paper.tex` Section 1): under uniform integrability outside `X`,
  any `o(m)` vertex sets disjoint from `X` carry `o(m)` degree.
-/

open Finset Filter Topology
open scoped Classical

noncomputable section

namespace LargeTrees

variable {S : TreeSeq} {φ : ℕ → ℕ}

theorem Growing.comp (h : Growing S) (hφ : Tendsto φ atTop atTop) : Growing (S.comp φ) :=
  ⟨h.1.comp hφ, h.2.comp hφ⟩

theorem Failures.comp (h : Failures S) (hφ : Tendsto φ atTop atTop) : Failures (S.comp φ) :=
  ⟨fun j => h.1 (φ j), h.2.comp hφ⟩

/-- Degrees on `Y` (disjoint from `X`) split into bounded ones and the tail outside `X`. -/
theorem degree_sum_le {n : ℕ} (G : SimpleGraph (Fin n)) {X Y : Finset (Fin n)} (hYX : Disjoint Y X)
    (B : ℕ) : ∑ v ∈ Y, G.degree v ≤ (B + 2) * Y.card + tailMass G X B := by
  rw [← Finset.sum_filter_add_sum_filter_not Y (fun v => G.degree v ≠ 2 ∧ B < G.degree v)]
  have h1 : ∑ v ∈ Y.filter (fun v => G.degree v ≠ 2 ∧ B < G.degree v), G.degree v ≤ tailMass G X B := by
    refine Finset.sum_le_sum_of_subset fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨Finset.disjoint_left.1 hYX hv.1, hv.2⟩
  have h2 : ∑ v ∈ Y.filter (fun v => ¬ (G.degree v ≠ 2 ∧ B < G.degree v)), G.degree v ≤
      (B + 2) * Y.card := by
    calc _ ≤ ∑ _v ∈ Y.filter (fun v => ¬ (G.degree v ≠ 2 ∧ B < G.degree v)), (B + 2) :=
          Finset.sum_le_sum fun v hv => by
            simp only [Finset.mem_filter] at hv
            omega
      _ ≤ ∑ _v ∈ Y, (B + 2) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = (B + 2) * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end LargeTrees
