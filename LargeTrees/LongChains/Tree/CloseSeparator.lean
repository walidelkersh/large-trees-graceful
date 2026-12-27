import LargeTrees.Place.Closure

/-!
# Class 4: closing the separator

`Tight G B`: every vertex outside `B` has at most one neighbour in `B`. `hull G Y`: smallest tight set that contains `Y`.
**`hull_card`**: for a connected start `A` (it has `|A|-1` inner edges) the hull of `A ∪ J` has at most `|A| + 2|J|` vertices.
Without connectedness this fails: path with parent array `[-1,0,1,2,3]`, `A = {0,4}`, `J = {2}`: the hull has 5 vertices, two of them new, for one inserted vertex.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree RandomTree.Prune
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n}

def Tight (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) : Prop := ∀ v, v ∉ B → (previous G B v).card ≤ 1

/-- Smallest tight set containing `Y`. -/
def hull (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) : Finset (Fin n) := univ.filter fun v => ∀ B, Y ⊆ B → Tight G B → v ∈ B

theorem hull_sub {Y B : Finset (Fin n)} (h : Y ⊆ B) (hB : Tight G B) : hull G Y ⊆ B := fun _ hv => (mem_filter.1 hv).2 B h hB
theorem sub_hull (Y : Finset (Fin n)) : Y ⊆ hull G Y := fun _ hv => mem_filter.2 ⟨mem_univ _, fun _ h _ => h hv⟩

theorem prev_mem {B : Finset (Fin n)} {v w : Fin n} : w ∈ previous G B v ↔ w ∈ B ∧ G.Adj v w := by simp [previous]

theorem hull_tight (Y : Finset (Fin n)) : Tight G (hull G Y) := fun v hv => by
  have h : ∃ B, Y ⊆ B ∧ Tight G B ∧ v ∉ B := by
    by_contra h; push_neg at h
    exact hv (mem_filter.2 ⟨mem_univ _, h⟩)
  obtain ⟨B, h1, h2, h3⟩ := h
  exact (card_le_card fun w hw => prev_mem.2 ⟨hull_sub h1 h2 (prev_mem.1 hw).1, (prev_mem.1 hw).2⟩).trans (h2 v h3)

/-- **The hull is small.** -/
theorem hull_card (ht : G.IsTree) {A : Finset (Fin n)} (hA : A.card ≤ (internal G A).card + 1) (hne : A.Nonempty) (J : Finset (Fin n)) : (hull G (A ∪ J)).card ≤ A.card + 2 * J.card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by obtain ⟨v, -⟩ := hne; have := v.2; omega⟩
  let P : Finset (Finset (Fin (m+1))) := univ.filter fun B => A ∪ J ⊆ B ∧ (internal G A).card + 2 * (B.card - (A ∪ J).card) ≤ (internal G B).card
  have mono : (internal G A).card ≤ (internal G (A ∪ J)).card := card_le_card (inter_subset_inter_left (sym2_mono subset_union_left))
  obtain ⟨B, hB, hmax⟩ := exists_max_image P card ⟨A ∪ J, mem_filter.2 ⟨mem_univ _, subset_rfl, by omega⟩⟩
  obtain ⟨h1, h2⟩ := (mem_filter.1 hB).2
  have h3 : Tight G B := fun v hv => by
    by_contra h4
    have h5 := LargeTrees.Place.internal_add (G := G) hv
    have h6 := card_insert_of_not_mem hv
    have h7 := card_le_card h1
    have h8 := hmax (insert v B) (mem_filter.2 ⟨mem_univ _, h1.trans (subset_insert _ _), by omega⟩)
    omega
  have h4 := LargeTrees.Place.internal_le ht (hne.mono (subset_union_left.trans h1))
  have h5 := card_union_le A J
  have h6 := card_le_card h1
  have h7 := card_le_card (hull_sub h1 h3)
  omega

end LargeTrees.LongChains
