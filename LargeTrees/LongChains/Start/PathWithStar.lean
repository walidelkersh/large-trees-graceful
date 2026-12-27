import LargeTrees.LongChains.Start.InsideGraph

/-!
# Classes 3/4: a path with a star at its first vertex (Younso, `bounded_degree_arbitrary_chains.tex` §§2–3)

`SP`: a path `c 0 = x, …, c m` and one more neighbour `y` of `x`, where the tail starts. The core `spC` consists of the path and all other
neighbours of `x`. The lemmas give the hypotheses of `free_start`: forward start `m = 0`, backward start `m > 0`.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset SimpleGraph RandomTree
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n}

structure SP (G : SimpleGraph (Fin n)) (x : Fin n) (c : ℕ → Fin n) (m : ℕ) (y : Fin n) : Prop where
  c0 : c 0 = x
  adj : ∀ k < m, G.Adj (c k) (c (k+1))
  inj : Set.InjOn c (Set.Iic m)
  hy : G.Adj x y
  ne : ∀ k ≤ m, c k ≠ y

/-- The core. -/
noncomputable def spC (G : SimpleGraph (Fin n)) (x : Fin n) (c : ℕ → Fin n) (m : ℕ) (y : Fin n) : Finset (Fin n) := (range (m+1)).image c ∪ (G.neighborFinset x).erase y

/-- Marked vertices. -/
def spM (G : SimpleGraph (Fin n)) (x : Fin n) (c : ℕ → Fin n) (m : ℕ) : Set (Fin n) := {v | G.degree v ≠ 2 ∨ v = x ∨ G.Adj x v ∨ v = c m}

namespace SP
variable {c : ℕ → Fin n} {m : ℕ} {y : Fin n}

theorem mem {v : Fin n} : v ∈ spC G x c m y ↔ (∃ k ≤ m, c k = v) ∨ (v ≠ y ∧ G.Adj x v) := by
  rw [spC, mem_union, mem_image, mem_erase, mem_neighborFinset]; simp only [mem_range, Nat.lt_succ_iff]

variable (h : SP G x c m y) (R : Prune.Rooted G x)
include h

theorem up {k : ℕ} (hk : k < m) : R.p (c (k+1)) = c k := tail_up R h.c0 h.adj h.inj k hk
theorem ci {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (e : c i = c j) : i = j := h.inj (Set.mem_Iic.2 hi) (Set.mem_Iic.2 hj) e

theorem root : x ∈ spC G x c m y := mem.2 (.inl ⟨0, Nat.zero_le _, h.c0⟩)

theorem closed : ∀ v ∈ spC G x c m y, v ≠ x → R.p v ∈ spC G x c m y := fun v hv hvx => by
  rcases mem.1 hv with ⟨k, hk, rfl⟩ | ⟨_, h1⟩
  · rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact absurd h.c0 hvx
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
      rw [h.up R (by omega)]; exact mem.2 (.inl ⟨j, by omega, rfl⟩)
  · rw [R.first h1]; exact h.root

/-- An unmarked core vertex is an inner vertex of the path. -/
theorem free {v : Fin n} (hv : v ∈ spC G x c m y) (hvM : v ∉ spM G x c m) : ∃ k, 1 ≤ k ∧ k < m ∧ c k = v ∧ G.degree v = 2 := by
  have h1 : ¬ (G.degree v ≠ 2 ∨ v = x ∨ G.Adj x v ∨ v = c m) := hvM
  push_neg at h1
  rcases mem.1 hv with ⟨k, hk, rfl⟩ | ⟨_, h2⟩
  · refine ⟨k, Nat.pos_of_ne_zero fun h0 => h1.2.1 (by rw [h0, h.c0]), Nat.lt_of_le_of_ne hk fun h0 => h1.2.2.2 (by rw [h0]), rfl, h1.1⟩
  · exact absurd h2 h1.2.2.1

theorem child : ∀ v ∈ spC G x c m y, v ∉ spM G x c m → ∃ u ∈ spC G x c m y, u ≠ x ∧ R.p u = v ∧ ∀ u' ∈ spC G x c m y, u' ≠ x → R.p u' = v → u' = u := fun v hv hvM => by
  obtain ⟨k, h1, h2, rfl, -⟩ := h.free hv hvM
  refine ⟨c (k+1), mem.2 (.inl ⟨k+1, h2, rfl⟩), fun h3 => by have := h.ci h2 (Nat.zero_le _) (h3.trans h.c0.symm); omega, h.up R h2, fun u' hu' hux h3 => ?_⟩
  rcases mem.1 hu' with ⟨j, hj, rfl⟩ | ⟨_, h4⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by have : j ≠ 0 := fun h0 => hux (by rw [h0, h.c0]); omega⟩
    rw [h.up R (by omega)] at h3
    rw [h.ci (by omega) (by omega) h3]
  · rw [R.first h4] at h3; have := h.ci (Nat.zero_le _) h2.le (h.c0.trans h3); omega

theorem nbrs : ∀ v ∈ spC G x c m y, v ∉ spM G x c m → ∀ u, G.Adj v u → u ∈ spC G x c m y := fun v hv hvM u hu => by
  obtain ⟨k, h1, h2, rfl, h3⟩ := h.free hv hvM
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  have h4 : ({c j, c (j+1+1)} : Finset (Fin n)) = G.neighborFinset (c (j+1)) := by
    refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · rw [mem_neighborFinset]
      rcases mem_insert.1 hw with rfl | hw
      · exact (h.adj j (by omega)).symm
      · rw [mem_singleton.1 hw]; exact h.adj (j+1) h2
    · rw [card_neighborFinset_eq_degree, h3, card_pair fun e => by have := h.ci (by omega) h2 e; omega]
  have h5 : u ∈ G.neighborFinset (c (j+1)) := (G.mem_neighborFinset _ _).2 hu
  rw [← h4] at h5
  rcases mem_insert.1 h5 with rfl | h5
  · exact mem.2 (.inl ⟨j, by omega, rfl⟩)
  · rw [mem_singleton.1 h5]; exact mem.2 (.inl ⟨j+1+1, h2, rfl⟩)

/-- Number of marks. -/
theorem marks : ((spC G x c m y).filter (· ∈ spM G x c m)).card ≤ G.degree x + ((range (m+1)).filter fun k => G.degree (c k) ≠ 2).card + 1 := by
  have h1 : (spC G x c m y).filter (· ∈ spM G x c m) ⊆ insert x (insert (c m) ((G.neighborFinset x).erase y ∪ ((range (m+1)).filter fun k => G.degree (c k) ≠ 2).image c)) := fun v hv => by
    obtain ⟨h2, h3⟩ := mem_filter.1 hv
    rw [mem_insert, mem_insert, mem_union, mem_erase, mem_neighborFinset, mem_image]
    rcases mem.1 h2 with ⟨k, hk, rfl⟩ | h4
    · rcases h3 with h3 | h3 | h3 | h3
      · exact .inr (.inr (.inr ⟨k, mem_filter.2 ⟨mem_range.2 (by omega), h3⟩, rfl⟩))
      · exact .inl h3
      · exact .inr (.inr (.inl ⟨h.ne k hk, h3⟩))
      · exact .inr (.inl h3)
    · exact .inr (.inr (.inl h4))
  have h2 : ((G.neighborFinset x).erase y).card + 1 = G.degree x := by
    rw [card_erase_add_one ((G.mem_neighborFinset _ _).2 h.hy), card_neighborFinset_eq_degree]
  calc _ ≤ _ := card_le_card h1
    _ ≤ (((G.neighborFinset x).erase y ∪ ((range (m+1)).filter fun k => G.degree (c k) ≠ 2).image c).card + 1) + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
    _ ≤ ((((G.neighborFinset x).erase y).card + ((range (m+1)).filter fun k => G.degree (c k) ≠ 2).card) + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) 1) 1
    _ = _ := by omega

theorem card_le : (spC G x c m y).card ≤ m + G.degree x := by
  have h2 : ((G.neighborFinset x).erase y).card + 1 = G.degree x := by
    rw [card_erase_add_one ((G.mem_neighborFinset _ _).2 h.hy), card_neighborFinset_eq_degree]
  have h3 := card_union_le ((range (m+1)).image c) ((G.neighborFinset x).erase y)
  have h4 := card_image_le (s := range (m+1)) (f := c)
  rw [card_range] at h4
  rw [spC]; omega

include R in
theorem coef : cf G (spC G x c m y) x x = G.degree x - 2 := by
  have h1 : ((spC G x c m y).erase x).filter (fun u => R.p u = x) = (G.neighborFinset x).erase y := by
    ext u; rw [mem_filter, mem_erase, mem_erase, mem_neighborFinset, mem]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 := R.step u h1
      rw [h3] at h4
      refine ⟨?_, h4.symm⟩
      rcases h2 with ⟨k, hk, rfl⟩ | h2
      · exact h.ne k hk
      · exact h2.1
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2.ne.symm, .inr ⟨h1, h2⟩⟩, R.first h2⟩
  have h2 : ((G.neighborFinset x).erase y).card + 1 = G.degree x := by
    rw [card_erase_add_one ((G.mem_neighborFinset _ _).2 h.hy), card_neighborFinset_eq_degree]
  rw [cf_root R (h.closed R), h1, ← h2]; push_cast; ring

include R in
/-- A tail starting with `y` avoids the core. -/
theorem tail {w : ℕ → Fin n} {t : ℕ} (w0 : w 0 = x) (w1 : w 1 = y) (wadj : ∀ k < t, G.Adj (w k) (w (k+1))) (winj : Set.InjOn w (Set.Iic t)) : ∀ k, 1 ≤ k → k ≤ t → w k ∉ spC G x c m y := by
  have hw : ∀ k < t, R.p (w (k+1)) = w k := tail_up R w0 wadj winj
  have key : ∀ j ≤ m, ∀ k, 1 ≤ k → k ≤ t → c j ≠ w k := fun j => by
    induction j with
    | zero => intro _ k h1 h2 h3; have := winj (Set.mem_Iic.2 h2) (Set.mem_Iic.2 (Nat.zero_le _)) (h3.symm.trans (h.c0.trans w0.symm)); omega
    | succ j ih =>
      intro hj k h1 h2 h3
      rcases Nat.lt_or_ge 1 k with h4 | h4
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k-1, by omega⟩
        have h5 := h.up R (k := j) (by omega)
        rw [h3, hw i (by omega)] at h5
        exact ih (by omega) i (by omega) (by omega) h5.symm
      · exact h.ne _ hj (by rw [h3, show k = 1 by omega, w1])
  intro k h1 h2 h3
  rcases mem.1 h3 with ⟨j, hj, h4⟩ | ⟨h4, h5⟩
  · exact key j hj k h1 h2 h4
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k-1, by omega⟩
    have h6 := R.first h5
    rw [hw i (by omega), ← w0] at h6
    have := winj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (Nat.zero_le _)) h6
    exact h4 (by rw [this, zero_add, w1])

end SP
end LargeTrees.LongChains
