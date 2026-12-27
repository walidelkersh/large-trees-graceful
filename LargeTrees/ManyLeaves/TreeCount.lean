import LargeTrees.ManyLeaves.AlongFailures

/-!
# Class 2, large sites: the core of the tree and its counts

`core G Y`: all vertices but the leaves at `Y`. **`core_facts`**: its demands. **`sum_children`**: vertices have few children that are no leaves.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

namespace LargeTrees.ManyLeaves

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- All vertices but the leaves at `Y`. -/
noncomputable def core (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) : Finset (Fin n) := univ.filter fun x => ¬ (G.degree x = 1 ∧ ∃ y ∈ Y, G.Adj x y)

/-- Children of `m` that are no leaves. -/
noncomputable def inner {v : Fin n} (T : Prune.Rooted G v) (m : Fin n) : Finset (Fin n) := univ.filter fun c => c ≠ v ∧ T.p c = m ∧ G.degree c ≠ 1

theorem parent_inner {v : Fin n} (T : Prune.Rooted G v) (hv : G.degree v ≠ 1) (x : Fin n) : G.degree (T.p x) ≠ 1 := fun h1 => by
  by_cases hxv : x = v
  · rw [hxv, T.top] at h1; exact hv h1
  have hpv : T.p x ≠ v := fun e => hv (e ▸ h1)
  have h2 := leaf_unique h1 (T.step x hxv).symm (T.step _ hpv)
  have h3 := T.decrease x hxv
  have h4 := T.decrease _ hpv
  rw [← h2] at h4; omega

theorem core_facts {v : Fin n} (T : Prune.Rooted G v) (hv : G.degree v ≠ 1) {Y : Finset (Fin n)} :
    (∀ x, T.p x ∈ core G Y) ∧ (∀ x, G.degree x ≠ 1 → x ∈ core G Y) ∧ (∀ x, T.p x ∉ Y → x ∈ core G Y) ∧ (∀ m ∈ Y, demand T.p (core G Y) m = pile G m) ∧
      (∀ m, m ∉ Y → demand T.p (core G Y) m = 0) ∧ ∀ m, m ≠ v → ((core G Y).filter fun c => T.p c = m).card ≤ (inner T m).card ∨ m ∉ Y := by
  have mC : ∀ x, x ∈ core G Y ↔ ¬ (G.degree x = 1 ∧ ∃ y ∈ Y, G.Adj x y) := fun x => by simp [core]
  have adj : ∀ x, G.degree x = 1 → ∀ y, G.Adj x y → T.p x = y := fun x hx y hy =>
    leaf_unique hx (T.step x fun e => hv (e ▸ hx)) hy
  refine ⟨fun x => (mC _).2 fun h => parent_inner T hv x h.1, fun x hx => (mC x).2 fun h => hx h.1, fun x hx => (mC x).2 fun ⟨h1, y, hy, h2⟩ =>
    hx (adj x h1 y h2 ▸ hy), fun m hm => ?_, fun m hm => ?_, fun m hmv => ?_⟩
  · unfold demand pile
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mC, not_not]
    constructor
    · rintro ⟨⟨h1, y, hy, h2⟩, h3⟩
      exact ⟨by rw [← h3, adj x h1 y h2]; exact h2.symm, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, m, hm, h1.symm⟩, adj x h2 m h1.symm⟩
  · unfold demand
    rw [filter_eq_empty_iff.2, card_empty]
    rintro x - ⟨h1, h2⟩
    rw [mC, not_not] at h1
    obtain ⟨h1, y, hy, h3⟩ := h1
    exact hm (by rw [← h2, adj x h1 y h3]; exact hy)
  · by_cases hm : m ∈ Y
    · left
      refine card_le_card fun c hc => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hc
      have hcv : c ≠ v := fun e => hmv (by rw [← h2, e, T.top])
      exact mem_filter.2 ⟨mem_univ _, hcv, h2, fun h3 => (mC c).1 h1 ⟨h3, m, hm, h2 ▸ T.step c hcv⟩⟩
    · exact Or.inr hm

theorem sum_children (hn : 2 ≤ n) (ht : G.IsTree) {v : Fin n} (T : Prune.Rooted G v) (hv : G.degree v ≠ 1) (X : Finset (Fin n)) :
    ∑ m ∈ X, (inner T m).card ≤ X.card + (leafParents G).card := by
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin n), I = univ.filter fun x => G.degree x ≠ 1 := ⟨_, rfl⟩
  have mI : ∀ x, x ∈ I ↔ G.degree x ≠ 1 := fun x => by simp [hI]
  -- all inner vertices but the root have a parent
  have h1 : ∑ m ∈ I, (inner T m).card = (I.erase v).card := by
    rw [card_eq_sum_card_fiberwise (f := T.p) (t := I) fun x _ => (mI _).2 (parent_inner T hv x)]
    refine sum_congr rfl fun m _ => congrArg card ?_
    ext c; simp only [inner, mem_filter, mem_univ, true_and, mem_erase, mI]; tauto
  have h2 : (I.erase v).card + 1 = I.card := card_erase_add_one ((mI v).2 hv)
  -- an inner vertex without inner child has a leaf
  have h3 : I.filter (fun m => (inner T m).card = 0) ⊆ leafParents G := fun m hm => by
    obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
    have hd := degree_pos ht hn m
    have hd2 : 2 ≤ G.degree m := by have := (mI m).1 hm1; omega
    have hN : ∃ c, G.Adj m c ∧ (m ≠ v → c ≠ T.p m) := by
      by_cases hmv : m = v
      · obtain ⟨c, hc⟩ := card_pos.1 (by rw [G.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset m).card)
        exact ⟨c, (G.mem_neighborFinset _ _).1 hc, fun h => absurd hmv h⟩
      · obtain ⟨c, hc⟩ := card_pos.1 (by rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 (T.step m hmv)), G.card_neighborFinset_eq_degree]; omega :
          0 < ((G.neighborFinset m).erase (T.p m)).card)
        obtain ⟨h4, h5⟩ := mem_erase.1 hc
        exact ⟨c, (G.mem_neighborFinset _ _).1 h5, fun _ => h4⟩
    obtain ⟨c, hc, hc'⟩ := hN
    have hpc : c ≠ v ∧ T.p c = m := by
      rcases T.all hc with h | h
      · by_cases hmv : m = v
        · exact absurd h (fun h => by rw [hmv, T.top] at h; exact G.loopless v (by rw [hmv, ← h] at hc; exact hc))
        · exact absurd h.symm (hc' hmv)
      · refine ⟨fun e => ?_, h⟩
        rw [e, T.top] at h; rw [e, h] at hc; exact G.loopless m hc
    refine mem_filter.2 ⟨mem_univ _, c, hc, Classical.byContradiction fun h => ?_⟩
    have : c ∈ inner T m := mem_filter.2 ⟨mem_univ _, hpc.1, hpc.2, h⟩
    rw [card_eq_zero.1 hm2] at this; exact not_mem_empty _ this
  have h4 : ∀ m ∈ I, 1 ≤ (inner T m).card + if (inner T m).card = 0 then 1 else 0 := fun m _ => by split_ifs <;> omega
  -- the excess
  have h5 : ∑ m ∈ I, ((inner T m).card - 1) + I.card ≤ ∑ m ∈ I, (inner T m).card + (leafParents G).card := by
    have h6 := card_le_card h3
    rw [card_filter] at h6
    calc _ = ∑ m ∈ I, ((inner T m).card - 1 + 1) := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ = ∑ m ∈ I, ((inner T m).card + if (inner T m).card = 0 then 1 else 0) := sum_congr rfl fun m _ => by split_ifs <;> omega
      _ ≤ _ := by rw [sum_add_distrib]; omega
  have h7 : ∑ m ∈ X, (inner T m).card ≤ X.card + ∑ m ∈ X, ((inner T m).card - 1) := by
    calc _ ≤ ∑ m ∈ X, (1 + ((inner T m).card - 1)) := sum_le_sum fun m _ => by omega
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have h8 : ∑ m ∈ X, ((inner T m).card - 1) ≤ ∑ m ∈ I, ((inner T m).card - 1) := by
    refine sum_le_sum_of_ne_zero fun m _ h => (mI m).2 fun h9 => ?_
    obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < (inner T m).card)
    exact parent_inner T hv c (by rw [(mem_filter.1 hc).2.2.1]; exact h9)
  omega

/-- Size of the core. -/
theorem card_core {v : Fin n} (T : Prune.Rooted G v) (hv : G.degree v ≠ 1) {Y : Finset (Fin n)} :
    (core G Y).card + leafCount G ≤ n + ∑ x ∈ univ \ Y, pile G x := by
  obtain ⟨-, -, -, h1, h2, -⟩ := core_facts T hv
  have h3 : (univ \ core G Y).card = ∑ m ∈ Y, pile G m := by
    rw [card_eq_sum_card_fiberwise (f := T.p) (t := Y) fun x hx => ?_]
    · refine sum_congr rfl fun m hm => ?_
      rw [← h1 m hm]; unfold demand; congr 1; ext x; simp
    · by_contra h
      have := h2 _ h
      unfold demand at this
      rw [card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_univ x) ⟨(mem_sdiff.1 hx).2, rfl⟩
  have h4 := card_sdiff_add_card_eq_card (subset_univ (core G Y))
  rw [card_univ, Fintype.card_fin] at h4
  have h5 := sum_sdiff (f := pile G) (subset_univ Y)
  rw [sum_pile] at h5
  omega

end LargeTrees.ManyLeaves
