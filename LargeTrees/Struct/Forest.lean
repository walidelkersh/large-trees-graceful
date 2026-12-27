import Mathlib
import Graceful.Rooted

/-!
# The forest far from a separator

`F`: a set of vertices of a rooted tree, `Ch R F u` the children of `u` in `F`. `β v` counts the vertices above `v` in `F`
with at least two children. `level_le`, `level_succ`: few tops give few vertices without children at every level.
`rail`: the chain above `v`. `Far G X`: vertices outside `X` without neighbours in `X`; it has few tops (`far_tops`).
-/

noncomputable section

namespace LargeTrees.Struct
open Finset SimpleGraph RandomTree RandomTree.Prune Function
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)}

/-- Recursion along the parent function. -/
theorem exists_rec {α : Type} (R : Rooted G z) (a : Fin (m+1) → α) (Q : Fin (m+1) → Prop) (g : Fin (m+1) → α → α) :
    ∃ β : Fin (m+1) → α, ∀ v, β v = if v ≠ z ∧ Q v then g v (β (R.p v)) else a v := by
  let b : ℕ → Fin (m+1) → α := fun k => Nat.rec a (fun _ b v => if v ≠ z ∧ Q v then g v (b (R.p v)) else a v) k
  have hb (k v) : b (k+1) v = if v ≠ z ∧ Q v then g v (b k (R.p v)) else a v := rfl
  have h1 : ∀ k l v, rank G z v < k → rank G z v < l → b k v = b l v := by
    intro k
    induction k with
    | zero => intro l v h; omega
    | succ k ih =>
      intro l v h h'
      obtain ⟨l, rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
      rw [hb, hb]
      by_cases h2 : v ≠ z ∧ Q v
      · rw [if_pos h2, if_pos h2, ih l (R.p v) (by have := R.decrease v h2.1; omega) (by have := R.decrease v h2.1; omega)]
      · rw [if_neg h2, if_neg h2]
  refine ⟨fun v => b (rank G z v + 1) v, fun v => ?_⟩
  show b (rank G z v + 1) v = _
  rw [hb]
  by_cases h2 : v ≠ z ∧ Q v
  · rw [if_pos h2, if_pos h2, h1 _ (rank G z (R.p v) + 1) _ (R.decrease v h2.1) (Nat.lt_succ_self _)]
  · rw [if_neg h2, if_neg h2]

/-- Children in `F`. -/
def Ch (R : Rooted G z) (F : Finset (Fin (m+1))) (u : Fin (m+1)) : Finset (Fin (m+1)) := F.filter fun v => R.p v = u

theorem ch_le (R : Rooted G z) {F : Finset (Fin (m+1))} (hz : z ∉ F) (u : Fin (m+1)) : (Ch R F u).card ≤ G.degree u := by
  rw [← card_neighborFinset_eq_degree]
  refine card_le_card fun v hv => (mem_neighborFinset _ _ _).2 ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hv
  have := R.step v fun h => hz (h ▸ h1)
  rw [h2] at this; exact this.symm

/-- `β` counts branch vertices above. -/
def Lev (R : Rooted G z) (F : Finset (Fin (m+1))) (β : Fin (m+1) → ℕ) : Prop :=
  ∀ v ∈ F, β v = if R.p v ∈ F then β (R.p v) + (if 2 ≤ (Ch R F (R.p v)).card then 1 else 0) else 0

theorem exists_lev (R : Rooted G z) {F : Finset (Fin (m+1))} (hz : z ∉ F) : ∃ β, Lev R F β := by
  obtain ⟨β, h⟩ := exists_rec R (fun _ => 0) (fun v => R.p v ∈ F)
    fun v b => b + if 2 ≤ (Ch R F (R.p v)).card then 1 else 0
  refine ⟨β, fun v hv => ?_⟩
  rw [h v]
  by_cases h1 : R.p v ∈ F
  · rw [if_pos h1, if_pos ⟨fun h2 => hz (h2 ▸ hv), h1⟩]
  · rw [if_neg h1, if_neg fun h2 => h1 h2.2]

/-- Vertices of level `i` whose parent is missing or has two children. -/
def Sta (R : Rooted G z) (F : Finset (Fin (m+1))) (β : Fin (m+1) → ℕ) (i : ℕ) : Finset (Fin (m+1)) :=
  F.filter fun v => β v = i ∧ (R.p v ∈ F → 2 ≤ (Ch R F (R.p v)).card)

theorem level_le {R : Rooted G z} {F : Finset (Fin (m+1))} {β : Fin (m+1) → ℕ} (h : Lev R F β) (i : ℕ) :
    (F.filter fun v => β v = i ∧ (Ch R F v).card ≠ 1).card ≤ (Sta R F β i).card := by
  let V := F.filter fun v => β v = i
  have h1 : (V.filter fun v => ¬ (R.p v ∈ F → 2 ≤ (Ch R F (R.p v)).card)).card ≤ (V.filter fun v => ¬ (Ch R F v).card ≠ 1).card := by
    refine card_le_card_of_injOn R.p (fun v hv => ?_) fun v hv v' hv' he => ?_
    · obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hv)
      obtain ⟨h4, h5⟩ := mem_filter.1 h2
      push_neg at h3
      have h6 : 0 < (Ch R F (R.p v)).card := card_pos.2 ⟨v, mem_filter.2 ⟨h4, rfl⟩⟩
      have h7 := h v h4
      rw [if_pos h3.1, if_neg (by omega)] at h7
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨h3.1, by omega⟩, by omega⟩)
    · obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hv)
      obtain ⟨h2', _⟩ := mem_filter.1 (mem_coe.1 hv')
      push_neg at h3
      exact card_le_one.1 (by omega : (Ch R F (R.p v)).card ≤ 1) v (mem_filter.2 ⟨(mem_filter.1 h2).1, rfl⟩) v'
        (mem_filter.2 ⟨(mem_filter.1 h2').1, he.symm⟩)
  have h2 := filter_card_add_filter_neg_card_eq_card (s:=V) fun v => R.p v ∈ F → 2 ≤ (Ch R F (R.p v)).card
  have h3 := filter_card_add_filter_neg_card_eq_card (s:=V) fun v => (Ch R F v).card ≠ 1
  have e1 : V.filter (fun v => R.p v ∈ F → 2 ≤ (Ch R F (R.p v)).card) = Sta R F β i := filter_filter _ _ _
  have e2 : V.filter (fun v => (Ch R F v).card ≠ 1) = F.filter fun v => β v = i ∧ (Ch R F v).card ≠ 1 := filter_filter _ _ _
  rw [← e1, ← e2]
  omega

theorem level_succ {R : Rooted G z} {F : Finset (Fin (m+1))} (hz : z ∉ F) {β : Fin (m+1) → ℕ} (h : Lev R F β) (i : ℕ) :
    ∃ A ⊆ F, A.card ≤ (Sta R F β i).card ∧ (Sta R F β (i+1)).card ≤ ∑ v ∈ A, G.degree v := by
  refine ⟨F.filter fun v => β v = i ∧ (Ch R F v).card ≠ 1, filter_subset _ _, level_le h i, ?_⟩
  refine le_trans (card_le_card fun v hv => ?_) (card_biUnion_le.trans (sum_le_sum fun u _ => ch_le R hz u))
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hv
  have h4 := h v h1
  by_cases h5 : R.p v ∈ F
  · have h6 := h3 h5
    rw [if_pos h5, if_pos h6] at h4
    exact mem_biUnion.2 ⟨R.p v, mem_filter.2 ⟨h5, by omega, by omega⟩, mem_filter.2 ⟨h1, rfl⟩⟩
  · rw [if_neg h5] at h4; omega

theorem level_zero {R : Rooted G z} {F : Finset (Fin (m+1))} {β : Fin (m+1) → ℕ} (h : Lev R F β) :
    (Sta R F β 0).card ≤ (F.filter fun v => R.p v ∉ F).card := by
  refine card_le_card fun v hv => ?_
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hv
  refine mem_filter.2 ⟨h1, fun h5 => ?_⟩
  have h4 := h v h1
  rw [if_pos h5, if_pos (h3 h5)] at h4; omega

/-- The chain above `v`. -/
theorem rail {R : Rooted G z} {F : Finset (Fin (m+1))} (hz : z ∉ F) {β : Fin (m+1) → ℕ} (h : Lev R F β) :
    ∀ k v, rank G z v = k → v ∈ F → ∃ n, (∀ i ≤ n, R.p^[i] v ∈ F) ∧ R.p^[n+1] v ∉ F ∧
      β v ≤ ((Icc 1 n).filter fun i => 2 ≤ (Ch R F (R.p^[i] v)).card).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hk hv
    have h1 := h v hv
    by_cases h2 : R.p v ∈ F
    · rw [if_pos h2] at h1
      obtain ⟨n, h3, h4, h5⟩ := ih _ (hk ▸ R.decrease v fun h => hz (h ▸ hv)) (R.p v) rfl h2
      refine ⟨n+1, fun i hi => ?_, h4, ?_⟩
      · cases i with
        | zero => exact hv
        | succ i => exact h3 i (by omega)
      · let A := (Icc 1 n).filter fun i => 2 ≤ (Ch R F (R.p^[i] (R.p v))).card
        let B : Finset ℕ := if 2 ≤ (Ch R F (R.p v)).card then {1} else ∅
        have h6 : A.image (· + 1) ∪ B ⊆ (Icc 1 (n+1)).filter fun i => 2 ≤ (Ch R F (R.p^[i] v)).card := by
          refine union_subset (fun j hj => ?_) fun j hj => ?_
          · obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
            obtain ⟨h7, h8⟩ := mem_filter.1 hi
            have h7 := mem_Icc.1 h7
            exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h8⟩
          · by_cases h7 : 2 ≤ (Ch R F (R.p v)).card
            · simp only [B, if_pos h7, mem_singleton] at hj
              subst hj
              exact mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, h7⟩
            · simp only [B, if_neg h7, not_mem_empty] at hj
        have h7 : Disjoint (A.image (· + 1)) B := disjoint_left.2 fun j hj hj' => by
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
          have h7 := (mem_Icc.1 (mem_filter.1 hi).1).1
          by_cases h8 : 2 ≤ (Ch R F (R.p v)).card
          · simp only [B, if_pos h8, mem_singleton] at hj'; omega
          · simp only [B, if_neg h8, not_mem_empty] at hj'
        refine le_trans ?_ (card_le_card h6)
        rw [card_union_of_disjoint h7, card_image_of_injective _ fun i j h => Nat.succ.inj h, h1]
        refine Nat.add_le_add h5 ?_
        simp only [B]; split <;> simp
    · rw [if_neg h2] at h1
      exact ⟨0, fun i hi => by rw [Nat.le_zero.1 hi]; exact hv, h2, by rw [h1]; exact Nat.zero_le _⟩

/-- Vertices outside `X` without neighbours in `X`. -/
def Far (G : SimpleGraph (Fin (m+1))) (X : Finset (Fin (m+1))) : Finset (Fin (m+1)) :=
  univ.filter fun v => v ∉ X ∧ ∀ s ∈ X, ¬ G.Adj v s

/-- Contacts of `X` with a further neighbour. -/
def Kon (G : SimpleGraph (Fin (m+1))) (X : Finset (Fin (m+1))) : Finset (Fin (m+1)) :=
  univ.filter fun v => v ∉ X ∧ (∃ s ∈ X, G.Adj v s) ∧ 2 ≤ G.degree v

theorem two_le_degree {v a b : Fin (m+1)} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) : 2 ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_pair hab]
  refine card_le_card fun x hx => ?_
  rcases mem_insert.1 hx with rfl | hx
  · exact (mem_neighborFinset _ _ _).2 ha
  · rw [mem_singleton.1 hx]; exact (mem_neighborFinset _ _ _).2 hb

theorem far_tops (R : Rooted G z) {X : Finset (Fin (m+1))} (hz : z ∈ X) :
    ((Far G X).filter fun v => R.p v ∉ Far G X).card ≤ ∑ c ∈ Kon G X, G.degree c := by
  have h1 : (Far G X).filter (fun v => R.p v ∉ Far G X) ⊆ (Kon G X).biUnion fun c => G.neighborFinset c := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    obtain ⟨_, h3, h4⟩ := mem_filter.1 h1
    have h5 := R.step v fun h => h3 (h ▸ hz)
    have h6 : R.p v ∉ X := fun h => h4 _ h h5
    have h7 : ∃ s ∈ X, G.Adj (R.p v) s := by
      by_contra h7
      push_neg at h7
      exact h2 (mem_filter.2 ⟨mem_univ _, h6, h7⟩)
    obtain ⟨s, hs, h8⟩ := h7
    exact mem_biUnion.2 ⟨R.p v, mem_filter.2 ⟨mem_univ _, h6, ⟨s, hs, h8⟩, two_le_degree h5.symm h8 fun h => h3 (h ▸ hs)⟩,
      (mem_neighborFinset _ _ _).2 h5.symm⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun c _ => ?_))
  rw [card_neighborFinset_eq_degree]

/-- Contacts of `X` come from `HD` or from the other vertices of `X`. -/
theorem kon_le {HD X : Finset (Fin (m+1))} (hX : HD ⊆ X) : (Kon G X).card ≤ (Kon G HD).card + ∑ s ∈ X \ HD, G.degree s := by
  have h1 : Kon G X ⊆ Kon G HD ∪ (X \ HD).biUnion fun s => G.neighborFinset s := by
    intro v hv
    obtain ⟨_, h1, ⟨s, hs, h2⟩, h3⟩ := mem_filter.1 hv
    by_cases h4 : s ∈ HD
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, fun h => h1 (hX h), ⟨s, h4, h2⟩, h3⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨s, mem_sdiff.2 ⟨hs, h4⟩, (mem_neighborFinset _ _ _).2 h2.symm⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans
    (sum_le_sum fun c _ => ?_)) _))
  rw [card_neighborFinset_eq_degree]

end LargeTrees.Struct
