import LargeTrees.Start.TileTree
import LargeTrees.Struct.Cut
import LargeTrees.Struct.UnbalancedSubtrees
import LargeTrees.Struct.Window

/-!
# The periodic start

`start_two`: a path with leaves and separated copies of an unbalanced tree give a start; other copies serve as cells.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function LargeTrees.Struct LargeTrees.Start
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))}

theorem sub_insert {Q : Finset (Fin (m+1))} (h : Struct.Sub G Q) {v a : Fin (m+1)} (ha : a ∈ Q) (hv : G.Adj v a) : Struct.Sub G (insert v Q) := by
  by_cases h1 : v ∈ Q
  · rwa [insert_eq_of_mem h1]
  · unfold Struct.Sub at h ⊢
    rw [internal_add h1, card_insert_of_not_mem h1]
    have : 0 < (previous G Q v).card := card_pos.2 ⟨a, mem_inter.2 ⟨ha, (mem_neighborFinset _ _ _).2 hv⟩⟩
    omega

theorem sub_path {y : ℕ → Fin (m+1)} {n : ℕ} (h : ∀ i, i + 1 < n → G.Adj (y (i+1)) (y i)) : ∀ k ≤ n, Struct.Sub G ((range k).image y) := by
  intro k
  induction k with
  | zero => intro _; unfold Struct.Sub; simp
  | succ k ih =>
    intro hk
    rw [range_succ, image_insert]
    rcases k with _ | k
    · unfold Struct.Sub; simp
    · exact sub_insert (ih (by omega)) (mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_self k))) (h k (by omega))

theorem sub_hang {Q : Finset (Fin (m+1))} (h : Struct.Sub G Q) {ι : Type} (l : ι → Fin (m+1)) : ∀ F : Finset ι,
    (∀ i ∈ F, ∃ a ∈ Q, G.Adj (l i) a) → Struct.Sub G (Q ∪ F.image l) := by
  intro F
  induction F using Finset.induction_on with
  | empty => intro _; simpa using h
  | insert i F hi ih =>
    intro h1
    obtain ⟨a, h2, h3⟩ := h1 i (mem_insert_self _ _)
    rw [image_insert, union_insert]
    exact sub_insert (ih fun i' hi' => h1 i' (mem_insert_of_mem hi')) (mem_union_left _ h2) h3

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Images of tiles are subtrees. -/
theorem sub_tile {P : Shape V} (htr : P.Ed.card + 1 = Fintype.card V) {e : V → Fin (m+1)} (hi : Injective e)
    (ha : ∀ v v', G.Adj (e v) (e v') ↔ (v, v') ∈ P.Ed ∨ (v', v) ∈ P.Ed) {Q : Finset V}
    (hQ : Q = univ ∨ (∃ f ∈ P.Ed, Q = {f.1, f.2}) ∨ ∃ v, Q = {v}) : Struct.Sub G (Q.image e) := by
  unfold Struct.Sub
  rcases hQ with rfl | ⟨f, hf, rfl⟩ | ⟨v, rfl⟩
  · rw [card_image_of_injective _ hi, card_univ, ← htr]
    refine Nat.add_le_add_right ?_ 1
    refine card_le_card_of_injOn (fun f => s(e f.1, e f.2)) (fun f hf => mem_coe.2 (Fam.mem_internal.2 ⟨(ha _ _).2 (.inl hf), mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _)⟩)) fun f hf f' hf' h => ?_
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (hi h1) (hi h2)
    · have h3 := (P.bip f hf).1
      have h4 := (P.bip f' hf').2
      rw [hi h1, h4] at h3; exact absurd h3 (by simp)
  · rw [image_insert, image_singleton]
    have h1 : G.Adj (e f.1) (e f.2) := (ha _ _).2 (.inl hf)
    rw [card_pair h1.ne]
    have : 0 < (internal G {e f.1, e f.2}).card := card_pos.2 ⟨s(e f.1, e f.2), Fam.mem_internal.2 ⟨h1, by simp, by simp⟩⟩
    omega
  · rw [image_singleton, card_singleton]; exact Nat.le_add_left _ _

/-- A room with a path and rooms with copies of `P`. -/
structure TileRooms (G : SimpleGraph (Fin (m+1))) (X X₁ X₂ : Finset (Fin (m+1))) (rep₁ rep₂ : Fin (m+1) → Fin (m+1)) (L₁ L₂ : ℕ)
    (κ : Fin (m+1)) (K : Finset (Fin (m+1))) (P : Shape V) (e : Fin (m+1) → V → Fin (m+1)) (N : ℕ) (B : Finset ℕ) (y l : ℕ → Fin (m+1)) : Prop where
  x1 : Sealed G X₁
  cut1 : Cut G X₁ L₁ rep₁
  x2 : Sealed G X₂
  cut2 : Cut G X₂ L₂ rep₂
  inj : ∀ k ∈ K, Injective (e k)
  eF : ∀ k ∈ K, ∀ v, e k v ∈ Far G X₁ ∧ rep₁ (e k v) = k
  adj : ∀ k ∈ K, ∀ v v', G.Adj (e k v) (e k v') ↔ (v, v') ∈ P.Ed ∨ (v', v) ∈ P.Ed
  rail : Rail G ((Far G X₂).filter fun v => rep₂ v = κ) N B y l
  off : ∀ k ∈ K, ∀ x, x ∉ X₁ → rep₁ x = k → x ∉ X ∧ (x ∉ X₂ → rep₂ x ≠ κ) ∧ ∀ z, G.Adj x z → z ∉ X₂ → rep₂ z ≠ κ
  offP : ∀ x, x ∉ X₂ → rep₂ x = κ → x ∉ X

namespace TileRooms
variable {X X₁ X₂ K : Finset (Fin (m+1))} {rep₁ rep₂ : Fin (m+1) → Fin (m+1)} {L₁ L₂ N : ℕ} {κ : Fin (m+1)} {P : Shape V}
  {e : Fin (m+1) → V → Fin (m+1)} {B : Finset ℕ} {y l : ℕ → Fin (m+1)}
variable (h : TileRooms G X X₁ X₂ rep₁ rep₂ L₁ L₂ κ K P e N B y l)
include h

theorem nb {k : Fin (m+1)} (hk : k ∈ K) {v : V} {z : Fin (m+1)} (hz : G.Adj (e k v) z) : z ∉ X₁ ∧ rep₁ z = k := by
  obtain ⟨h1, h2⟩ := h.eF k hk v
  obtain ⟨_, h3, h4⟩ := mem_filter.1 h1
  have h5 : z ∉ X₁ := fun h5 => h4 z h5 hz
  exact ⟨h5, (h.cut1.same _ h3 _ h5 hz).symm.trans h2⟩

theorem e1 {k : Fin (m+1)} (hk : k ∈ K) (v : V) : e k v ∉ X₁ := (mem_filter.1 (h.eF k hk v).1).2.1

theorem fy {x z : Fin (m+1)} (hx : x ∈ (Far G X₂).filter fun v => rep₂ v = κ) (hz : G.Adj x z) : z ∉ X₂ ∧ rep₂ z = κ := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  obtain ⟨_, h3, h4⟩ := mem_filter.1 h1
  have h5 : z ∉ X₂ := fun h5 => h4 z h5 hz
  exact ⟨h5, (h.cut2.same _ h3 _ h5 hz).symm.trans h2⟩

theorem same {k k' : Fin (m+1)} (hk : k ∈ K) (hk' : k' ∈ K) {v v' : V} (h1 : e k v = e k' v' ∨ G.Adj (e k v) (e k' v')) : k = k' := by
  rcases h1 with h1 | h1
  · rw [← (h.eF k hk v).2, h1, (h.eF k' hk' v').2]
  · exact (h.nb hk h1).2.symm.trans (h.eF k' hk' v').2

/-- Cells and the path room do not touch. -/
theorem apart {k : Fin (m+1)} (hk : k ∈ K) {v : V} {x : Fin (m+1)} (hx : x ∈ (Far G X₂).filter fun v => rep₂ v = κ) :
    x ≠ e k v ∧ ¬ G.Adj x (e k v) := by
  have h1 := h.off k hk _ (h.e1 hk v) (h.eF k hk v).2
  obtain ⟨h2, h3⟩ := mem_filter.1 hx
  have h4 := (mem_filter.1 h2).2.1
  exact ⟨fun h5 => h1.2.1 (h5 ▸ h4) (h5 ▸ h3), fun h5 => h1.2.2 x h5.symm h4 h3⟩

theorem board {Kb : Finset (Fin (m+1))} (hb : Kb ⊆ K) : Board G X P N B y l fun (k : {k // k ∈ Kb}) v => e k.1 v := by
  have farX {x} (hx : x ∈ (Far G X₂).filter fun v => rep₂ v = κ) : x ∉ X ∧ ∀ z ∈ X, ¬ G.Adj x z := by
    obtain ⟨h2, h3⟩ := mem_filter.1 hx
    refine ⟨h.offP x (mem_filter.1 h2).2.1 h3, fun z hz h4 => ?_⟩
    obtain ⟨h5, h6⟩ := h.fy hx h4
    exact h.offP z h5 h6 hz
  exact
  { zS := fun i hi => farX (h.rail.zQ i hi)
    lS := fun x hx => farX (h.rail.lQ x hx)
    eS := fun k v => ⟨(h.off _ (hb k.2) _ (h.e1 (hb k.2) v) (h.eF _ (hb k.2) v).2).1, fun z hz h1 =>
      (h.off _ (hb k.2) z (h.nb (hb k.2) h1).1 (h.nb (hb k.2) h1).2).1 hz⟩
    zz := h.rail.zz
    ll := h.rail.ll
    zl := h.rail.zl
    zza := h.rail.zza
    zla := h.rail.zla
    lla := h.rail.lla
    ze := fun i hi k v => h.apart (hb k.2) (h.rail.zQ i hi)
    le := fun x hx k v => h.apart (hb k.2) (h.rail.lQ x hx)
    inj := fun k => h.inj _ (hb k.2)
    sep := fun k k' hne v v' => ⟨fun h1 => hne (Subtype.ext (h.same (hb k.2) (hb k'.2) (.inl h1))), fun h1 =>
      hne (Subtype.ext (h.same (hb k.2) (hb k'.2) (.inr h1)))⟩
    adj := fun k => h.adj _ (hb k.2) }
end TileRooms

end LargeTrees.Place
