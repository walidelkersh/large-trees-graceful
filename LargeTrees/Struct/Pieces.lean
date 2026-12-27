import LargeTrees.Struct.Cut
import LargeTrees.Struct.Forest
import LargeTrees.Struct.UnbalancedSubtrees

/-!
# Many copies of one unbalanced tree

`exists_pieces`: the components of `Far G X` with many leaf parents contain unbalanced subtrees, at most one is kept in every
class of the cut. `exists_copies`: many of them have the same code.
-/

noncomputable section

namespace LargeTrees.Struct
open Finset SimpleGraph RandomTree RandomTree.Prune Function LargeTrees.Place LargeTrees.Start
open scoped Classical

variable {m L : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)} {X : Finset (Fin (m+1))} {rep : Fin (m+1) → Fin (m+1)}

/-- Leaf parents. -/
def LP (G : SimpleGraph (Fin (m+1))) : Finset (Fin (m+1)) := univ.filter fun v => ∃ l, G.Adj v l ∧ G.degree l = 1

theorem leaf_only {v l : Fin (m+1)} (h : G.Adj v l) (hl : G.degree l = 1) {w : Fin (m+1)} (hw : G.Adj l w) : w = v :=
  Classical.byContradiction fun hne => by have := two_le_degree hw h.symm hne; omega

theorem exists_pieces (R : Rooted G z) (hz : z ∈ X) (hc : Cut G X L rep) {col : Fin (m+1) → Bool}
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) {κ : ℕ} (hκ : 1 ≤ κ) : ∃ Ks : Finset (Fin (m+1)),
    κ*(LP G ∩ Far G X).card ≤ κ*L*(L*Ks.card) + 64*κ*κ*((Far G X).filter fun v => R.p v ∉ Far G X).card + (m+1) ∧
    ∀ k ∈ Ks, ∃ P, P ⊆ Far G X ∧ (∀ v ∈ P, rep v = k) ∧ Sub G P ∧ P.Nonempty ∧ P.card ≤ L ∧
      (4*P.card : ℤ) ≤ ((P.filter fun v => col v = true).card - (P.filter fun v => col v = false).card : ℤ)^2 := by
  obtain ⟨F, hF⟩ : ∃ F, F = Far G X := ⟨_, rfl⟩
  rw [← hF]
  have FX {v} (hv : v ∈ F) : v ∉ X ∧ ∀ s ∈ X, ¬ G.Adj v s := by rw [hF] at hv; exact (mem_filter.1 hv).2
  have hzF : z ∉ F := fun h => (FX h).1 hz
  have hzv {v} (hv : v ∈ F) : v ≠ z := fun h => hzF (h ▸ hv)
  obtain ⟨top, htop⟩ := exists_rec R (fun v => v) (fun v => R.p v ∈ F) fun _ b => b
  have t1 {v} (hv : v ∈ F) (h : R.p v ∈ F) : top v = top (R.p v) := by rw [htop v, if_pos ⟨hzv hv, h⟩]
  have t2 {v} (h : R.p v ∉ F) : top v = v := by rw [htop v, if_neg fun h1 => h h1.2]
  have t3 : ∀ k v, rank G z v = k → v ∈ F → top v ∈ F ∧ R.p (top v) ∉ F ∧ rep (top v) = rep v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hk hv
      by_cases h : R.p v ∈ F
      · obtain ⟨h1, h2, h3⟩ := ih _ (hk ▸ R.decrease v (hzv hv)) (R.p v) rfl h
        rw [t1 hv h]
        exact ⟨h1, h2, h3.trans (hc.same _ (FX h).1 _ (FX hv).1 (R.step v (hzv hv)).symm)⟩
      · rw [t2 h]; exact ⟨hv, h, rfl⟩
  have t3 {v} (hv : v ∈ F) := t3 _ v rfl hv
  let T := F.filter fun v => R.p v ∉ F
  let Q (t : Fin (m+1)) := F.filter fun v => top v = t
  let W (t : Fin (m+1)) := (LP G ∩ F).filter fun v => top v = t
  have hT {v} (hv : v ∈ F) : top v ∈ T := mem_filter.2 ⟨(t3 hv).1, (t3 hv).2.1⟩
  have hQL {t} (ht' : t ∈ T) : (Q t).card ≤ L := by
    refine (card_le_card fun v hv => ?_).trans (hc.size (rep t))
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨mem_univ _, (FX h1).1, h2 ▸ (t3 h1).2.2.symm⟩
  have hWQ (t) : W t ⊆ Q t := fun v hv => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨(mem_inter.1 h1).2, h2⟩
  have hsub {t} (ht' : t ∈ T) : Sub G (Q t) := by
    have h1 : ((Q t).erase t).card ≤ (internal G (Q t)).card := by
      refine card_le_card_of_injOn (fun v => s(v, R.p v)) (fun v hv => ?_) fun v hv v' hv' he => ?_
      · obtain ⟨h1, h2⟩ := mem_erase.1 (mem_coe.1 hv)
        obtain ⟨h3, h4⟩ := mem_filter.1 h2
        have h5 : R.p v ∈ F := Classical.byContradiction fun h5 => h1 ((t2 h5).symm.trans h4)
        exact mem_coe.2 (Fam.mem_internal.2 ⟨R.step v (hzv h3), h2, mem_filter.2 ⟨h5, (t1 h3 h5).symm.trans h4⟩⟩)
      · rcases Sym2.eq_iff.1 he with ⟨h, _⟩ | ⟨h, h'⟩
        · exact h
        · have h1 := R.decrease v (hzv (mem_filter.1 (mem_erase.1 (mem_coe.1 hv)).2).1)
          have h2 := R.decrease v' (hzv (mem_filter.1 (mem_erase.1 (mem_coe.1 hv')).2).1)
          rw [h'] at h1; rw [← h] at h2; omega
    have h2 : t ∈ Q t := mem_filter.2 ⟨(mem_filter.1 ht').1, t2 (mem_filter.1 ht').2⟩
    rw [card_erase_of_mem h2] at h1
    unfold Sub; omega
  let Gd := T.filter fun t => 64*κ ≤ (W t).card ∧ (Q t).card ≤ κ*(W t).card
  refine ⟨Gd.image rep, ?_, fun k hk => ?_⟩
  · have h1 : (LP G ∩ F).card = ∑ t ∈ T, (W t).card := card_eq_sum_card_fiberwise fun v hv => hT (mem_inter.1 hv).2
    have h2 : F.card = ∑ t ∈ T, (Q t).card := card_eq_sum_card_fiberwise fun v hv => hT hv
    have h3 : F.card ≤ m+1 := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have h4 : ∀ t ∈ T, κ*(W t).card ≤ (if 64*κ ≤ (W t).card ∧ (Q t).card ≤ κ*(W t).card then κ*L else 0) + 64*κ*κ + (Q t).card := by
      intro t ht'
      split
      next h =>
        have := Nat.mul_le_mul_left κ ((card_le_card (hWQ t)).trans (hQL ht'))
        omega
      next h =>
        by_cases h5 : 64*κ ≤ (W t).card
        · have h6 : ¬ (Q t).card ≤ κ*(W t).card := fun h6 => h ⟨h5, h6⟩
          omega
        · have h6 : κ*(W t).card ≤ κ*(64*κ) := Nat.mul_le_mul_left _ (by omega)
          have h7 : κ*(64*κ) = 64*κ*κ := by ring
          omega
    have h5 := sum_le_sum h4
    rw [← mul_sum, ← h1, sum_add_distrib, sum_add_distrib, ← h2, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h5
    have h6 : Gd.card ≤ L*(Gd.image rep).card := by
      refine card_le_mul_card_image _ _ fun k _ => (card_le_card fun t ht' => ?_).trans (hc.size k)
      obtain ⟨h7, h8⟩ := mem_filter.1 ht'
      exact mem_filter.2 ⟨mem_univ _, (FX (mem_filter.1 (mem_filter.1 h7).1).1).1, h8⟩
    have h7 := Nat.mul_le_mul_right (κ*L) h6
    have h8 : L*(Gd.image rep).card*(κ*L) = κ*L*(L*(Gd.image rep).card) := by ring
    have h9 : T.card*(64*κ*κ) = 64*κ*κ*T.card := Nat.mul_comm _ _
    have h10 : (T.filter fun t => 64*κ ≤ (W t).card ∧ (Q t).card ≤ κ*(W t).card).card*(κ*L) = Gd.card*(κ*L) := rfl
    show κ*(LP G ∩ F).card ≤ κ*L*(L*(Gd.image rep).card) + 64*κ*κ*T.card + (m+1)
    omega
  · obtain ⟨t, hg, rfl⟩ := mem_image.1 hk
    obtain ⟨ht', h1, h2⟩ := mem_filter.1 hg
    have h3 (v) : ∃ l, v ∈ LP G → G.Adj v l ∧ G.degree l = 1 := by
      by_cases hv : v ∈ LP G
      · obtain ⟨_, l, h⟩ := mem_filter.1 hv; exact ⟨l, fun _ => h⟩
      · exact ⟨v, fun h => (hv h).elim⟩
    choose lf hlf using h3
    obtain ⟨P, h4, h5, h6, h7⟩ := unbal (W:=W t) (lf:=lf) (hsub ht') hcol (fun v hv => by
      obtain ⟨h4, h5⟩ := mem_filter.1 hv
      obtain ⟨h6, h7⟩ := mem_inter.1 h4
      obtain ⟨h8, h9⟩ := hlf v h6
      have h10 {w} (hw : G.Adj (lf v) w) : w = v := leaf_only h8 h9 hw
      have h11 : lf v ∈ F := by
        rw [hF]
        refine mem_filter.2 ⟨mem_univ _, fun h => (FX h7).2 _ h h8, fun s hs hw => (FX h7).1 (h10 hw ▸ hs)⟩
      have h12 : R.p (lf v) = v := h10 (R.step _ (hzv h11))
      exact ⟨mem_filter.2 ⟨h11, by rw [t1 h11 (h12.symm ▸ h7), h12]; exact h5⟩, h8, fun w hw => h10 hw⟩) h1 h2 (by omega)
    refine ⟨P, h4.trans (filter_subset _ _), fun v hv => ?_, h5, h6, (card_le_card h4).trans (hQL ht'), h7⟩
    obtain ⟨h8, h9⟩ := mem_filter.1 (h4 hv)
    rw [← h9, (t3 h8).2.2]

theorem exists_copies (ht : G.IsTree) {col : Fin (m+1) → Bool} (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    {Ks : Finset (Fin (m+1))} (hK : Ks.Nonempty) {F : Finset (Fin (m+1))} (h : ∀ k ∈ Ks, ∃ P, P ⊆ F ∧ (∀ v ∈ P, rep v = k) ∧ Sub G P ∧ P.Nonempty ∧ P.card ≤ L ∧
      (4*P.card : ℤ) ≤ ((P.filter fun v => col v = true).card - (P.filter fun v => col v = false).card : ℤ)^2) :
    ∃ c : Code L, c.Ok ∧ ∃ Ks' ⊆ Ks, Ks.card ≤ Fintype.card (Code L)*Ks'.card ∧ ∃ e : Fin (m+1) → Fin c.1 → Fin (m+1), ∀ k ∈ Ks',
      Injective (e k) ∧ (∀ v, e k v ∈ F ∧ rep (e k v) = k) ∧
      ∀ v v', G.Adj (e k v) (e k v') ↔ (v, v') ∈ c.2.2 ∨ (v', v) ∈ c.2.2 := by
  have h1 (k) : ∃ c : Code L, k ∈ Ks → c.Ok ∧ ∃ e : Fin c.1 → Fin (m+1), Injective e ∧ (∀ v, e v ∈ F ∧ rep (e v) = k) ∧
      ∀ v v', G.Adj (e v) (e v') ↔ (v, v') ∈ c.2.2 ∨ (v', v) ∈ c.2.2 := by
    by_cases hk : k ∈ Ks
    · obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := h k hk
      obtain ⟨c, h7, e, h8, h9, h10⟩ := exists_code ht h3 h4 hcol h5 h6
      exact ⟨c, fun _ => ⟨h7, e, h8, fun v => ⟨h1 (h9.le (mem_image_of_mem _ (mem_univ _))), h2 _ (h9.le (mem_image_of_mem _ (mem_univ _)))⟩, h10⟩⟩
    · exact ⟨⟨0, fun _ => true, ∅⟩, fun h => (hk h).elim⟩
  choose g hg using h1
  obtain ⟨k₀, hk₀⟩ := hK
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le (s:=(univ : Finset (Code L))) ⟨g k₀, mem_univ _⟩
    (f:=fun _ => Ks.card) (g:=fun c => Fintype.card (Code L)*(Ks.filter fun k => g k = c).card) (by
      rw [sum_const, smul_eq_mul, ← mul_sum, card_univ, ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _])
  have h2 : (Ks.filter fun k => g k = c).Nonempty := by
    rw [← card_pos]
    refine Nat.pos_of_ne_zero fun h => ?_
    simp only [h, mul_zero] at hc
    exact absurd (card_pos.2 ⟨k₀, hk₀⟩) (not_lt.2 hc)
  have h3 {k} (hk : k ∈ Ks.filter fun k => g k = c) : c.Ok ∧ ∃ e : Fin c.1 → Fin (m+1), Injective e ∧ (∀ v, e v ∈ F ∧ rep (e v) = k) ∧
      ∀ v v', G.Adj (e v) (e v') ↔ (v, v') ∈ c.2.2 ∨ (v', v) ∈ c.2.2 := by
    obtain ⟨h4, h5⟩ := mem_filter.1 hk
    have h6 := hg k h4
    rw [h5] at h6; exact h6
  have h4 (k) : ∃ e : Fin c.1 → Fin (m+1), k ∈ Ks.filter (fun k => g k = c) → Injective e ∧ (∀ v, e v ∈ F ∧ rep (e v) = k) ∧
      ∀ v v', G.Adj (e v) (e v') ↔ (v, v') ∈ c.2.2 ∨ (v', v) ∈ c.2.2 := by
    by_cases hk : k ∈ Ks.filter fun k => g k = c
    · obtain ⟨_, e, he⟩ := h3 hk; exact ⟨e, fun _ => he⟩
    · exact ⟨fun _ => 0, fun h => (hk h).elim⟩
  choose e he using h4
  obtain ⟨k₁, hk₁⟩ := h2
  exact ⟨c, (h3 hk₁).1, _, filter_subset _ _, hc, e, he⟩

end LargeTrees.Struct
