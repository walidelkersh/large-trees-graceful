import LargeTrees.ManyLeaves.Orbits
import LargeTrees.ManyLeaves.Sections
import LargeTrees.ManyLeaves.TwoSites

/-!
# Preparing two anchors

`exists_core` keeps one leaf at every odd site and two at every even site outside a set `U`;
`exists_residues` chooses the residues of the indexed paths; `graceful_double_star` is the last case of
`ports.tex`.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

namespace LargeTrees.ManyLeaves

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem leaf_unique {y x x' : Fin n} (h : G.degree y = 1) (h1 : G.Adj y x) (h2 : G.Adj y x') :
    x = x' := by
  obtain ⟨z, hz⟩ := card_eq_one.1 ((G.card_neighborFinset_eq_degree y).trans h)
  have a1 := (G.mem_neighborFinset y x).2 h1
  have a2 := (G.mem_neighborFinset y x').2 h2
  rw [hz, mem_singleton] at a1 a2
  rw [a1, a2]

/-- The number of leaves at `x`. -/
noncomputable def pile (G : SimpleGraph (Fin n)) (x : Fin n) : ℕ :=
  (univ.filter fun y => G.Adj x y ∧ G.degree y = 1).card

theorem exists_core (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    ∃ C : Finset (Fin n), (∀ x, x ∉ C → G.degree x = 1) ∧
      (∀ x ∈ U, (univ.filter fun y => y ∉ C ∧ G.Adj x y).card = pile G x) ∧
      (∀ x, x ∉ U → Even (univ.filter fun y => y ∉ C ∧ G.Adj x y).card) ∧
      (∀ x, x ∉ U → x ∈ leafParents G → ∃ y ∈ C, G.Adj x y ∧ G.degree y = 1) ∧
      C.card + leafCount G ≤ n + 2 * (leafParents G).card := by
  let lv : Fin n → Finset (Fin n) := fun x => univ.filter fun y => G.Adj x y ∧ G.degree y = 1
  have mlv : ∀ x y, y ∈ lv x ↔ G.Adj x y ∧ G.degree y = 1 := fun x y => by simp [lv]
  have hK : ∀ x, ∃ K ⊆ lv x, K.card ≤ 2 ∧ (x ∈ U → K = ∅) ∧
      (x ∉ U → Even ((lv x).card - K.card)) ∧ (x ∉ U → (lv x).Nonempty → K.Nonempty) := fun x => by
    by_cases hx : x ∈ U
    · exact ⟨∅, empty_subset _, by simp, fun _ => rfl, fun h => absurd hx h, fun h => absurd hx h⟩
    rcases Nat.eq_zero_or_pos (lv x).card with h0 | h0
    · exact ⟨∅, empty_subset _, by simp, fun _ => rfl, fun _ => by rw [h0]; exact Even.zero,
        fun _ h => absurd h0 (card_pos.2 h).ne'⟩
    rcases Nat.even_or_odd (lv x).card with h1 | h1
    · obtain ⟨K, h2, h3⟩ := exists_subset_card_eq (show 2 ≤ (lv x).card by
        obtain ⟨m, hm⟩ := h1; omega)
      exact ⟨K, h2, h3.le, fun h => absurd h hx, fun _ => by
        rw [h3]; obtain ⟨m, hm⟩ := h1; exact ⟨m - 1, by omega⟩, fun _ _ => card_pos.1 (by omega)⟩
    · obtain ⟨K, h2, h3⟩ := exists_subset_card_eq (show 1 ≤ (lv x).card from h0)
      exact ⟨K, h2, by omega, fun h => absurd h hx, fun _ => by
        rw [h3]; obtain ⟨m, hm⟩ := h1; exact ⟨m, by omega⟩, fun _ _ => card_pos.1 (by omega)⟩
  choose K K1 K2 K3 K4 K5 using hK
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin n), ∀ y, y ∈ C ↔ G.degree y ≠ 1 ∨ ∃ x, y ∈ K x :=
    ⟨univ.filter fun y => G.degree y ≠ 1 ∨ ∃ x, y ∈ K x, fun y => by simp⟩
  have hD : ∀ x, (univ.filter fun y => y ∉ C ∧ G.Adj x y) = lv x \ K x := fun x => by
    ext y
    rw [mem_filter, mem_sdiff, mlv, hC, not_or, not_not, not_exists]
    constructor
    · rintro ⟨-, ⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h1⟩, h2 x⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨mem_univ _, ⟨h2, fun x' h4 => h3 ?_⟩, h1⟩
      rwa [leaf_unique h2 h1.symm ((mlv x' y).1 (K1 x' h4)).1.symm]
  have hDc : ∀ x, (univ.filter fun y => y ∉ C ∧ G.Adj x y).card = (lv x).card - (K x).card := fun x => by
    rw [hD, card_sdiff (K1 x)]
  refine ⟨C, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hl => ?_, ?_⟩
  · rw [hC, not_or, not_not] at hx; exact hx.1
  · rw [hDc, K3 x hx, card_empty, Nat.sub_zero]; rfl
  · rw [hDc]; exact K4 x hx
  · obtain ⟨z, h1, h2⟩ := (mem_filter.1 hl).2
    obtain ⟨y, hy⟩ := K5 x hx ⟨z, (mlv x z).2 ⟨h1, h2⟩⟩
    exact ⟨y, (hC y).2 (Or.inr ⟨x, hy⟩), (mlv x y).1 (K1 x hy)⟩
  · have h1 : C ⊆ (univ.filter fun y => G.degree y ≠ 1) ∪ (leafParents G).biUnion K := fun y hy => by
      rcases (hC y).1 hy with h | ⟨x, h⟩
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, y, (mlv x y).1 (K1 x h)⟩, h⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : ((leafParents G).biUnion K).card ≤ (leafParents G).card * 2 :=
      card_biUnion_le_card_mul _ _ _ fun x _ => K2 x
    have h4 := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n)))
      fun y => G.degree y = 1
    rw [card_univ, Fintype.card_fin] at h4
    have h5 : (univ.filter fun y => G.degree y ≠ 1).card =
        (univ.filter fun y => ¬ G.degree y = 1).card := by congr
    unfold leafCount
    omega

theorem exists_residues {m L : ℕ} (hL : 2 ^ m = L + 1) (hm : 1 ≤ m) (R : Finset (ZMod L)) (h0R : 0 ∉ R)
    (hR2 : ∀ x ∈ R, 2 * x ∈ R) (hRn : ∀ x ∈ R, -x ∈ R) (r₀ : ℕ) (hr₀ : 2 * r₀ + (R.card + 1) ≤ L) :
    ∃ Z : Finset (ZMod L), Disjoint R Z ∧ 0 ∉ Z ∧ (∀ x ∈ Z, 2 * x ∈ Z) ∧ (∀ x ∈ Z, -x ∈ Z) ∧
      Z.card ≤ 2 * r₀ ∧ 2 * r₀ ≤ Z.card + 2 * m := by
  have hL0 : 0 < L := by omega
  have : NeZero L := ⟨hL0.ne'⟩
  have hodd : Odd L := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ] at hL
    exact ⟨2 ^ j - 1, by have := Nat.one_le_two_pow (n := j); omega⟩
  have hpL : (2 : ZMod L) ^ m = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod L) hL
    simpa using this
  obtain ⟨A, A1, A2, A3, A4⟩ := exists_orbits hL0 dvd_rfl dvd_rfl hodd hL0 hm hpL (insert 0 R)
    (mem_insert_self _ _)
    (fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      · rw [mul_zero]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hR2 x hx))
    (fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      · rw [neg_zero]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hRn x hx)) r₀
    (by rw [Nat.div_self hL0, one_mul, card_insert_of_not_mem h0R]; omega)
  rw [Nat.div_self hL0, mul_one] at A4
  have hcast : ∀ a : ℕ, 2 * a < L → ((L - 2 * a : ℕ) : ZMod L) = -(2 * a) := fun a ha => by
    rw [Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]; push_cast; rfl
  have inj1 : Set.InjOn (fun a : ℕ => (a : ZMod L)) A := fun a ha b hb e => by
    have h1 := A1 a ha
    have h2 := A1 b hb
    have := congrArg ZMod.val e
    simp only [ZMod.val_natCast] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have ne : ∀ a ∈ A, ∀ b ∈ A, (a : ZMod L) ≠ -(b : ZMod L) := fun a ha b hb e => by
    have h1 := A1 a ha
    have h2 := A1 b hb
    have h3 : ((a + b : ℕ) : ZMod L) = 0 := by push_cast; rw [e, neg_add_cancel]
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).1 h3)
    omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = A.image (fun a : ℕ => (a : ZMod L)) ∪ A.image fun a : ℕ => -(a : ZMod L) :=
    ⟨_, rfl⟩
  have mZ : ∀ x, x ∈ Z ↔ ∃ a ∈ A, x = a ∨ x = -(a : ZMod L) := fun x => by
    rw [hZ, mem_union, mem_image, mem_image]
    constructor
    · rintro (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩); exacts [⟨a, h, Or.inl rfl⟩, ⟨a, h, Or.inr rfl⟩]
    · rintro ⟨a, h, rfl | rfl⟩; exacts [Or.inl ⟨a, h, rfl⟩, Or.inr ⟨a, h, rfl⟩]
  have hZn : ∀ x ∈ Z, -x ∈ Z := fun x hx => by
    obtain ⟨a, h, rfl | rfl⟩ := (mZ x).1 hx
    · exact (mZ _).2 ⟨a, h, Or.inr rfl⟩
    · exact (mZ _).2 ⟨a, h, Or.inl (neg_neg _)⟩
  have h2a : ∀ a ∈ A, (2 * a : ZMod L) ∈ Z := fun a ha => by
    have h1 := A2 a ha
    split_ifs at h1 with h
    · exact (mZ _).2 ⟨_, h1, Or.inl (by push_cast; rfl)⟩
    · exact (mZ _).2 ⟨_, h1, Or.inr (by rw [hcast a (A1 a ha).2.1, neg_neg])⟩
  have hX : ∀ x ∈ Z, x ∉ insert 0 R := fun x hx h => by
    obtain ⟨a, ha, rfl | rfl⟩ := (mZ x).1 hx
    · exact (A1 a ha).2.2 h
    · refine (A1 a ha).2.2 ?_
      rcases mem_insert.1 h with h | h
      · rw [neg_eq_zero.1 h]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (neg_neg (a : ZMod L) ▸ hRn _ h)
  have hc : Z.card = 2 * A.card := by
    rw [hZ, card_union_of_disjoint, card_image_of_injOn inj1,
      card_image_of_injOn fun a ha b hb e => inj1 ha hb (neg_injective e)]
    · ring
    · refine disjoint_left.2 fun x h1 h2 => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 h1
      obtain ⟨b, hb, e⟩ := mem_image.1 h2
      exact ne a ha b hb e.symm
  refine ⟨Z, disjoint_left.2 fun x h1 h2 => hX x h2 (mem_insert_of_mem h1),
    fun h => hX 0 h (mem_insert_self _ _), fun x hx => ?_, hZn, by omega, by omega⟩
  obtain ⟨a, h, rfl | rfl⟩ := (mZ x).1 hx
  · exact h2a a h
  · rw [mul_neg]; exact hZn _ (h2a a h)

/-- The tree `u, w, v` with leaves at `u` and `v` only. -/
theorem graceful_double_star {v : Fin n} (R : Prune.Rooted G v) (u : Fin n) (huv : u ≠ v)
    (hA : R.p u ≠ v) (hB : R.p (R.p u) = v) (hwu : R.p u ≠ u)
    (hall : ∀ x, x ≠ u → x ≠ v → x ≠ R.p u → R.p x = u ∨ R.p x = v) : Graceful G := by
  obtain ⟨w, hw⟩ : ∃ w, w = R.p u := ⟨_, rfl⟩
  rw [← hw] at hA hB hwu hall
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), S = univ.filter fun x => x ≠ v ∧ x ≠ w ∧ R.p x = v := ⟨_, rfl⟩
  have mS : ∀ x, x ∈ S ↔ x ≠ v ∧ x ≠ w ∧ R.p x = v := fun x => by rw [hS, mem_filter]; simp
  obtain ⟨a, idx, a1, a2, -⟩ := BoundedSkeleton.enum v S (fun x => x.val) Fin.val_injective.injOn
  have huS : u ∉ S := fun h => hA (hw.trans ((mS u).1 h).2.2)
  have hvS : v ∉ S := fun h => ((mS v).1 h).1 rfl
  have hwS : w ∉ S := fun h => ((mS w).1 h).2.1 rfl
  obtain ⟨f, fu, fv, fw, fS⟩ : ∃ f : Fin n → ℕ, f u = 0 ∧ f v = 1 ∧ f w = S.card + 2 ∧
      ∀ x ∈ S, f x = idx x + 2 := by
    refine ⟨fun x => if x = u then 0 else if x = v then 1 else if x = w then S.card + 2 else idx x + 2,
      if_pos rfl, ?_, ?_, fun x hx => ?_⟩
    · simp [huv.symm]
    · simp [hwu, hA]
    · simp only; rw [if_neg fun e : x = u => huS (e ▸ hx), if_neg fun e : x = v => hvS (e ▸ hx),
        if_neg fun e : x = w => hwS (e ▸ hx)]
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin n), D = insert u (insert v (insert w S)) := ⟨_, rfl⟩
  have mD : ∀ x, x ∈ D ↔ x = u ∨ x = v ∨ x = w ∨ x ∈ S := fun x => by
    rw [hD]; simp only [mem_insert]
  have hcD : D.card = S.card + 3 := by
    rw [hD, card_insert_of_not_mem, card_insert_of_not_mem, card_insert_of_not_mem hwS]
    · rw [mem_insert, not_or]; exact ⟨hA.symm, hvS⟩
    · rw [mem_insert, mem_insert, not_or, not_or]; exact ⟨huv, hwu.symm, huS⟩
  have hDn : D.card ≤ n := (card_le_univ D).trans (Fintype.card_fin n).le
  have idx' : ∀ x ∈ S, idx x < S.card := fun x hx => (a2 x hx).1
  refine fill_at R u D ((mD u).2 (Or.inl rfl)) ((mD v).2 (Or.inr (Or.inl rfl))) (fun x hx => ?_)
    (fun x hx => ?_) f fu (fun x hx z hz e => ?_) (fun x hx => ?_) ?_
  · rw [mD, not_or, not_or, not_or] at hx
    exact (hall x hx.1 hx.2.1 hx.2.2.1).resolve_right fun h => hx.2.2.2 ((mS x).2 ⟨hx.2.1, hx.2.2.1, h⟩)
  · rw [mD] at hx ⊢
    rcases hx with rfl | rfl | rfl | hx
    · exact Or.inr (Or.inr (Or.inl hw.symm))
    · exact Or.inr (Or.inl R.top)
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inl ((mS x).1 hx).2.2)
  · have key : ∀ x ∈ D, (x = u ∧ f x = 0) ∨ (x = v ∧ f x = 1) ∨ (x = w ∧ f x = S.card + 2) ∨
        (x = a (idx x) ∧ f x = idx x + 2 ∧ idx x < S.card) := fun x hx => by
      rcases (mD x).1 hx with rfl | rfl | rfl | h
      · exact Or.inl ⟨rfl, fu⟩
      · exact Or.inr (Or.inl ⟨rfl, fv⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨(a2 x h).2.symm, fS x h, idx' x h⟩))
    rcases key x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      rcases key z hz with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5, h6⟩ <;>
      first
        | (exfalso; omega)
        | (rw [h1, h4]; done)
        | (rw [h1, h4, show idx x = idx z by omega])
  · rw [mD] at hx
    rcases hx with hx | hx | hx | hx
    · rw [hx, fu]; omega
    · rw [hx, fv]; omega
    · rw [hx, fw]; omega
    · rw [fS x hx]; have := idx' x hx; omega
  · have e1 : D.erase u = insert v (insert w S) := by
      rw [hD, erase_insert]; rw [mem_insert, mem_insert, not_or, not_or]; exact ⟨huv, hwu.symm, huS⟩
    have e2 : D.erase v = insert u (insert w S) := by
      rw [hD, insert_comm, erase_insert]
      rw [mem_insert, mem_insert, not_or, not_or]; exact ⟨huv.symm, hA.symm, hvS⟩
    have s0 : ∀ ψ : Fin n → ℕ, ∑ x ∈ S, ({ψ x} : Multiset ℕ) = ∑ i ∈ range S.card, {ψ (a i)} := fun ψ =>
      sum_bij' (fun x _ => idx x) (fun i _ => a i) (fun x hx => mem_range.2 (a2 x hx).1)
        (fun i hi => (a1 i (mem_range.1 hi)).1) (fun x hx => (a2 x hx).2)
        (fun i hi => (a1 i (mem_range.1 hi)).2) fun x hx => by rw [(a2 x hx).2]
    have vs : ∀ (A : Finset (Fin n)) (ψ : Fin n → ℕ), A.val.map ψ = ∑ x ∈ A, ({ψ x} : Multiset ℕ) :=
      fun A ψ => by
        induction A using Finset.induction_on with
        | empty => rfl
        | insert x A hx ih => rw [insert_val_of_not_mem hx, Multiset.map_cons, sum_insert hx, ih,
            Multiset.singleton_add]
    have t1 : ∑ x ∈ S, ({f x} : Multiset ℕ) = ∑ i ∈ range S.card, {i + 1 + 1} := by
      rw [s0]
      exact sum_congr rfl fun i hi => by
        rw [fS _ (a1 i (mem_range.1 hi)).1, (a1 i (mem_range.1 hi)).2]
    have t2 : ∑ x ∈ S, ({len s(f x, f (R.p x))} : Multiset ℕ) = ∑ i ∈ range S.card, {i + 1} := by
      rw [s0]
      exact sum_congr rfl fun i hi => by
        have h1 := (a1 i (mem_range.1 hi)).1
        rw [((mS _).1 h1).2.2, fS _ h1, fv, (a1 i (mem_range.1 hi)).2, len_mk]; congr 1; omega
    have h1 := (sum_range_succ (fun i => ({i + 1} : Multiset ℕ)) S.card).symm.trans
      (sum_range_succ' (fun i => ({i + 1} : Multiset ℕ)) S.card)
    rw [vs, vs, e1, e2, sum_insert (by rw [mem_insert, not_or]; exact ⟨hA.symm, hvS⟩), sum_insert hwS,
      sum_insert (by rw [mem_insert, not_or]; exact ⟨hwu.symm, huS⟩), sum_insert hwS, t1, t2, ← hw, hB,
      fu, fv, fw, len_mk, len_mk,
      show 0 - (S.card + 2) + (S.card + 2 - 0) = S.card + 2 by omega,
      show S.card + 2 - 1 + (1 - (S.card + 2)) = S.card + 1 by omega,
      add_comm ({S.card + 1} : Multiset ℕ), h1, zero_add, add_left_comm, add_comm ({1} : Multiset ℕ)]

end LargeTrees.ManyLeaves
