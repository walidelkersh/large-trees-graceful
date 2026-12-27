import LargeTrees.Rows.Reserve
import LargeTrees.Rows.Template

/-!
# A reserve with bounded use of every object

`keep`: companions for the slots of the template graph and one absorber per edge give a reserve from which every set of
flexible objects with the right class counts can be left out. `finish_pairs`: absorption when the completing pairs of the
leftover objects are given.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Function Template
open scoped Classical

variable {S : Type} [DecidableEq S] {O : Obj S} {n r q h : ℕ} {Sl : Finset (Slot n (r+q))} {Ω : Finset (Ob n (r+q))}
  {t : Slot n (r+q) → Finset (Ob n (r+q))}

theorem image_val_sum {A : Type} [DecidableEq A] {X : Finset A} {e : A → S} (he : Set.InjOn e X) :
    (X.image e).val = ∑ v ∈ X, ({e v} : Multiset S) := by
  rw [val_eq_sum, sum_image he]

/-- One class. -/
theorem keep_class (ht : ∀ B : Finset (Fin (r+q)), (∀ b ∈ B, r ≤ b.val) → B.card = h → ∃ f : Slot n (r+q) → Ob n (r+q), Set.InjOn f Sl ∧
      (∀ s ∈ Sl, f s ∈ t s) ∧ Sl.image f = Ω \ B.image .inl)
    {e : Ob n (r+q) → S} (he : Set.InjOn e Ω) {K : Slot n (r+q) → Multiset S} {g : Slot n (r+q) → Ob n (r+q) → Multiset S}
    (hg : ∀ s ∈ Sl, ∀ v ∈ t s, g s v ∈ O.T ∧ g s v + (K s + {e v}) ∈ O.T) {B : Finset (Fin (r+q))} (hB : ∀ b ∈ B, r ≤ b.val)
    (hBc : B.card = h) : ∑ s ∈ Sl, K s + ∑ s ∈ Sl, ∑ v ∈ t s, g s v + ((Ω \ B.image .inl).image e).val ∈ O.T := by
  obtain ⟨f, hf, hft, hfi⟩ := ht B hB hBc
  rw [image_val_sum (he.mono (coe_subset.2 sdiff_subset)), ← hfi, sum_image hf, ← sum_add_distrib, ← sum_add_distrib]
  refine O.T.sum_mem fun s hs => ?_
  rw [← add_sum_erase _ _ (hft s hs)]
  have h1 := O.T.add_mem (hg s hs _ (hft s hs)).2 (O.T.sum_mem (t:=(t s).erase (f s)) (f:=g s) fun v hv => (hg s hs v (mem_of_mem_erase hv)).1)
  convert h1 using 1
  abel

/-- Flexible places. -/
def flex (r q : ℕ) : Finset (Fin (r+q)) := univ.filter fun b => r ≤ b.val

/-- Flexible objects of all classes. -/
def keepQ (r q : ℕ) (e : Cls → Ob n (r+q) → S) : Finset S := univ.biUnion fun j => (flex r q).image fun b => e j (.inl b)

/-- The other objects of the template. -/
def keepR (r q : ℕ) (Ω : Finset (Ob n (r+q))) (e : Cls → Ob n (r+q) → S) : Finset S :=
  univ.biUnion fun j => (Ω \ (flex r q).image .inl).image (e j)

variable {e : Cls → Ob n (r+q) → S}

theorem inl_inj : Injective (Sum.inl : Fin (r+q) → Ob n (r+q)) := Sum.inl_injective

/-- **The reserve.** -/
theorem keep (hΩ : ∀ w, .inl w ∈ Ω)
    (ht : ∀ B : Finset (Fin (r+q)), (∀ b ∈ B, r ≤ b.val) → B.card = h → ∃ f : Slot n (r+q) → Ob n (r+q), Set.InjOn f Sl ∧
      (∀ s ∈ Sl, f s ∈ t s) ∧ Sl.image f = Ω \ B.image .inl)
    (he : ∀ j, Set.InjOn (e j) Ω) (hcls : ∀ j, ∀ v ∈ Ω, O.cls (e j v) = j) {K : Cls → Slot n (r+q) → Multiset S}
    {g : Cls → Slot n (r+q) → Ob n (r+q) → Multiset S}
    (hg : ∀ j, ∀ s ∈ Sl, ∀ v ∈ t s, g j s v ∈ O.T ∧ g j s v + (K j s + {e j v}) ∈ O.T) {H : Finset S}
    (hH : H.val = ∑ j, (∑ s ∈ Sl, K j s + ∑ s ∈ Sl, ∑ v ∈ t s, g j s v)) :
    Disjoint (keepR r q Ω e) (keepQ r q e) ∧ ∀ B ⊆ keepQ r q e, (∀ j, O.cnt B.val j = h) →
      H.val + ((keepR r q Ω e).val + (keepQ r q e \ B).val) ∈ O.T := by
  have hd : Disjoint (keepR r q Ω e) (keepQ r q e) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨j, _, hx⟩ := mem_biUnion.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    obtain ⟨j', _, hx'⟩ := mem_biUnion.1 hx'
    obtain ⟨b, hb, hbv⟩ := mem_image.1 hx'
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    have h1 : j' = j := by rw [← hcls j' _ (hΩ b), ← hcls j v hv1, hbv]
    subst h1
    have h2 := he j' (hΩ b) hv1 hbv
    exact hv2 (mem_image.2 ⟨b, hb, h2⟩)
  refine ⟨hd, fun B hB hc => ?_⟩
  let Bj (j : Cls) : Finset (Fin (r+q)) := (flex r q).filter fun b => e j (.inl b) ∈ B
  have hBj (j) : ∀ b ∈ Bj j, r ≤ b.val := fun b hb => (mem_filter.1 (mem_filter.1 hb).1).2
  have hBf (j) : B.filter (fun x => O.cls x = j) = (Bj j).image fun b => e j (.inl b) := by
    ext x
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j', _, h3⟩ := mem_biUnion.1 (hB h1)
      obtain ⟨b, hb, rfl⟩ := mem_image.1 h3
      have h4 : j' = j := by rw [← hcls j' _ (hΩ b), h2]
      subst h4
      exact ⟨b, mem_filter.2 ⟨hb, h1⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(mem_filter.1 hb).2, hcls j _ (hΩ b)⟩
  have hei (j) : Injective fun b : Fin (r+q) => e j (.inl b) := fun b b' hb => inl_inj (he j (hΩ b) (hΩ b') hb)
  have hBc (j) : (Bj j).card = h := by
    rw [← hc j, cnt_finset, hBf j, card_image_of_injective _ (hei j)]
  have hdj : (keepR r q Ω e).val + (keepQ r q e \ B).val = ∑ j, ((Ω \ (Bj j).image .inl).image (e j)).val := by
    rw [← val_union (hd.mono_right sdiff_subset)]
    have h1 : keepR r q Ω e ∪ (keepQ r q e \ B) = univ.biUnion fun j => (Ω \ (Bj j).image .inl).image (e j) := by
      ext x
      simp only [mem_union, mem_sdiff, mem_biUnion, mem_univ, true_and, keepR, keepQ, mem_image]
      constructor
      · rintro (⟨j, v, ⟨hv, hv'⟩, rfl⟩ | ⟨⟨j, b, hb, rfl⟩, hx⟩)
        · refine ⟨j, v, ⟨hv, ?_⟩, rfl⟩
          rintro ⟨b, hb, rfl⟩
          exact hv' ⟨b, (mem_filter.1 hb).1, rfl⟩
        · refine ⟨j, .inl b, ⟨hΩ b, ?_⟩, rfl⟩
          rintro ⟨b', hb', h2⟩
          rw [← h2] at hx
          exact hx (mem_filter.1 hb').2
      · rintro ⟨j, v, ⟨hv, hv'⟩, rfl⟩
        by_cases h2 : ∃ b ∈ flex r q, Sum.inl b = v
        · obtain ⟨b, hb, rfl⟩ := h2
          exact .inr ⟨⟨j, b, hb, rfl⟩, fun h3 => hv' ⟨b, mem_filter.2 ⟨hb, h3⟩, rfl⟩⟩
        · exact .inl ⟨j, v, ⟨hv, h2⟩, rfl⟩
    rw [h1, val_eq_sum, sum_biUnion]
    · exact sum_congr rfl fun j _ => (val_eq_sum _).symm
    · intro j _ j' _ hjj
      refine disjoint_left.2 fun x hx hx' => hjj ?_
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨v', hv', h2⟩ := mem_image.1 hx'
      rw [← hcls j v (mem_sdiff.1 hv).1, ← hcls j' v' (mem_sdiff.1 hv').1, h2]
  rw [hdj, hH, ← sum_add_distrib]
  exact O.T.sum_mem fun j _ => keep_class ht (he j) (hg j) (hBj j) (hBc j)

/-- **Absorption with given pairs.** -/
theorem finish_pairs {E H F R Q : Finset S} {κ l : ℕ} (hRQ : Disjoint R Q) (hH : Disjoint H (R ∪ Q)) (hE : H ∪ (R ∪ Q) ⊆ E)
    (ready : ∀ B ⊆ Q, (∀ j, O.cnt B.val j = 2*l) → H.val + (R.val + (Q \ B).val) ∈ O.T)
    (rows : ∀ θ, Supply Q κ (O.Typed θ)) (hκ : 30*l ≤ κ) (hbal : Balanced (O.cnt E.val))
    (hF : F ⊆ E \ (H ∪ (R ∪ Q))) (hFT : F.val ∈ O.T) (hW : 2*((E \ (H ∪ (R ∪ Q))) \ F).card ≤ l) {x : S → Finset S}
    (hx : ∀ s ∈ (E \ (H ∪ (R ∪ Q))) \ F, x s ⊆ Q ∧ (x s).card ≤ 2 ∧ {s} + (x s).val ∈ O.T)
    (hd : ∀ s ∈ (E \ (H ∪ (R ∪ Q))) \ F, ∀ s' ∈ (E \ (H ∪ (R ∪ Q))) \ F, s ≠ s' → Disjoint (x s) (x s')) : E.val ∈ O.T := by
  generalize hWd : (E \ (H ∪ (R ∪ Q))) \ F = W at hW hx hd
  have hEv : E.val = W.val + F.val + (H.val + (R.val + Q.val)) := by
    rw [← val_union hRQ, ← val_union hH, ← hWd, val_sdiff hF, val_sdiff hE]
  have hres := whole ready rows hκ
  have hWb : Balanced (O.cnt W.val) := by
    have h1 : Balanced (fun j => O.cnt (F.val + (H.val + (R.val + Q.val))) j + O.cnt W.val j) := by
      have h2 : E.val = F.val + (H.val + (R.val + Q.val)) + W.val := by rw [hEv]; abel
      rw [h2] at hbal
      exact (funext fun j => cnt_add _ _ j : O.cnt _ = _) ▸ hbal
    exact h1.cancel (T_balanced (O.T.add_mem hFT hres))
  let X := W.biUnion x
  have hX : X ⊆ Q := biUnion_subset.2 fun s hs => (hx s hs).1
  have hXc : X.card ≤ 2 * W.card := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun s hs => (hx s hs).2.1).trans_eq ?_)
    rw [smul_eq_mul, mul_comm]
  have hWX : W.val + X.val ∈ O.T := by
    have h1 : X.val = ∑ s ∈ W, (x s).val := by
      rw [val_eq_sum, sum_biUnion hd]
      exact sum_congr rfl fun s _ => (val_eq_sum _).symm
    rw [h1, val_eq_sum W, ← sum_add_distrib]
    exact O.T.sum_mem fun s hs => (hx s hs).2.2
  have hXb : Balanced (O.cnt X.val) := by
    refine Balanced.cancel (v:=O.cnt W.val) ?_ hWb
    exact (funext fun j => cnt_add _ _ j : O.cnt _ = _) ▸ T_balanced hWX
  obtain ⟨Y, hY, hdY, hYT, hc⟩ := pad rows hκ hXb (by omega)
  have hXY := union_subset hX hY
  have h3 := O.T.add_mem (O.T.add_mem hFT (O.T.add_mem hWX hYT)) (ready _ hXY hc)
  have h4 : F.val + (W.val + X.val + Y.val) + (H.val + (R.val + (Q \ (X ∪ Y)).val)) = E.val := by
    rw [hEv, ← val_sdiff hXY, val_union hdY]
    abel
  rwa [h4] at h3

end LargeTrees.Rows
