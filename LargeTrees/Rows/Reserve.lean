import Graceful.Robust
import LargeTrees.Rows.Tiling

/-!
# Rows: the switch reserve and absorption

`Integral reserve` in `completion.tex`. Dumas's `reserve_graph` gives an incidence graph; each left
vertex gets two companions and each incidence a private row with three switches (`Stock.ready`). A
reserve that can drop any subset of `Q` with class counts `2l` absorbs every small balanced
remainder (`finish`). The lifting of the graph and the activation adapt `Completion/Graph.lean`.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Function
open scoped Classical

variable {S : Type} [DecidableEq S] {O : Obj S} {U₀ V R Q : Finset S} {k b l κ : ℕ}

omit [DecidableEq S] in
theorem val_eq_sum (X : Finset S) : X.val = ∑ s ∈ X, ({s} : Multiset S) :=
  (sum_multiset_singleton X).symm

theorem reserve_design (hd : Disjoint R Q) (hr : 2*Q.card ≤ R.card) (hq : 1 ≤ Q.card)
    (hb : 2*b ≤ Q.card) :
    ∃ (n : ℕ) (t : Fin n → Finset S), n ≤ R.card + Q.card ∧ (∑ i, (t i).card) ≤ 96*n ∧
      (∀ i, t i ⊆ R ∪ Q) ∧ ∀ B ⊆ Q, B.card = b →
        ∃ f : Fin n → S, Injective f ∧ (∀ i, f i ∈ t i) ∧ univ.image f = R ∪ (Q \ B) := by
  let W := R ∪ Q
  let within : Finset S → Finset ↥W := fun A => univ.filter fun i => i.val ∈ A
  have hmem (A : Finset S) (i : ↥W) : i ∈ within A ↔ i.val ∈ A := by simp [within]
  have himg {A : Finset S} (hA : A ⊆ W) : (within A).image Subtype.val = A := by
    ext i
    constructor
    · intro hi
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hi
      exact (hmem A u).1 hu
    · exact fun hi => mem_image.2 ⟨⟨i, hA hi⟩, (hmem A _).2 hi, rfl⟩
  have hcard {A : Finset S} (hA : A ⊆ W) : (within A).card = A.card := by
    rw [← card_image_of_injective _ Subtype.val_injective, himg hA]
  have hR : R ⊆ W := subset_union_left
  have hQ : Q ⊆ W := subset_union_right
  have h₁ : within R ∪ within Q = univ := by
    ext i
    simpa [hmem] using mem_union.1 i.property
  have h₂ : Disjoint (within R) (within Q) := disjoint_left.2 fun i hi hj =>
    disjoint_left.1 hd ((hmem R i).1 hi) ((hmem Q i).1 hj)
  have hg := RandomTree.Reserve.reserve_graph _ _ b h₁ h₂ (by rwa [hcard hR, hcard hQ])
    (by rwa [hcard hQ]) (by rwa [hcard hQ])
  rw [hcard hR, hcard hQ] at hg
  obtain ⟨t, he, hm⟩ := hg
  refine ⟨_, fun i => (t i).image Subtype.val, Nat.sub_le _ _, ?_, fun i => ?_, fun B hB hz => ?_⟩
  · simpa only [card_image_of_injective _ Subtype.val_injective] using he
  · exact image_subset_iff.2 fun w _ => w.property
  have hv := hB.trans hQ
  obtain ⟨f, hi, hf, hf'⟩ := hm (within B) (fun i hi => (hmem Q i).2 (hB ((hmem B i).1 hi)))
    (by rwa [hcard hv])
  refine ⟨Subtype.val ∘ f, Subtype.val_injective.comp hi, fun i => mem_image_of_mem _ (hf i), ?_⟩
  rw [← image_image, hf', image_sdiff _ _ Subtype.val_injective, himg hv, ← h₁, image_union,
    himg hR, himg hQ, union_sdiff_distrib, sdiff_eq_self_of_disjoint (hd.mono_right hB)]

variable (O) in
/-- `H` is tiled with and without the extra objects `U`. -/
def Obj.Flex (H U : Multiset S) : Prop := H ∈ O.T ∧ H + U ∈ O.T

theorem activate_row {t : Finset S} {H : S → Multiset S} {D : Multiset S}
    (h : ∀ w ∈ t, O.Flex (H w) (D + {w})) {w : S} (hw : w ∈ t) :
    (∑ j ∈ t, H j) + D + {w} ∈ O.T := by
  rw [← sum_erase_add t H hw, add_assoc, add_assoc]
  refine O.T.add_mem (O.T.sum_mem fun i hi => (h i (mem_of_mem_erase hi)).1) ?_
  exact (h w hw).2

variable (O) in
/-- Local supplies for the reserve: typed rows, and switches between two objects of one class. -/
structure Obj.Stock (V U₀ : Finset S) (k : ℕ) : Prop where
  sub : V ⊆ U₀
  row : ∀ θ, Supply V k (O.Typed θ)
  exch : ∀ s ∈ V, ∀ t ∈ U₀, s ≠ t → O.cls s = O.cls t →
    Make V k 8 (fun H => H + {s} ∈ O.T ∧ H + {t} ∈ O.T)

omit [DecidableEq S] in
theorem mem_of_val {X : Finset S} {x : Fin 3 → S}
    (he : X.val = ∑ p, {x p}) (p : Fin 3) : x p ∈ X := by
  rw [← mem_val, he, Fin.sum_univ_three]
  fin_cases p <;> simp

theorem Obj.Stock.left (h : O.Stock V U₀ k) (θ : Bool × Bool) (p₀ : Fin 3) :
    Make V k 2 (fun D => ∃ t : Fin 3 → S, (∀ p, t p ∈ U₀ ∧ O.cls (t p) = entry θ p) ∧
      D = ∑ p ∈ univ.erase p₀, {t p}) := by
  refine (h.row θ).make fun X hX hx => ?_
  have hc := hx.card
  obtain ⟨x, hx, he, _⟩ := hx
  refine ⟨X.erase (x p₀), erase_subset _ _, ?_, x,
    fun p => ⟨h.sub (hX (mem_of_val he p)), hx p⟩, ?_⟩
  · rw [card_erase_of_mem (mem_of_val he p₀), hc]
  · rw [erase_val, he, ← add_sum_erase univ (fun p => ({x p} : Multiset S)) (mem_univ p₀),
      Multiset.singleton_add, Multiset.erase_cons_head]

theorem Obj.Stock.attach (h : O.Stock V U₀ k) {θ : Bool × Bool} {t : Fin 3 → S}
    (ht : ∀ p, t p ∈ U₀ ∧ O.cls (t p) = entry θ p) :
    Make V k (3 + 24) (fun H => O.Flex H (∑ p, {t p})) := by
  refine (h.row θ).start (univ.image t) (card_image_le.trans (by simp)) fun X hX hF hx => ?_
  refine ⟨hx.card.le, ?_⟩
  obtain ⟨x, hx, he, hT⟩ := hx
  have hm := make_sum (U:=V) (m:=k) (univ : Finset (Fin 3)) (fun _ => 8)
    (fun p H => H + {x p} ∈ O.T ∧ H + {t p} ∈ O.T) (fun p _ => by
      have hxp := mem_of_val he p
      refine h.exch _ (hX hxp) _ (ht p).1 (fun e => ?_) ((hx p).trans (ht p).2.symm)
      exact disjoint_left.1 hF (mem_image_of_mem t (mem_univ p)) (e ▸ hxp))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hm
  refine hm.map ?_
  rintro D ⟨f, hf, rfl⟩
  constructor
  · rw [he, add_comm, ← sum_add_distrib]
    exact O.T.sum_mem fun p _ => (hf p (mem_univ p)).1
  · rw [add_assoc, ← sum_add_distrib]
    exact O.T.add_mem hT (O.T.sum_mem fun p _ => (hf p (mem_univ p)).2)

theorem Obj.Stock.one_class (h : O.Stock V U₀ k) {j : Cls} (hd : Disjoint R Q)
    (hr : 2*Q.card ≤ R.card) (hq : 1 ≤ Q.card) (hb : 2*b ≤ Q.card)
    (hw : ∀ w ∈ R ∪ Q, w ∈ U₀ ∧ O.cls w = j) :
    Make V k (2600*(R.card + Q.card)) (fun A => ∀ B ⊆ Q, B.card = b →
      A + (R.val + (Q \ B).val) ∈ O.T) := by
  obtain ⟨θ, p₀, hj⟩ := entry_exists j
  obtain ⟨n, t, hn, hsum, hsub, hmatch⟩ := reserve_design hd hr hq hb
  have h1 := make_sum (U:=V) (m:=k) (univ : Finset (Fin n)) (fun _ => 2) _
    fun _ _ => h.left θ p₀
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  refine Make.weaken (k:=n*2 + ∑ i : Fin n, (t i).card*27) (h1.seq ?_)
    (by rw [← sum_mul]; omega)
  rintro _ ⟨D, hD, rfl⟩
  have h2 (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :=
    make_sum (U:=V) (m:=k) (t i) (fun _ => 27) (fun w H => O.Flex H (D i + {w})) (fun w hwt => by
      obtain ⟨c, hc, hDc⟩ := hD i (mem_univ i)
      have h3 := h.attach (θ:=θ) (t:=update c p₀ w) (fun p => by
        by_cases hp : p = p₀
        · subst hp
          rw [update_self]
          exact ⟨(hw w (hsub i hwt)).1, (hw w (hsub i hwt)).2.trans hj.symm⟩
        · rw [update_of_ne hp]; exact hc p)
      have h4 : ∑ p, ({update c p₀ w p} : Multiset S) = D i + {w} := by
        rw [← sum_erase_add univ _ (mem_univ p₀), update_self, hDc]
        congr 1
        exact sum_congr rfl fun p hp => by rw [update_of_ne (ne_of_mem_erase hp)]
      rwa [h4] at h3)
  have h3 := make_sum univ _ _ h2
  simp only [sum_const, smul_eq_mul] at h3
  refine h3.map ?_
  rintro _ ⟨A, hA, rfl⟩ B hB hc
  choose H hH hH' using fun i => hA i (mem_univ i)
  obtain ⟨f, hi, hf, himg⟩ := hmatch B hB hc
  rw [← val_union (hd.mono_right sdiff_subset), ← himg, val_eq_sum,
    sum_image fun _ _ _ _ e => hi e, add_comm (∑ i, D i), ← sum_add_distrib, ← sum_add_distrib]
  refine O.T.sum_mem fun i _ => ?_
  rw [hH' i]
  exact activate_row (hH i) (hf i)

variable (O) in
/-- Objects of one class. -/
def Obj.grp (X : Finset S) (j : Cls) : Finset S := X.filter fun s => O.cls s = j

omit [DecidableEq S] in
theorem val_grp (X : Finset S) : X.val = ∑ j, (O.grp X j).val := by
  rw [val_eq_sum, ← sum_fiberwise X O.cls]
  exact sum_congr rfl fun j _ => (val_eq_sum _).symm

omit [DecidableEq S] in
theorem card_grp (X : Finset S) : ∑ j, (O.grp X j).card = X.card :=
  (card_eq_sum_card_fiberwise (f:=O.cls) fun _ _ => mem_univ _).symm

/-- The reserve: private objects outside `R ∪ Q` that let any `B ⊆ Q` with class counts `b` go. -/
theorem Obj.Stock.ready (h : O.Stock V U₀ k) (hd : Disjoint R Q) (hU : R ∪ Q ⊆ U₀)
    (hr : ∀ j, 2*(O.grp Q j).card ≤ (O.grp R j).card) (hq : ∀ j, 1 ≤ (O.grp Q j).card)
    (hb : ∀ j, 2*b ≤ (O.grp Q j).card) :
    Make V k (2600*(R.card + Q.card)) (fun A => ∀ B ⊆ Q, (∀ j, O.cnt B.val j = b) →
      A + (R.val + (Q \ B).val) ∈ O.T) := by
  have h1 := make_sum (U:=V) (m:=k) (univ : Finset Cls) _ _ fun j _ =>
    h.one_class (R:=O.grp R j) (Q:=O.grp Q j) (b:=b) (j:=j)
      (hd.mono (filter_subset _ _) (filter_subset _ _)) (hr j) (hq j) (hb j) (fun w hw => by
        rcases mem_union.1 hw with hw | hw
        · exact ⟨hU (mem_union_left _ (mem_filter.1 hw).1), (mem_filter.1 hw).2⟩
        · exact ⟨hU (mem_union_right _ (mem_filter.1 hw).1), (mem_filter.1 hw).2⟩)
  rw [← mul_sum, sum_add_distrib, card_grp, card_grp] at h1
  refine h1.map ?_
  rintro _ ⟨A, hA, rfl⟩ B hB hc
  rw [val_grp (O:=O) R, val_grp (O:=O) (Q \ B), ← sum_add_distrib, ← sum_add_distrib]
  refine O.T.sum_mem fun j _ => ?_
  have he : O.grp (Q \ B) j = O.grp Q j \ O.grp B j := by
    ext s
    simp only [Obj.grp, mem_filter, mem_sdiff]
    tauto
  rw [he]
  exact hA j (mem_univ j) _ (filter_subset_filter _ hB) ((cnt_finset B j).symm.trans (hc j))

/-- Top a small balanced subset of `Q` up to class counts `2l`. -/
theorem pad (rows : ∀ θ, Supply Q κ (O.Typed θ)) (hκ : 30*l ≤ κ) {X : Finset S}
    (hb : Balanced (O.cnt X.val)) (hc : X.card ≤ l) :
    ∃ Y ⊆ Q, Disjoint X Y ∧ Y.val ∈ O.T ∧ ∀ j, O.cnt (X ∪ Y).val j = 2*l := by
  have h1 : O.cnt X.val (0, false) + O.cnt X.val (0, true) ≤ X.card := by
    rw [cnt_finset, cnt_finset, ← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · exact disjoint_left.2 fun s hs hs' => by
        have := (mem_filter.1 hs).2.symm.trans (mem_filter.1 hs').2
        simp at this
  obtain ⟨p, hp, hv⟩ := supplement hb (h1.trans hc)
  let jobs : Finset (Σ _ : Bool × Bool, ℕ) := univ.sigma fun θ => range (p θ)
  have hjc : jobs.card ≤ 8*l := by
    rw [card_sigma]
    simp only [card_range]
    refine (sum_le_card_nsmul univ p (2*l) fun θ _ => hp θ).trans ?_
    simp
    omega
  have h2 := make_sum (U:=Q) (m:=κ) jobs (fun _ => 3)
    (fun i D => (∀ j, O.cnt D j = typeVec i.1 j) ∧ D ∈ O.T) (fun i _ =>
      (rows i.1).make fun Z _ hZ => ⟨Z, subset_rfl, hZ.card.le, hZ.cnt,
        by obtain ⟨_, _, _, h⟩ := hZ; exact h⟩)
  rw [sum_const, smul_eq_mul] at h2
  obtain ⟨Y, hY, _, hd, f, hf, he⟩ := h2 X (by omega)
  refine ⟨Y, hY, hd, he ▸ O.T.sum_mem fun i hi => (hf i hi).2, fun j => ?_⟩
  rw [val_union hd, cnt_add, he, cnt_sum, sum_congr rfl fun i hi => (hf i hi).1 j,
    sum_sigma, ← hv j]
  simp

/-- The whole reserve is tiled. -/
theorem whole {H : Finset S}
    (ready : ∀ B ⊆ Q, (∀ j, O.cnt B.val j = 2*l) → H.val + (R.val + (Q \ B).val) ∈ O.T)
    (rows : ∀ θ, Supply Q κ (O.Typed θ)) (hκ : 30*l ≤ κ) : H.val + (R.val + Q.val) ∈ O.T := by
  obtain ⟨C₀, hC₀, _, hT₀, hc₀⟩ := pad (X:=∅) rows hκ (by simp [Balanced, Obj.cnt]) (by simp)
  rw [empty_union] at hc₀
  have := O.T.add_mem (ready C₀ hC₀ hc₀) hT₀
  rwa [add_assoc, add_assoc, val_sdiff hC₀] at this

/-- **Absorption.** A tiling of nearly everything outside the reserve completes to a tiling. -/
theorem finish {E H F : Finset S} (hRQ : Disjoint R Q) (hH : Disjoint H (R ∪ Q))
    (hE : H ∪ (R ∪ Q) ⊆ E)
    (ready : ∀ B ⊆ Q, (∀ j, O.cnt B.val j = 2*l) → H.val + (R.val + (Q \ B).val) ∈ O.T)
    (thr : ∀ s ∈ E, Supply Q κ (fun X => X.card = 2 ∧ {s} + X.val ∈ O.T))
    (rows : ∀ θ, Supply Q κ (O.Typed θ)) (hκ : 30*l ≤ κ) (hbal : Balanced (O.cnt E.val))
    (hF : F ⊆ E \ (H ∪ (R ∪ Q))) (hFT : F.val ∈ O.T)
    (hW : 3*((E \ (H ∪ (R ∪ Q))) \ F).card ≤ l) : E.val ∈ O.T := by
  generalize hWd : (E \ (H ∪ (R ∪ Q))) \ F = W at hW
  have hWE : W ⊆ E := by rw [← hWd]; exact sdiff_subset.trans sdiff_subset
  have hEv : E.val = W.val + F.val + (H.val + (R.val + Q.val)) := by
    rw [← val_union hRQ, ← val_union hH, ← hWd, val_sdiff hF, val_sdiff hE]
  have hres := whole ready rows hκ
  have hWb : Balanced (O.cnt W.val) := by
    have h1 : Balanced (fun j => O.cnt (F.val + (H.val + (R.val + Q.val))) j + O.cnt W.val j) := by
      have h2 : E.val = F.val + (H.val + (R.val + Q.val)) + W.val := by rw [hEv]; abel
      rw [h2] at hbal
      exact (funext fun j => cnt_add _ _ j : O.cnt _ = _) ▸ hbal
    exact h1.cancel (T_balanced (O.T.add_mem hFT hres))
  -- complete every leftover object separately inside `Q`
  have h2 := make_sum (U:=Q) (m:=κ) W (fun _ => 2) (fun s D => {s} + D ∈ O.T) (fun s hs =>
    (thr s (hWE hs)).make fun Z _ hZ => ⟨Z, subset_rfl, hZ.1.le, hZ.2⟩)
  rw [sum_const, smul_eq_mul] at h2
  obtain ⟨X, hX, hXc, _, f, hf, he⟩ := h2 ∅ (by simp; omega)
  have hWX : W.val + X.val ∈ O.T := by
    rw [he, val_eq_sum W, ← sum_add_distrib]
    exact O.T.sum_mem hf
  have hXb : Balanced (O.cnt X.val) := by
    refine Balanced.cancel (v:=O.cnt W.val) ?_ hWb
    exact (funext fun j => cnt_add _ _ j : O.cnt _ = _) ▸ T_balanced hWX
  obtain ⟨Y, hY, hd, hYT, hc⟩ := pad rows hκ hXb (by omega)
  have hXY := union_subset hX hY
  have h3 := O.T.add_mem (O.T.add_mem hFT (O.T.add_mem hWX hYT)) (ready _ hXY hc)
  have h4 : F.val + (W.val + X.val + Y.val) + (H.val + (R.val + (Q \ (X ∪ Y)).val)) = E.val := by
    rw [hEv, ← val_sdiff hXY, val_union hd]
    abel
  rwa [h4] at h3

end LargeTrees.Rows
