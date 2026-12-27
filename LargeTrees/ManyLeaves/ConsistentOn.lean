import LargeTrees.ManyLeaves.Anchor.Main

/-!
# Consistent labellings on a finite vertex set

`ConsOn C z p f`: `f` is a consistent labelling (integer valued) of the rooted tree with vertex set `C`,
root `z`, parent map `p`. Operations used in `degree.tex`:

* `ConsOn.scale`: multiply all labels by a positive constant.
* `ConsOn.pairs`: add leaves, an even number at each parent, all parents having large labels.
* `ConsOn.graceful`: fill at zero.
* `anchor_holes_on`: `Anchor.anchor_holes` for such trees.
-/

open Finset

namespace LargeTrees.ManyLeaves

variable {V : Type*} [DecidableEq V]

structure ConsOn (C : Finset V) (z : V) (p : V → V) (f : V → ℤ) : Prop where
  root : z ∈ C
  zero : f z = 0
  pos : ∀ v ∈ C, v ≠ z → 0 < f v
  inj : Set.InjOn f C
  bal : ((C.erase z).val.map fun v => |f v - f (p v)|) = (C.erase z).val.map f

variable {C : Finset V} {z : V} {p : V → V} {f : V → ℤ}

theorem ConsOn.nonneg (h : ConsOn C z p f) {v : V} (hv : v ∈ C) : 0 ≤ f v := by
  by_cases hz : v = z
  · rw [hz, h.zero]
  · exact (h.pos v hv hz).le

theorem ConsOn.scale (h : ConsOn C z p f) {L : ℤ} (hL : 0 < L) :
    ConsOn C z p fun v => L * f v where
  root := h.root
  zero := by simp [h.zero]
  pos := fun v hv hz => mul_pos hL (h.pos v hv hz)
  inj := fun v hv w hw e => h.inj hv hw (mul_left_cancel₀ hL.ne' e)
  bal := by
    have := congrArg (Multiset.map fun x => L * x) h.bal
    rw [Multiset.map_map, Multiset.map_map] at this
    refine Eq.trans (Multiset.map_congr rfl fun v _ => ?_) this
    simp only [Function.comp_apply]
    rw [← mul_sub, abs_mul, abs_of_pos hL]

/-- Two new leaves `x, t - x` at a vertex labelled `t`. -/
theorem ConsOn.pair (h : ConsOn C z p f) (hin : ∀ v ∈ C, v ≠ z → p v ∈ C) {a b c : V} (hab : a ≠ b)
    (ha : a ∉ C) (hb : b ∉ C) (hc : c ∈ C) (hpa : p a = c) (hpb : p b = c)
    (hcnt : 4 * (C.card : ℤ) + 8 ≤ f c) :
    ∃ f' : V → ℤ, ConsOn (insert a (insert b C)) z p f' ∧ (∀ v ∈ C, f' v = f v) ∧
      f' a < f c ∧ f' b < f c := by
  set t := f c with ht
  -- a fresh `x` below `t / 2`
  obtain ⟨x, hx, hxn⟩ : ∃ x ∈ Ioo (0 : ℤ) (t / 2),
      x ∉ C.image f ∪ C.image fun v => t - f v := by
    apply exists_mem_not_mem_of_card_lt_card
    have h1 : (C.image f ∪ C.image fun v => t - f v).card ≤ C.card + C.card :=
      (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    have h2 : (Ioo (0 : ℤ) (t / 2)).card = (t / 2 - 0 - 1).toNat := Int.card_Ioo _ _
    omega
  rw [mem_Ioo] at hx
  rw [mem_union, not_or] at hxn
  have hxf : ∀ v ∈ C, f v ≠ x := fun v hv e => hxn.1 (mem_image.2 ⟨v, hv, e⟩)
  have hxf' : ∀ v ∈ C, f v ≠ t - x := fun v hv e =>
    hxn.2 (mem_image.2 ⟨v, hv, by simp only [e]; ring⟩)
  have h2x : 2 * x < t := by omega
  let f' : V → ℤ := fun v => if v = a then x else if v = b then t - x else f v
  have fa : f' a = x := by simp [f']
  have fb : f' b = t - x := by simp [f', hab.symm]
  have fC : ∀ v ∈ C, f' v = f v := fun v hv => by
    simp only [f']
    rw [if_neg (fun e : v = a => ha (e ▸ hv)), if_neg (fun e : v = b => hb (e ▸ hv))]
  have hza : a ≠ z := fun e => ha (e ▸ h.root)
  have hzb : b ≠ z := fun e => hb (e ▸ h.root)
  have hbC : b ∉ C.erase z := fun e => hb (mem_of_mem_erase e)
  have haC : a ∉ insert b (C.erase z) := by
    rw [mem_insert, not_or]; exact ⟨hab, fun e => ha (mem_of_mem_erase e)⟩
  have her : (insert a (insert b C)).erase z = insert a (insert b (C.erase z)) := by
    rw [erase_insert_of_ne hza, erase_insert_of_ne hzb]
  refine ⟨f', ⟨by simp [h.root], by rw [fC z h.root, h.zero], ?_, ?_, ?_⟩, fC, ?_, ?_⟩
  · intro v hv hvz
    rcases mem_insert.1 hv with rfl | hv
    · rw [fa]; exact hx.1
    rcases mem_insert.1 hv with rfl | hv
    · rw [fb]; omega
    · rw [fC v hv]; exact h.pos v hv hvz
  · intro v hv w hw e
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hv hw
    rcases hv with rfl | rfl | hv <;> rcases hw with rfl | rfl | hw
    · rfl
    · rw [fa, fb] at e; omega
    · rw [fa, fC w hw] at e; exact absurd e.symm (hxf w hw)
    · rw [fa, fb] at e; omega
    · rfl
    · rw [fb, fC w hw] at e; exact absurd e.symm (hxf' w hw)
    · rw [fa, fC v hv] at e; exact absurd e (hxf v hv)
    · rw [fb, fC v hv] at e; exact absurd e (hxf' v hv)
    · rw [fC v hv, fC w hw] at e; exact h.inj hv hw e
  · rw [her, insert_val_of_not_mem haC, insert_val_of_not_mem hbC]
    simp only [Multiset.map_cons]
    have e1 : ((C.erase z).val.map fun v => |f' v - f' (p v)|) =
        (C.erase z).val.map fun v => |f v - f (p v)| := Multiset.map_congr rfl fun v hv => by
      have hv' := mem_erase.1 (mem_def.2 hv)
      rw [fC v hv'.2, fC _ (hin v hv'.2 hv'.1)]
    have e2 : (C.erase z).val.map f' = (C.erase z).val.map f :=
      Multiset.map_congr rfl fun v hv => fC v (mem_of_mem_erase (mem_def.2 hv))
    rw [e1, e2, h.bal, hpa, hpb, fC c hc, fa, fb, ← ht]
    rw [show |x - t| = t - x by rw [abs_of_neg] <;> omega,
      show |t - x - t| = x by rw [abs_of_neg] <;> omega, Multiset.cons_swap]
  · rw [fa]; omega
  · rw [fb]; omega

/-- Leaves in even numbers at parents with large labels. -/
theorem ConsOn.pairs (P : Finset V) : ∀ {C : Finset V} {f : V → ℤ}, ConsOn C z p f →
    (∀ v ∈ C, v ≠ z → p v ∈ C) → Disjoint C P → (∀ v ∈ P, p v ∈ C) →
    (∀ c, Even (P.filter fun v => p v = c).card) →
    (∀ v ∈ P, 4 * ((C.card : ℤ) + P.card) + 8 ≤ f (p v)) →
    ∃ f' : V → ℤ, ConsOn (C ∪ P) z p f' ∧ (∀ v ∈ C, f' v = f v) ∧ ∀ v ∈ P, f' v < f (p v) := by
  induction P using Finset.strongInduction with
  | _ P ih =>
    intro C f h hin hd hp hev hB
    rcases P.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨f, by simpa using h, fun _ _ => rfl, by simp⟩
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ P.filter (fun v => p v = p a), b ≠ a := by
      have h1 : a ∈ P.filter fun v => p v = p a := mem_filter.2 ⟨ha, rfl⟩
      have h2 := card_pos.2 ⟨a, h1⟩
      have h3 := hev (p a)
      exact exists_mem_ne (by obtain ⟨k, hk⟩ := h3; omega) a
    obtain ⟨hbP, hpb⟩ := mem_filter.1 hb
    have haC : a ∉ C := fun e => disjoint_left.1 hd e ha
    have hbC : b ∉ C := fun e => disjoint_left.1 hd e hbP
    have hcP : 0 < P.card := card_pos.2 ⟨a, ha⟩
    obtain ⟨f₁, h₁, old₁, la, lb⟩ := h.pair hin (Ne.symm hba) haC hbC (hp a ha) rfl hpb
      (by have := hB a ha; omega)
    have hbE : b ∈ P.erase a := mem_erase.2 ⟨hba, hbP⟩
    have hcard : (insert a (insert b C)).card = C.card + 2 := by
      rw [card_insert_of_not_mem, card_insert_of_not_mem hbC]
      rw [mem_insert, not_or]; exact ⟨Ne.symm hba, haC⟩
    have hcard' : ((P.erase a).erase b).card + 2 = P.card := by
      have h1 := card_erase_add_one hbE
      have h2 := card_erase_add_one ha
      omega
    have hsubP : ∀ v ∈ (P.erase a).erase b, v ∈ P := fun v hv => mem_of_mem_erase (mem_of_mem_erase hv)
    obtain ⟨f₂, h₂, old₂, low₂⟩ := ih ((P.erase a).erase b)
      ((erase_ssubset hbE).trans (erase_ssubset ha)) h₁
      (fun v hv hvz => by
        simp only [mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hv
        · exact Or.inr (Or.inr (hp _ ha))
        · exact Or.inr (Or.inr (hp _ hbP))
        · exact Or.inr (Or.inr (hin v hv hvz)))
      (by
        rw [disjoint_left]
        intro v hv hv'
        simp only [mem_insert] at hv
        rcases hv with rfl | rfl | hv
        · exact not_mem_erase _ _ (mem_of_mem_erase hv')
        · exact not_mem_erase _ _ hv'
        · exact disjoint_left.1 hd hv (hsubP v hv'))
      (fun v hv => mem_insert_of_mem (mem_insert_of_mem (hp v (hsubP v hv))))
      (fun c => by
        by_cases hc : p a = c
        · have e : ((P.erase a).erase b).filter (fun v => p v = c) =
              ((P.filter fun v => p v = c).erase a).erase b := by
            ext v; simp only [mem_filter, mem_erase]; tauto
          have m1 : a ∈ P.filter fun v => p v = c := mem_filter.2 ⟨ha, hc⟩
          have m2 : b ∈ (P.filter fun v => p v = c).erase a :=
            mem_erase.2 ⟨hba, mem_filter.2 ⟨hbP, hpb.trans hc⟩⟩
          have h1 := card_erase_add_one m2
          have h2 := card_erase_add_one m1
          rw [e]
          obtain ⟨k, hk⟩ := hev c
          exact ⟨k - 1, by omega⟩
        · have e : ((P.erase a).erase b).filter (fun v => p v = c) = P.filter fun v => p v = c := by
            ext v
            simp only [mem_filter, mem_erase]
            constructor
            · rintro ⟨⟨-, -, h1⟩, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              exact ⟨⟨fun e => hc (hpb.symm.trans (e ▸ h2)), fun e => hc (e ▸ h2), h1⟩, h2⟩
          rw [e]; exact hev c)
      (fun v hv => by
        have hv' := hsubP v hv
        rw [old₁ _ (hp v hv'), hcard]
        have := hB v hv'
        push_cast; omega)
    refine ⟨f₂, ?_, fun v hv => ?_, fun v hv => ?_⟩
    · have e : insert a (insert b C) ∪ (P.erase a).erase b = C ∪ P := by
        ext v
        simp only [mem_union, mem_insert, mem_erase]
        constructor
        · rintro ((rfl | rfl | h1) | h1)
          · exact Or.inr ha
          · exact Or.inr hbP
          · exact Or.inl h1
          · exact Or.inr h1.2.2
        · rintro (h1 | h1)
          · exact Or.inl (Or.inr (Or.inr h1))
          · by_cases e1 : v = a
            · exact Or.inl (Or.inl e1)
            by_cases e2 : v = b
            · exact Or.inl (Or.inr (Or.inl e2))
            exact Or.inr ⟨e2, e1, h1⟩
      rwa [e] at h₂
    · rw [old₂ v (mem_insert_of_mem (mem_insert_of_mem hv)), old₁ v hv]
    · by_cases e1 : v = a
      · subst e1; rw [old₂ v (mem_insert_self _ _)]; exact la
      by_cases e2 : v = b
      · subst e2; rw [old₂ v (mem_insert_of_mem (mem_insert_self _ _)), hpb]; exact lb
      have := low₂ v (mem_erase.2 ⟨e2, mem_erase.2 ⟨e1, hv⟩⟩)
      rwa [old₁ _ (hp v hv)] at this

open RandomTree in
/-- **Fill at zero.** -/
theorem ConsOn.graceful {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n} (R : Prune.Rooted G z)
    {C : Finset (Fin n)} {f : Fin n → ℤ} (h : ConsOn C z R.p f) (hout : ∀ v ∉ C, R.p v = z)
    (hin : ∀ v ∈ C, R.p v ∈ C) (hlt : ∀ v ∈ C, f v < n) : Graceful G := by
  have hc : ∀ v ∈ C, ((f v).toNat : ℤ) = f v := fun v hv => Int.toNat_of_nonneg (h.nonneg hv)
  refine fill_zero R C h.root hout hin (fun v => (f v).toNat) (by simp [h.zero]) ?_ ?_ ?_
  · intro v hv w hw e
    refine h.inj hv hw ?_
    rw [← hc v hv, ← hc w hw]; exact congrArg _ e
  · intro v hv
    have := hlt v hv
    have := h.nonneg hv
    show (f v).toNat < n
    omega
  · have := congrArg (Multiset.map Int.toNat) h.bal
    rw [Multiset.map_map, Multiset.map_map] at this
    refine Eq.trans (Multiset.map_congr rfl fun v hv => ?_) this
    have hv' := mem_of_mem_erase (mem_def.2 hv)
    have h1 := h.nonneg hv'
    have h2 := h.nonneg (hin v hv')
    simp only [Function.comp_apply, BoundedSkeleton.len_mk]
    rcases le_total (f v) (f (R.p v)) with h3 | h3
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega

theorem len_cast (a b : ℕ) : ((BoundedSkeleton.len s(a, b) : ℕ) : ℤ) = |(a : ℤ) - b| := by
  rw [BoundedSkeleton.len_mk]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

open Anchor in
/-- **Anchor with holes on a vertex set.** -/
theorem anchor_holes_on (hz : z ∈ C) (hin : ∀ v ∈ C, v ≠ z → p v ∈ C) (κ : V → ℕ)
    (hκ : Set.InjOn κ C) (hdec : ∀ v ∈ C, v ≠ z → κ (p v) < κ v) {r : ℕ} (hr : 1 ≤ r)
    (g : ℕ → ℕ → V) (hgC : ∀ i < r, ∀ t < 43, g i t ∈ C ∧ g i t ≠ z)
    (hg : ∀ i < r, ∀ t, t + 1 < 43 → p (g i (t + 1)) = g i t)
    (hbare : ∀ i < r, ∀ t, t + 1 < 43 → ∀ v ∈ C, v ≠ z → p v = g i t → v = g i (t + 1))
    (hdis : ∀ i < r, ∀ i' < r, ∀ t < 43, ∀ t' < 43, g i t = g i' t' → i = i')
    (Q : Finset V) (hQ : 2 * Q.card ≤ r) (F A B : ℤ) (hF : kap * (3 * (C.card : ℤ) + 1) ≤ F)
    (hA : 4097 * F ≤ A) (hB : 3 ^ 21 * B + C.card ≤ F) :
    ∃ f : V → ℤ, ConsOn C z p f ∧ (∀ v ∈ C, f v ≤ A) ∧ (∀ v ∈ Q, v ∈ C → v ≠ z → B ≤ f v) ∧
      ∀ i < r, ∃ t, t + 20 ≤ 43 ∧ HoleAt F (A - F) fun j => f (g i (t + j)) := by
  obtain ⟨s', idx, hs1, hs2, hmono⟩ := BoundedSkeleton.enum z C κ hκ
  have hidx : ∀ v ∈ C, ∀ w ∈ C, idx v = idx w → v = w := fun v hv w hw e => by
    rw [← (hs2 v hv).2, ← (hs2 w hw).2, e]
  have hidxz : idx z = 0 := by
    by_contra h0
    obtain ⟨h0C, h0i⟩ := hs1 0 (card_pos.2 ⟨z, hz⟩)
    have hne : s' 0 ≠ z := fun h => h0 (by rw [← h, h0i])
    have := hmono _ (hin _ h0C hne) _ h0C (hdec _ h0C hne)
    omega
  have hs0 : ∀ v, 1 ≤ v → v < C.card → s' v ≠ z := fun v h1 h2 h => by
    have := (hs1 v h2).2
    rw [h, hidxz] at this; omega
  set par : ℕ → ℕ := fun v => idx (p (s' v)) with hpar
  have hpar' : ∀ v, 1 ≤ v → v < C.card → par v < v := fun v h1 h2 => by
    obtain ⟨hvC, hvi⟩ := hs1 v h2
    have := hmono _ (hin _ hvC (hs0 v h1 h2)) _ hvC (hdec _ hvC (hs0 v h1 h2))
    rwa [hvi] at this
  obtain ⟨f, ⟨hf0, hfinj, hfc⟩, hfA, hfB, hhole⟩ := anchor_holes hpar' hr
    (fun i t => idx (g i t)) (fun i hi t ht => (hs2 _ (hgC i hi t ht).1).1)
    (fun i hi t ht h => (hgC i hi t ht).2 (hidx _ (hgC i hi t ht).1 _ hz (h.trans hidxz.symm)))
    (fun i hi t ht => by
      simp only [hpar]; rw [(hs2 _ (hgC i hi _ ht).1).2, hg i hi t ht])
    (fun i hi t ht v hv hv0 h => by
      have hvz := hs0 v (Nat.pos_of_ne_zero hv0) hv
      obtain ⟨hvC, hvi⟩ := hs1 v hv
      have := hidx _ (hin _ hvC hvz) _ (hgC i hi t (by omega)).1 h
      show v = idx (g i (t + 1))
      rw [← hbare i hi t ht _ hvC hvz this, hvi])
    (fun i hi i' hi' t ht t' ht' h =>
      hdis i hi i' hi' t ht t' ht' (hidx _ (hgC i hi t ht).1 _ (hgC i' hi' t' ht').1 h))
    ((Q.filter (· ∈ C)).image idx)
    ((Nat.mul_le_mul_left 2 (card_image_le.trans (card_filter_le _ _))).trans hQ) F A B hF hA hB
  have hval : (C.erase z).val.map idx = (Ico 1 C.card).val := by
    have himg : (C.erase z).image idx = Ico 1 C.card := by
      ext i
      simp only [mem_image, mem_erase, mem_Ico]
      constructor
      · rintro ⟨v, ⟨hvz, hvC⟩, rfl⟩
        refine ⟨Nat.one_le_iff_ne_zero.2 fun h => hvz (hidx v hvC z hz (h.trans hidxz.symm)),
          (hs2 v hvC).1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨s' i, ⟨hs0 i h1 h2, (hs1 i h2).1⟩, (hs1 i h2).2⟩
    rw [← himg, image_val_of_injOn fun v hv w hw h =>
      hidx v (mem_of_mem_erase hv) w (mem_of_mem_erase hw) h]
  refine ⟨fun v => (f (idx v) : ℤ), ⟨hz, by simp [hidxz, hf0], ?_, ?_, ?_⟩,
    fun v hv => hfA _ (hs2 v hv).1, fun v hvQ hv hvz => ?_, hhole⟩
  · intro v hv hvz
    have h1 := (hs2 v hv).1
    have : f (idx v) ≠ 0 := fun h => hvz (hidx v hv z hz (by
      rw [hidxz]
      exact hfinj (mem_range.2 h1) (mem_range.2 (by omega)) (h.trans hf0.symm)))
    show (0 : ℤ) < f (idx v)
    omega
  · intro v hv w hw h
    exact hidx v hv w hw (hfinj (mem_range.2 (hs2 v hv).1) (mem_range.2 (hs2 w hw).1)
      (by have h' : ((f (idx v) : ℕ) : ℤ) = f (idx w) := h; exact_mod_cast h'))
  · have := congrArg (Multiset.map ((↑) : ℕ → ℤ)) hfc
    rw [← hval, Multiset.map_map, Multiset.map_map, Multiset.map_map, Multiset.map_map] at this
    refine Eq.trans (Multiset.map_congr rfl fun v hv => ?_) this.symm
    simp only [Function.comp_apply, hpar]
    rw [(hs2 v (mem_of_mem_erase (mem_def.2 hv))).2, len_cast]
  · exact hfB _ (mem_image.2 ⟨v, mem_filter.2 ⟨hvQ, hv⟩, rfl⟩) (hs2 v hv).1
      fun h => hvz (hidx v hv z hz (h.trans hidxz.symm))

end LargeTrees.ManyLeaves
