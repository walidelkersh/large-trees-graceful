import LargeTrees.LongChains.Hubs.TiltBalance
import LargeTrees.LongChains.Layout.Balance

/-!
# Class 4: balance of a layout with tilted hub links

`Bulk.tw`: the tilts of a layout as kinds 4 and 5 (labels moved away from a hub with a low label). Tilted units hang on hubs, compensators sit in the tilt blocks.
**`Lay.bal4`**: with `3t` tilted hub children and `t` tilt blocks in each half the row data satisfy `Bulk.Bal4` with `g = 6t`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

/-- Kind of a tilted packet of the half `β`. -/
def kd (β : Bool) : ℕ := if β then 5 else 4

/-- Row data with the tilts as kinds 4 and 5. -/
def Bulk.tw {R J₀ E₀ St : Type} (Z : Bulk R J₀ E₀ St) : Bulk R J₀ E₀ St where
  D := Z.D
  β := Z.β
  h := Z.h
  κ ρ i := if Z.κ ρ i = 0 then 0 else kd (Z.β ρ i)

theorem kd_ne (β : Bool) : kd β ≠ 0 ∧ kd β ≠ 1 ∧ kd β ≠ 2 ∧ kd β ≠ 3 ∧ kd β ≤ 5 := by cases β <;> decide

theorem tw_ne {R J₀ E₀ St : Type} {Z : Bulk R J₀ E₀ St} {ρ i} : Z.tw.κ ρ i ≠ 0 ↔ Z.κ ρ i ≠ 0 := by
  show (if Z.κ ρ i = 0 then 0 else kd (Z.β ρ i)) ≠ 0 ↔ _
  split_ifs with h
  · simp [h]
  · exact iff_of_true (kd_ne _).1 h

theorem Bulk.Ok.tw {R J₀ E₀ St : Type} {Z : Bulk R J₀ E₀ St} (ok : Z.Ok) : Z.tw.Ok where
  c2 := ok.c2
  h1 := ok.h1
  k2 ρ i := by
    show (if Z.κ ρ i = 0 then 0 else kd (Z.β ρ i)) ≠ 3 ∧ (if Z.κ ρ i = 0 then 0 else kd (Z.β ρ i)) ≤ 5
    split_ifs
    · exact ⟨by norm_num, by norm_num⟩
    · exact (kd_ne _).2.2.2
  ed ρ e i j σ τ h := by obtain ⟨h1, h2, h3, h4⟩ := ok.ed ρ e i j σ τ h; exact ⟨h1, h2, h3, if_pos h4⟩
  an ρ s v h := if_pos (ok.an ρ s v h)

variable {X R Γ Ix J E J₀ St : Type} {F : UF X} {q L : ℕ} {n : ℕ → ℕ} {mJ : ℕ} {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J}
variable [Fintype X] {T : Tlt X} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {jv : F.P → J₀} {sn : Ix → Bool → St} {hL : 0 < L}

/-- At most `Δ+4` edges start at a tilted unit with `Δ` neighbours in the rows: four of them at the sides. -/
theorem cnt_e1' (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) (ga : Gads ctr sd) (cm : ∀ γ c, Y.st (ctr γ) = .m c → ∃ x z, Y.base x = some c ∧ z < Y.Zb ∧ Y.bk x z = .sd γ) {Δ : ℕ}
    (hd : ∀ x, T.tl x → (univ.filter fun v => F.Nbr (F.pk x 0) v ∧ ∃ c, Y.mn v c).card ≤ Δ) :
    (univ.filter fun p : F.P × F.P => F.Nbr p.1 p.2 ∧ (∃ c, Y.mn p.1 c ∧ Y.mn p.2 c) ∧ T.k (Y.vp ctr p.1) = 1).card ≤ (univ.filter fun x => T.tl x).card * (Δ+4) := by
  choose g hg using fun x : {x // T.tl x} => (tk.l1 x.1 x.2).2.2.2
  let A : {x // T.tl x} → Finset (F.P × F.P) := fun x => (({F.pk x.1 0} : Finset F.P) ×ˢ univ.filter fun v => F.Nbr (F.pk x.1 0) v ∧ ∃ c, Y.mn v c) ∪
    (univ : Finset (Bool × Bool)).image fun p => (sd (g x) p.1, F.nx (sd (g x) p.1) p.2)
  have e : (univ.filter fun x => T.tl x).card = (univ : Finset {x // T.tl x}).card := by rw [card_univ, Fintype.card_subtype]
  rw [e]
  refine (card_le_card (t := univ.biUnion A) ?_).trans (card_biUnion_le_card_mul _ _ _ fun x _ => ?_)
  · rintro ⟨u, v⟩ hp
    obtain ⟨-, a1, ⟨c, a2, a3⟩, a4⟩ := mem_filter.1 hp
    have a1 : F.Nbr u v := a1
    have a2 : Y.mn u c := a2
    have a4 : T.k (Y.vp ctr u) = 1 := a4
    rcases a2 with a2 | ⟨γ, σ, a2⟩
    · rw [vp_m a2] at a4
      obtain ⟨b1, b2⟩ := tl_of tk a4
      refine mem_biUnion.2 ⟨⟨u.1, b1⟩, mem_univ _, mem_union_left _ (mem_product.2 ⟨mem_singleton.2 b2, mem_filter.2 ⟨mem_univ _, ?_, c, a3⟩⟩)⟩
      show F.Nbr (F.pk u.1 0) v
      rw [← b2]; exact a1
    · rw [vp_s a2] at a4
      obtain ⟨b1, b2⟩ := tl_of tk a4
      have b3 : γ = g ⟨(ctr γ).1, b1⟩ := ga.inj (b2.trans (hg ⟨(ctr γ).1, b1⟩).symm)
      obtain ⟨b4, b5, -⟩ := ok.side_of_st a2
      obtain ⟨-, ⟨x₁, k, k0, k1, e1⟩, -⟩ := side_nx ok cm b5 σ
      rw [b4, e1] at a1
      obtain ⟨d, b6⟩ := (nx_nbr k0 k1 v).1 a1
      refine mem_biUnion.2 ⟨⟨(ctr γ).1, b1⟩, mem_univ _, mem_union_right _ (mem_image.2 ⟨(σ, d), mem_univ _, ?_⟩)⟩
      show (sd (g ⟨(ctr γ).1, b1⟩) σ, F.nx (sd (g ⟨(ctr γ).1, b1⟩) σ) d) = (u, v)
      rw [← b3, e1, b6, b4, e1]
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans (by simp)))
    rw [card_product, card_singleton, one_mul]; exact hd x.1 x.2

/-- Classes of the tilted variables: compensators are ordinary, tilted units are centres. -/
theorem Lay.k_cla (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) (hj : Nam Y F jv) (cm : ∀ γ c, Y.st (ctr γ) = .m c → ∃ x z, Y.base x = some c ∧ z < Y.Zb ∧ Y.bk x z = .sd γ) {ρ : R} {i : J₀} :
    (((Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).D ρ).cla i = some 0 → T.k (Y.pw F jv ρ i) ≠ 1) ∧ (((Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).D ρ).cla i = some 1 → T.k (Y.pw F jv ρ i) ≠ 2) := by
  have key : ∀ {a}, ((Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).D ρ).cla i = some a → a = if ∃ γ, ctr γ = Y.pw F jv ρ i then 1 else 0 := fun {a} h => by
    obtain ⟨v, h1, rfl⟩ := Lay.cla_some h
    rw [Lay.cla_eq ok hj cm h1] at h
    rw [pw_eq hj h1]
    split_ifs at h ⊢ <;> exact (Option.some.inj h).symm
  constructor <;> intro h h3 <;> have h1 := key h
  · obtain ⟨h4, h5⟩ := tl_of tk h3
    obtain ⟨γ, h6⟩ := (tk.l1 _ h4).2.2.2
    rw [if_pos ⟨γ, h6.trans h5.symm⟩] at h1; exact absurd h1 (by decide)
  · obtain ⟨h4, j, h5⟩ := tq_of h3
    by_cases h2 : ∃ γ, ctr γ = Y.pw F jv ρ i
    · obtain ⟨γ, h6⟩ := h2; exact tk.q2 _ h4 γ _ (by omega) (by omega) (h6.trans h5)
    · rw [if_neg h2] at h1; exact absurd h1 (by decide)

/-- Counting kinds after `Bulk.tw`. -/
theorem kd_cnt {A : Type} [Fintype A] (k : A → ℕ) (b : A → Bool) {κ : ℕ} (hκ : κ ≠ 0) (β : Bool) {n : ℕ} (h : (univ.filter fun o => k o ≠ 0 ∧ b o = β).card = n) :
    (univ.filter fun o => (if k o = 0 then 0 else kd (b o)) = κ ∧ b o = β).card = if κ = kd β then n else 0 := by
  split_ifs with h1
  · rw [← h]
    refine congrArg _ (filter_congr fun o _ => and_congr_left fun h2 => ?_)
    subst h1; rw [h2]
    split_ifs with h3
    · exact iff_of_false (fun h4 => (kd_ne β).1 h4.symm) fun h4 => h4 h3
    · exact iff_of_true rfl h3
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ ⟨h2, h3⟩ => ?_)
    split_ifs at h2
    · exact hκ h2.symm
    · exact h1 (by rw [← h2, h3])

/-- **Balance with tilted hub links.** `hd`: neighbours of a tilted unit in the rows; `hk1`, `hk2`: the packets with hub links, all tilted units among them and no compensator. -/
theorem Lay.bal4 [Fintype R] [Fintype J₀] (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) (ga : Gads ctr sd) (hj : Nam Y F jv) (nbs : ∀ γ σ u, F.Nbr u (sd γ σ) → ∀ γ', ctr γ' ≠ u)
    (cm : ∀ γ c, Y.st (ctr γ) = .m c → ∃ x z, Y.base x = some c ∧ z < Y.Zb ∧ Y.bk x z = .sd γ) (hm : Marks F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)))
    {t Δ : ℕ} (hq : ∀ β, (univ.filter fun x => T.tq x ∧ Y.hf x = β).card = t) (hl : ∀ β, (univ.filter fun x => T.tl x ∧ Y.hf x = β).card = 3*t)
    (hd : ∀ x, T.tl x → (univ.filter fun v => F.Nbr (F.pk x 0) v ∧ ∃ c, Y.mn v c).card ≤ Δ) {Kh : ℕ} {gb : R → J₀ → Option (Fin Kh)} {fx : R → J₀ → Option ℤ}
    (hk1 : ∀ ρ i, ((∃ e, fx ρ i = some e) ∨ ∃ a, gb ρ i = some a) → ∃ v : F.P, Y.st v = .m ρ ∧ jv v = i ∧ T.k v ≠ 2)
    (hk2 : ∀ x ρ, T.tl x → Y.st (F.pk x 0) = .m ρ → (∃ e, fx ρ (jv (F.pk x 0)) = some e) ∨ ∃ a, gb ρ (jv (F.pk x 0)) = some a) :
    (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).tw.Bal4 gb fx (Δ+7) (6*t) := by
  have two : ∀ (P : X → Prop) {s : ℕ}, (∀ β, (univ.filter fun x => P x ∧ Y.hf x = β).card = s) → (univ.filter P).card = 2*s := fun P s h => by
    rw [← filter_card_add_filter_neg_card_eq_card (fun x => Y.hf x = true), filter_filter, filter_filter, two_mul]
    refine congrArg₂ _ ((congrArg _ (filter_congr fun x _ => by simp)).trans (h true)) ((congrArg _ (filter_congr fun x _ => by simp)).trans (h false))
  have va : ∀ (a : Fin 3), (a = 0 ∨ a = 1) → ∀ k β, (univ.filter fun o : (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).V a => T.k (Y.pw F jv o.1.1 o.1.2) = k ∧ Y.hf (Y.pw F jv o.1.1 o.1.2).1 = β).card =
      (univ.filter fun v : F.P => (∃ c, Y.st v = .m c) ∧ ((∃ γ, ctr γ = v) ↔ a = 1) ∧ T.k v = k ∧ Y.hf v.1 = β).card := fun a ha k β =>
    by have h := Lay.V_card (T := T) (sn := sn) (q := q) (hL := hL) (J₀ := J₀) ok hj cm a ha fun v => T.k v = k ∧ Y.hf v.1 = β; convert h
  have kc := fun ρ i => Lay.k_cla (T := T) (sn := sn) (q := q) (hL := hL) ok tk hj cm (ρ := ρ) (i := i)
  have le2 : ∀ v : F.P, T.k v ≤ 2 := fun v => Tlt.Wk.k_le _
  have c0 : ∀ β, (univ.filter fun o : (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).V 0 => T.k (Y.pw F jv o.1.1 o.1.2) ≠ 0 ∧ Y.hf (Y.pw F jv o.1.1 o.1.2).1 = β).card = 3*t := fun β => by
    have h := (va 0 (.inl rfl) 2 β).trans (cd (cnt_q tk β))
    rw [hq] at h; rw [← h]
    exact congrArg _ (filter_congr fun o _ => and_congr_left fun _ => by have h1 := (kc o.1.1 o.1.2).1 o.2; have h2 := le2 (Y.pw F jv o.1.1 o.1.2); omega)
  have c1 : ∀ β, (univ.filter fun o : (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).V 1 => T.k (Y.pw F jv o.1.1 o.1.2) ≠ 0 ∧ Y.hf (Y.pw F jv o.1.1 o.1.2).1 = β).card = 3*t := fun β => by
    have h := (va 1 (.inr rfl) 1 β).trans ((cd (cnt_l ok tk fun x => Y.hf x = β)).trans (cd (hl β)))
    rw [← h]
    exact congrArg _ (filter_congr fun o _ => and_congr_left fun _ => by have h1 := (kc o.1.1 o.1.2).2 o.2; have h2 := le2 (Y.pw F jv o.1.1 o.1.2); omega)
  have lc : ∀ {κ}, κ ≠ 0 → ∀ β, (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).tw.lc κ β = (if κ = kd β then 3*t else 0) + ((if κ = kd β then 3*t else 0) + 2*(if κ = kd (!β) then 3*t else 0)) := fun {κ} hκ β =>
    congrArg₂ (· + ·) (Eq.trans (by congr) (kd_cnt _ _ hκ β (c0 β))) (congrArg₂ (fun a b => a + 2*b) (Eq.trans (by congr) (kd_cnt _ _ hκ β (c1 β))) (Eq.trans (by congr) (kd_cnt _ _ hκ (!β) (c1 !β))))
  have hub : (univ.filter fun h : HLk gb fx => T.k (Y.pw F jv h.1.1 h.1.2) ≠ 0).card = 6*t := by
    have h5 : (univ.filter fun x => T.tl x ∧ True).card = 6*t := by simp only [and_true]; exact cd ((two _ hl).trans (by ring))
    have h6 : (univ.filter fun v : F.P => (∃ c, Y.st v = .m c) ∧ ((∃ γ, ctr γ = v) ↔ (1 : Fin 3) = 1) ∧ T.k v = 1 ∧ True).card = 6*t := cd ((cnt_l ok tk fun _ => True).trans (cd h5))
    rw [← h6]
    refine card_nbij (fun h => Y.pw F jv h.1.1 h.1.2) (fun h hh => ?_) (fun h _ h' _ e => ?_) fun v hv => ?_
    · obtain ⟨-, h1⟩ := mem_filter.1 hh
      obtain ⟨v, h2, h3, h4⟩ := hk1 _ _ h.2
      have h6 : Y.pw F jv h.1.1 h.1.2 = v := by rw [← h3]; exact pw_eq hj h2
      have h1 : T.k (Y.pw F jv h.1.1 h.1.2) ≠ 0 := h1
      rw [h6] at h1
      have h7 : T.k v = 1 := by have := le2 v; omega
      obtain ⟨h8, h9⟩ := tl_of tk h7
      obtain ⟨γ, h10⟩ := (tk.l1 _ h8).2.2.2
      show Y.pw F jv h.1.1 h.1.2 ∈ _
      rw [h6]; exact mem_filter.2 ⟨mem_univ _, ⟨_, h2⟩, ⟨fun _ => rfl, fun _ => ⟨γ, h10.trans h9.symm⟩⟩, h7, trivial⟩
    · obtain ⟨v, h2, h3, -⟩ := hk1 _ _ h.2
      obtain ⟨v', h2', h3', -⟩ := hk1 _ _ h'.2
      have e : Y.pw F jv h.1.1 h.1.2 = Y.pw F jv h'.1.1 h'.1.2 := e
      rw [← h3, ← h3', pw_eq hj h2, pw_eq hj h2'] at e
      subst e
      have h4 : (Sts.m h.1.1 : Sts R Γ Ix ((j : Fin mJ) × Fin (n j)) J) = .m h'.1.1 := h2.symm.trans h2'
      exact Subtype.ext (Prod.ext (by injection h4) (h3.symm.trans h3'))
    · obtain ⟨-, ⟨c, h1⟩, -, h2, -⟩ := mem_filter.1 (mem_coe.1 hv)
      obtain ⟨h3, h4⟩ := tl_of tk h2
      have h6 := hk2 v.1 c h3 (h4 ▸ h1)
      rw [← h4] at h6
      refine ⟨⟨(c, jv v), h6⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), pw_eq hj h1⟩
      show T.k (Y.pw F jv c (jv v)) ≠ 0
      rw [pw_eq hj h1, h2]; exact one_ne_zero
  have hub' : (univ.filter fun h : HLk gb fx => (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).tw.κ h.1.1 h.1.2 ≠ 0).card = 6*t := Eq.trans (congrArg _ (filter_congr fun _ _ => tw_ne)) hub
  have no : ∀ κ, κ ≠ 0 → κ ≠ 4 → κ ≠ 5 → ∀ ρ i, (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).tw.κ ρ i ≠ κ := fun κ h0 h4 h5 ρ i => by
    show (if T.k (Y.pw F jv ρ i) = 0 then 0 else kd (Y.hf (Y.pw F jv ρ i).1)) ≠ κ
    unfold kd; split_ifs <;> omega
  constructor
  · constructor
    · intro β; rw [lc (by decide), lc (by decide)]; cases β <;> simp [kd]
    · intro β; rw [lc (by decide), lc (by decide)]; cases β <;> simp [kd] <;> ring
    · rw [lc (by decide), lc (by decide), lc (by decide), lc (by decide)]; simp [kd]; omega
  · rw [hub', card_eq_zero.2 (filter_eq_empty_iff.2 fun e _ => no 2 (by decide) (by decide) (by decide) _ _), card_eq_zero.2 (filter_eq_empty_iff.2 fun e _ => no 1 (by decide) (by decide) (by decide) _ _)]
  · rw [hub']
    have E := fun {k : ℕ} (hk : k ≠ 0) => Lay.E_card (T := T) (sn := sn) (q := q) (hL := hL) (J₀ := J₀) ok tk hj nbs hm hk
    have e0 := cnt_e1' (Δ := Δ) ok tk ga cm fun x h => (Eq.le (by congr)).trans (hd x h)
    rw [two _ hl] at e0
    have e1 := (E one_ne_zero).le.trans ((Eq.le (by congr)).trans e0)
    have e2 := (E two_ne_zero).trans (cd (cnt_e2 tk))
    rw [two _ hq] at e2
    have e3 : (univ.filter fun e : (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).tw.Ed => (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).tw.κ e.1.1.1 e.1.2.1.1 ≠ 0).card ≤ 2*(3*t)*(Δ+4) + 6*(2*t) := by
      rw [← e2]
      refine le_trans (le_trans (card_le_card fun e he => ?_) (card_union_le _ _)) (Nat.add_le_add_right e1 _)
      have h1 : T.k (Y.pw F jv e.1.1.1 e.1.2.1.1) ≠ 0 := tw_ne.1 (mem_filter.1 he).2
      have h2 := le2 (Y.pw F jv e.1.1.1 e.1.2.1.1)
      rcases (show T.k (Y.pw F jv e.1.1.1 e.1.2.1.1) = 1 ∨ T.k (Y.pw F jv e.1.1.1 e.1.2.1.1) = 2 by omega) with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    calc _ ≤ 2*(3*t)*(Δ+4) + 6*(2*t) + 6*t := Nat.add_le_add_right e3 _
      _ = (Δ+7)*(6*t) := by ring
end LargeTrees.LongChains
