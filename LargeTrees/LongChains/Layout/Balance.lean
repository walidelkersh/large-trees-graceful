import LargeTrees.LongChains.Layout.TiltedRows

/-!
# Classes 3/4: balance of the row data of a layout

**`Lay.bal`**: if both halves have `t` tilted leaves and `t` tilt blocks, then `Bulk.Bal (2 t)`: a tilted leaf has 5 edges inside its row, a tilt block 6. `Lay.cla_eq`, `Lay.cla_some`: classes of the variables. `Lay.V_card`: variables are packets.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

variable {X R Γ Ix J E J₀ St : Type} {F : UF X} {q L : ℕ} {n : ℕ → ℕ} {mJ : ℕ} {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J}
variable [Fintype X] {T : Tlt X} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {jv : F.P → J₀} {sn : Ix → Bool → St} {hL : 0 < L} {B : Bun J E} {bv : (j : Fin mJ) × Fin (n j) → J → Option Bool → F.P} {rp : ℕ → X × ℕ} {m' : ℕ} {hu : Ix → X} {cr : Ix → R} {γ₀ : Γ} {kB : ℕ}

omit [Fintype X] in
theorem mrk_none {v : F.P} {ρ i} : (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl i, none) ↔ Y.st v = .m ρ ∧ jv v = i := by
  constructor
  · intro h
    rcases mk_inl h with ⟨h1, h2, -⟩ | ⟨_, _, _, _, h3⟩
    · exact ⟨h1, h2.symm⟩
    · cases h3
  · rintro ⟨h1, rfl⟩; exact mk_m h1

omit [Fintype X] in
theorem mrk_some (ok : Y.Ok F ctr sd) (hj : Nam Y F jv) (cm : ∀ γ c, Y.st (ctr γ) = .m c → ∃ x z, Y.base x = some c ∧ z < Y.Zb ∧ Y.bk x z = .sd γ) {v : F.P} (hv : Y.st v = .m ρ) :
    (∃ w τ, (Y.mrk ctr jv sn w : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl (jv v), some τ)) ↔ ∃ γ, ctr γ = v := by
  constructor
  · rintro ⟨w, τ, h⟩
    rcases mk_inl h with ⟨-, -, h3⟩ | ⟨γ, τ', h1, h2, -⟩
    · cases h3
    · exact ⟨γ, (hj _ _ _ hv (ok.side_of_st h1).2.1 h2).symm⟩
  · rintro ⟨γ, rfl⟩
    obtain ⟨x, z, h1, h2, h3⟩ := cm γ ρ hv
    obtain ⟨h4, -, -, h5⟩ := ok.side _ _ _ _ h1 h2 h3
    have h6 := ok.e1 γ
    refine ⟨sd γ true, true, mk_s ?_⟩
    rw [h5, Lay.st_pk (by split_ifs <;> omega)]; exact Lay.Ok.to_s h1 h2 h3 h6 true

omit [Fintype X] in
/-- Class of a variable. -/
theorem Lay.cla_eq (ok : Y.Ok F ctr sd) (hj : Nam Y F jv) (cm : ∀ γ c, Y.st (ctr γ) = .m c → ∃ x z, Y.base x = some c ∧ z < Y.Zb ∧ Y.bk x z = .sd γ) {v : F.P} {ρ : R} (hv : Y.st v = .m ρ) :
    ((Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).D ρ).cla (jv v) = if ∃ γ, ctr γ = v then some 1 else some 0 := by
  show (rowM F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (Y.dir T ctr jv sn q L) ρ).cla (jv v) = _
  unfold rowM
  dsimp only
  rw [if_pos ⟨v, mrk_none.2 ⟨hv, rfl⟩⟩]
  by_cases h : ∃ γ, ctr γ = v
  · rw [if_pos h, if_pos ((mrk_some ok hj cm hv).2 h)]
  · rw [if_neg h, if_neg fun h1 => h ((mrk_some ok hj cm hv).1 h1)]

theorem Lay.cla_some {i : J₀} {ρ : R} {a : Fin 3} (h : ((Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).D ρ).cla i = some a) : ∃ v : F.P, Y.st v = .m ρ ∧ jv v = i := by
  have h : (rowM F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (Y.dir T ctr jv sn q L) ρ).cla i = some a := h
  unfold rowM at h
  dsimp only at h
  by_cases h1 : ∃ v, (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl i, none)
  · obtain ⟨v, h2⟩ := h1; exact ⟨v, mrk_none.1 h2⟩
  · rw [if_neg h1] at h; cases h

/-- **Variables are packets.** -/
theorem Lay.V_card [Fintype R] [Fintype J₀] (ok : Y.Ok F ctr sd) (hj : Nam Y F jv) (cm : ∀ γ c, Y.st (ctr γ) = .m c → ∃ x z, Y.base x = some c ∧ z < Y.Zb ∧ Y.bk x z = .sd γ) (a : Fin 3) (ha : a = 0 ∨ a = 1) (Q : F.P → Prop) :
    (univ.filter fun o : (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).V a => Q (Y.pw F jv o.1.1 o.1.2)).card = (univ.filter fun v : F.P => (∃ c, Y.st v = .m c) ∧ ((∃ γ, ctr γ = v) ↔ a = 1) ∧ Q v).card := by
  have key : ∀ {v : F.P} {ρ : R}, Y.st v = .m ρ → (((Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).D ρ).cla (jv v) = some a ↔ ((∃ γ, ctr γ = v) ↔ a = 1)) := fun {v ρ} hv => by
    rw [Lay.cla_eq ok hj cm hv]
    by_cases h : ∃ γ, ctr γ = v
    · rw [if_pos h]
      exact ⟨fun h1 => ⟨fun _ => (Option.some.inj h1).symm, fun _ => h⟩, fun h1 => by rw [h1.1 h]⟩
    · rw [if_neg h]
      exact ⟨fun h1 => ⟨fun h2 => absurd h2 h, fun h2 => absurd ((Option.some.inj h1).trans h2) (by decide)⟩, fun h1 => by rcases ha with rfl | rfl; exacts [rfl, absurd (h1.2 rfl) h]⟩
  refine card_nbij (fun o => Y.pw F jv o.1.1 o.1.2) (fun o ho => ?_) (fun o ho o' ho' h => ?_) fun v hv => ?_
  · obtain ⟨⟨ρ, i⟩, h⟩ := o
    obtain ⟨v, h1, rfl⟩ := Lay.cla_some h
    have h2 := (mem_filter.1 ho).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    show (∃ c, Y.st (Y.pw F jv ρ (jv v)) = .m c) ∧ ((∃ γ, ctr γ = Y.pw F jv ρ (jv v)) ↔ a = 1) ∧ Q (Y.pw F jv ρ (jv v))
    refine ⟨?_, ?_, h2⟩ <;> rw [pw_eq hj h1]
    exacts [⟨ρ, h1⟩, (key h1).1 h]
  · obtain ⟨⟨ρ, i⟩, h1⟩ := o
    obtain ⟨⟨ρ', i'⟩, h1'⟩ := o'
    obtain ⟨v, h2, rfl⟩ := Lay.cla_some h1
    obtain ⟨v', h2', rfl⟩ := Lay.cla_some h1'
    have h : Y.pw F jv ρ (jv v) = Y.pw F jv ρ' (jv v') := h
    rw [pw_eq hj h2, pw_eq hj h2'] at h
    subst h
    rw [h2] at h2'; cases h2'; rfl
  · obtain ⟨-, ⟨c, h1⟩, h2, h3⟩ := mem_filter.1 (mem_coe.1 hv)
    refine ⟨⟨(c, jv v), (key h1).2 h2⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), pw_eq hj h1⟩
    show Q (Y.pw F jv c (jv v)); rwa [pw_eq hj h1]

/-- Packet of the variable of a packet. -/
def Lay.vp (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J) (ctr : Γ → F.P) (v : F.P) : F.P := match Y.st v with
  | .s γ _ _ => ctr γ
  | _ => v

/-- Main packets and sides. -/
def Lay.mn (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J) (v : F.P) (c : R) : Prop := Y.st v = .m c ∨ ∃ γ σ, Y.st v = .s γ σ c

omit [Fintype X] in
theorem mn_mk {v : F.P} {c} (h : Y.mn v c) : ∃ i σ, (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl i, σ) := by
  rcases h with h | ⟨γ, σ, h⟩
  exacts [⟨_, _, mk_m h⟩, ⟨_, _, mk_s h⟩]
omit [Fintype X] in
theorem mk_mn {v : F.P} {c i σ} (h : (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl i, σ)) : Y.mn v c := by
  rcases mk_inl h with ⟨h1, -⟩ | ⟨γ, τ, h1, -⟩
  exacts [.inl h1, .inr ⟨γ, τ, h1⟩]
omit [Fintype X] in
theorem vp_eq (ok : Y.Ok F ctr sd) (hj : Nam Y F jv) {v : F.P} {c i σ} (h : (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl i, σ)) : Y.pw F jv c i = Y.vp ctr v := by
  unfold Lay.vp
  rcases mk_inl h with ⟨h1, rfl, -⟩ | ⟨γ, τ, h1, rfl, -⟩ <;> rw [h1]
  exacts [pw_eq hj h1, pw_eq hj (ok.side_of_st h1).2.1]

/-- **Edges with a tilted first end** are pairs of a packet with this tilt and a neighbour. -/
theorem Lay.E_card [Fintype R] [Fintype J₀] (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) (hj : Nam Y F jv) (nbs : ∀ γ σ u, F.Nbr u (sd γ σ) → ∀ γ', ctr γ' ≠ u)
    (hm : Marks F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool))) {k : ℕ} (hk : k ≠ 0) :
    (univ.filter fun e : (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).Ed => T.k (Y.pw F jv e.1.1.1 e.1.2.1.1) = k).card = (univ.filter fun p : F.P × F.P => F.Nbr p.1 p.2 ∧ (∃ c, Y.mn p.1 c ∧ Y.mn p.2 c) ∧ T.k (Y.vp ctr p.1) = k).card := by
  have nb : ∀ {l : F.Lk} {u v : F.P}, Jn F.la F.lb l u v → F.Nbr u v := fun h => by rcases UF.jn_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩; exacts [.inl h, .inr h]
  have pe : ∀ {ρ : R} {i σ} {v : F.P}, (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, i, σ) → pvM (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) ρ i σ = v := fun h => pvM_eq hm h
  refine card_nbij (fun e => (pvM (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) e.1.1.1 (.inl e.1.2.1.1) e.1.2.1.2, pvM (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) e.1.1.1 (.inl e.1.2.2.1) e.1.2.2.2)) (fun e he => ?_) (fun e he e' he' h => ?_) fun p hp => ?_
  · obtain ⟨⟨⟨ρ, p⟩, x⟩, h⟩ := e
    obtain ⟨rfl, ⟨l, u, v, h1, h2, h3⟩, -⟩ := rowM_ed (show (rowM F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (Y.dir T ctr jv sn q L) ρ).ed p = some x from h)
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    show F.Nbr (pvM _ ρ (.inl x.1.1) x.1.2) (pvM _ ρ (.inl x.2.1) x.2.2) ∧ (∃ c, Y.mn (pvM _ ρ (.inl x.1.1) x.1.2) c ∧ Y.mn (pvM _ ρ (.inl x.2.1) x.2.2) c) ∧ T.k (Y.vp ctr (pvM _ ρ (.inl x.1.1) x.1.2)) = k
    rw [pe h2, pe h3]
    exact ⟨nb h1, ⟨ρ, mk_mn h2, mk_mn h3⟩, by rw [← vp_eq ok hj h2]; exact (mem_filter.1 he).2⟩
  · obtain ⟨⟨⟨ρ, p⟩, x⟩, h1⟩ := e
    obtain ⟨⟨⟨ρ', p'⟩, x'⟩, h1'⟩ := e'
    obtain ⟨rfl, ⟨l, u, v, -, h2, h3⟩, -⟩ := rowM_ed (show (rowM F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (Y.dir T ctr jv sn q L) ρ).ed p = some x from h1)
    obtain ⟨rfl, ⟨l', u', v', -, h2', h3'⟩, -⟩ := rowM_ed (show (rowM F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (Y.dir T ctr jv sn q L) ρ').ed p' = some x' from h1')
    have h4 : pvM (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) ρ (.inl x.1.1) x.1.2 = pvM _ ρ' (.inl x'.1.1) x'.1.2 := congrArg Prod.fst h
    have h5 : pvM (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) ρ (.inl x.2.1) x.2.2 = pvM _ ρ' (.inl x'.2.1) x'.2.2 := congrArg Prod.snd h
    rw [pe h2, pe h2'] at h4
    rw [pe h3, pe h3'] at h5
    subst h4; subst h5
    have h6 := Option.some.inj (h2.symm.trans h2'); have h7 := Option.some.inj (h3.symm.trans h3')
    obtain ⟨⟨i, σ⟩, ⟨j, τ⟩⟩ := x
    obtain ⟨⟨i', σ'⟩, ⟨j', τ'⟩⟩ := x'
    cases h6; cases h7; rfl
  · obtain ⟨-, h1, ⟨c, h2, h3⟩, h4⟩ := mem_filter.1 (mem_coe.1 hp)
    obtain ⟨u, v⟩ := p
    obtain ⟨i, σ, h5⟩ := mn_mk (ctr := ctr) (jv := jv) (sn := sn) (q := q) (L := L) h2
    obtain ⟨j, τ, h6⟩ := mn_mk (ctr := ctr) (jv := jv) (sn := sn) (q := q) (L := L) h3
    have h7 : T.k (Y.pw F jv c i) = k := by rw [vp_eq ok hj h5]; exact h4
    have h8 : T.k (Y.pw F jv c j) = 0 := by
      rcases h1 with h1 | h1
      · exact (lk_var ok tk hj nbs h1 h5 h6).2.2.2.resolve_left (by omega)
      · exact (lk_var ok tk hj nbs h1 h6 h5).2.2.2.resolve_right (by omega)
    have h9 : ∃ l, Jn F.la F.lb l u v := by
      rcases h1 with h1 | h1 <;> obtain ⟨l, a1, a2⟩ := UF.lk_of h1
      exacts [⟨l, .inl ⟨a1, a2⟩⟩, ⟨l, .inr ⟨a1, a2⟩⟩]
    obtain ⟨l, h9⟩ := h9
    refine ⟨⟨((c, ((i, σ), (j, τ))), ((i, σ), (j, τ))), if_pos ⟨⟨l, u, v, h9, h5, h6⟩, h8, .inl (by show T.k (Y.pw F jv c i) ≠ 0; omega)⟩⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h7⟩), ?_⟩
    show (pvM _ c (.inl i) σ, pvM _ c (.inl j) τ) = (u, v)
    rw [pe h5, pe h6]

/-! ### Counts of tilted packets and their neighbours -/

/-- Next or previous packet of the unit. -/
def UF.nx (F : UF X) (v : F.P) (d : Bool) : F.P := F.pk v.1 (if d then v.2.1 + 1 else v.2.1 - 1)

omit [Fintype X] in
theorem nx_nbr {x : X} {k : ℕ} (h0 : 0 < k) (h1 : k + 1 < F.len x) (v : F.P) : F.Nbr (F.pk x k) v ↔ ∃ d, F.nx (F.pk x k) d = v := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
  have e1 : F.nx (F.pk x (k+1)) true = F.pk x (k+1+1) := by show F.pk x ((F.pk x (k+1)).2.1 + 1) = _; rw [UF.pk_snd (by omega)]
  have e2 : F.nx (F.pk x (k+1)) false = F.pk x k := by show F.pk x ((F.pk x (k+1)).2.1 - 1) = _; rw [UF.pk_snd (by omega), Nat.add_sub_cancel]
  constructor
  · rintro (h | h)
    · exact ⟨true, by rw [e1, (UF.par_in h1).1 h]⟩
    · exact ⟨false, by rw [e2, (UF.par_mid (by omega)).1 h]⟩
  · rintro ⟨d, rfl⟩
    cases d
    · rw [e2]; exact .inr ((UF.par_mid (by omega)).2 rfl)
    · rw [e1]; exact .inl ((UF.par_in h1).2 rfl)

omit [Fintype X] in
theorem nx_inj {x : X} {k : ℕ} (h0 : 0 < k) (h1 : k + 1 < F.len x) {d d' : Bool} (h : F.nx (F.pk x k) d = F.nx (F.pk x k) d') : d = d' := by
  have h := (UF.pk_inj (F := F) (by show (if d then _ else _) < F.len x; rw [UF.pk_snd (by omega)]; split_ifs <;> omega) (by show (if d' then _ else _) < F.len x; rw [UF.pk_snd (by omega)]; split_ifs <;> omega) h).2
  rw [UF.pk_snd (by omega)] at h
  cases d <;> cases d' <;> simp at h ⊢; omega

omit [Fintype X] in
/-- Neighbours of the side of a main gadget. -/
theorem side_nx (ok : Y.Ok F ctr sd) (cm : ∀ γ c, Y.st (ctr γ) = .m c → ∃ x z, Y.base x = some c ∧ z < Y.Zb ∧ Y.bk x z = .sd γ) {γ : Γ} {c : R} (h : Y.st (ctr γ) = .m c) (σ : Bool) :
    Y.st (sd γ σ) = .s γ σ c ∧ (∃ x k, 0 < k ∧ k + 1 < F.len x ∧ sd γ σ = F.pk x k) ∧ ∀ d, Y.st (F.nx (sd γ σ) d) = .m c := by
  obtain ⟨x, z, h1, h2, h3⟩ := cm γ c h
  obtain ⟨h4, -, -, h5⟩ := ok.side _ _ _ _ h1 h2 h3
  have h6 := ok.e1 γ
  have h7 : 8*z+(1+Y.ep γ+if σ then 4 else 0) + 1 < F.len x := by split_ifs <;> omega
  refine ⟨by rw [h5, Lay.st_pk (by omega)]; exact Lay.Ok.to_s h1 h2 h3 h6 σ, ⟨x, _, by omega, h7, h5 σ⟩, fun d => ?_⟩
  have pl : ∀ p, p < 8 → p ≠ 1 + Y.ep γ → p ≠ 5 + Y.ep γ → Y.sa x (8*z+p) = .m c := fun p p1 p2 p3 => by
    rw [Lay.sa_blk h1 (by omega), show (8*z+p)/8 = z by omega, show (8*z+p)%8 = p by omega, h3]; exact (if_neg p2).trans (if_neg p3)
  unfold UF.nx
  rw [h5]
  show Y.st (F.pk x (if d then (F.pk x _).2.1 + 1 else (F.pk x _).2.1 - 1)) = _
  rw [UF.pk_snd (by omega), Lay.st_pk (by split_ifs at * <;> omega)]
  cases d <;> cases σ <;> simp only [if_true, if_false, Bool.false_eq_true] <;> simp only [if_true, if_false, Bool.false_eq_true] at h7
  · rw [show 8*z+(1+Y.ep γ+0)-1 = 8*z+Y.ep γ by omega]; exact pl _ (by omega) (by omega) (by omega)
  · rw [show 8*z+(1+Y.ep γ+4)-1 = 8*z+(4+Y.ep γ) by omega]; exact pl _ (by omega) (by omega) (by omega)
  · rw [show 8*z+(1+Y.ep γ+0)+1 = 8*z+(2+Y.ep γ) by omega]; exact pl _ (by omega) (by omega) (by omega)
  · rw [show 8*z+(1+Y.ep γ+4)+1 = 8*z+(6+Y.ep γ) by omega]; exact pl _ (by omega) (by omega) (by omega)

omit [Fintype X] in
/-- Packets of a tilt block are plain. -/
theorem tq_st (tk : T.Wk Y F ctr sd) {x : X} (h : T.tq x) {p : ℕ} (hp : p < 8) : ∃ c, Y.base x = some c ∧ 8*T.zt+p + 1 < F.len x ∧ Y.st (F.pk x (8*T.zt+p)) = .m c := by
  obtain ⟨h1, h2, h3⟩ := tk.q1 x h
  obtain ⟨c, h4⟩ := Option.ne_none_iff_exists'.1 h2
  have h5 := tk.z1
  refine ⟨c, h4, by omega, ?_⟩
  rw [Lay.st_pk (by omega), Lay.sa_blk h4 (by omega), show (8*T.zt+p)/8 = T.zt by omega, h3]; rfl

omit [Fintype X] in
theorem tq_k (tk : T.Wk Y F ctr sd) {x : X} (h : T.tq x) (j : Fin 3) : T.k (F.pk x (8*T.zt+(2*j.1+1))) = 2 := by
  have h1 := tk.q1 x h
  have h5 := tk.z1
  have e := UF.pk_snd (F := F) (x := x) (k := 8*T.zt+(2*j.1+1)) (by omega)
  unfold Tlt.k
  rw [if_neg (show ¬ T.tl (F.pk x (8*T.zt+(2*j.1+1))).1 from fun h' => tk.not_both h' h), if_pos ⟨h, by rw [e]; omega⟩]

omit [Fintype X] in
theorem tq_of {v : F.P} (h : T.k v = 2) : T.tq v.1 ∧ ∃ j : Fin 3, v = F.pk v.1 (8*T.zt+(2*j.1+1)) := by
  obtain ⟨h1, h2⟩ := Tlt.Wk.k_two h
  refine ⟨h1, ⟨(v.2.1-8*T.zt-1)/2, by omega⟩, ?_⟩
  rw [show 8*T.zt+(2*((v.2.1-8*T.zt-1)/2)+1) = v.2.1 by omega, UF.pk_self]

omit [Fintype X] in
theorem tl_st (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) {x : X} (h : T.tl x) : ∃ c, Y.st (F.pk x 0) = .m c ∧ T.k (F.pk x 0) = 1 := by
  obtain ⟨h1, h2, -⟩ := tk.l1 x h
  obtain ⟨c, h4⟩ := Option.ne_none_iff_exists'.1 h2
  exact ⟨c, by rw [Lay.st_pk (F.pos x)]; exact ok.first h4, if_pos h⟩
omit [Fintype X] in
theorem tl_of (tk : T.Wk Y F ctr sd) {v : F.P} (h : T.k v = 1) : T.tl v.1 ∧ v = F.pk v.1 0 := by
  have h1 := Tlt.Wk.k_one h
  exact ⟨h1, by conv_lhs => rw [← UF.pk_self v, show v.2.1 = 0 by have := v.2.2; have := (tk.l1 _ h1).1; omega]⟩

theorem cnt_q (tk : T.Wk Y F ctr sd) (β : Bool) :
    (univ.filter fun v : F.P => (∃ c, Y.st v = .m c) ∧ ((∃ γ, ctr γ = v) ↔ (0 : Fin 3) = 1) ∧ T.k v = 2 ∧ Y.hf v.1 = β).card = 3 * (univ.filter fun x => T.tq x ∧ Y.hf x = β).card := by
  have e : 3 * (univ.filter fun x => T.tq x ∧ Y.hf x = β).card = ((univ.filter fun x => T.tq x ∧ Y.hf x = β) ×ˢ (univ : Finset (Fin 3))).card := by rw [card_product, mul_comm, card_univ, Fintype.card_fin]
  rw [e]
  symm
  refine card_nbij (fun p => F.pk p.1 (8*T.zt+(2*p.2.1+1))) (fun p hp => ?_) (fun p hp p' hp' h => ?_) fun v hv => ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_product.1 hp).1
    obtain ⟨c, -, -, h3⟩ := tq_st tk h1 (p := 2*p.2.1+1) (by omega)
    refine mem_filter.2 ⟨mem_univ _, ⟨c, h3⟩, ⟨fun ⟨γ, h4⟩ => absurd h4 (tk.q2 _ h1 γ _ (by omega) (by omega)), fun h4 => absurd h4 (by decide)⟩, tq_k tk h1 p.2, h2⟩
  · obtain ⟨-, h1, -⟩ := mem_filter.1 (mem_product.1 (mem_coe.1 hp)).1
    obtain ⟨-, h1', -⟩ := mem_filter.1 (mem_product.1 (mem_coe.1 hp')).1
    obtain ⟨-, -, h2, -⟩ := tq_st tk h1 (p := 2*p.2.1+1) (by omega)
    obtain ⟨-, -, h2', -⟩ := tq_st tk h1' (p := 2*p'.2.1+1) (by omega)
    obtain ⟨h3, h4⟩ := UF.pk_inj (F := F) (by omega) (by omega) h
    exact Prod.ext h3 (Fin.ext (by omega))
  · obtain ⟨-, -, -, h1, h2⟩ := mem_filter.1 (mem_coe.1 hv)
    obtain ⟨h3, j, h4⟩ := tq_of h1
    exact ⟨(v.1, j), mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h3, h2⟩, mem_univ _⟩), h4.symm⟩

theorem cnt_l (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) (Q : X → Prop) :
    (univ.filter fun v : F.P => (∃ c, Y.st v = .m c) ∧ ((∃ γ, ctr γ = v) ↔ (1 : Fin 3) = 1) ∧ T.k v = 1 ∧ Q v.1).card = (univ.filter fun x => T.tl x ∧ Q x).card := by
  symm
  refine card_nbij (fun x => F.pk x 0) (fun x hx => ?_) (fun x _ x' _ h => (UF.pk_inj (F.pos x) (F.pos x') h).1) fun v hv => ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    obtain ⟨c, h3, h4⟩ := tl_st ok tk h1
    exact mem_filter.2 ⟨mem_univ _, ⟨c, h3⟩, ⟨fun _ => rfl, fun _ => (tk.l1 x h1).2.2.2⟩, h4, h2⟩
  · obtain ⟨-, -, -, h1, h2⟩ := mem_filter.1 (mem_coe.1 hv)
    obtain ⟨h3, h4⟩ := tl_of tk h1
    exact ⟨v.1, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h3, h2⟩), h4.symm⟩

omit [Fintype X] in
theorem vp_m {v : F.P} {c} (h : Y.st v = .m c) : Y.vp ctr v = v := by unfold Lay.vp; rw [h]
omit [Fintype X] in
theorem vp_s {v : F.P} {γ σ c} (h : Y.st v = .s γ σ c) : Y.vp ctr v = ctr γ := by unfold Lay.vp; rw [h]

theorem cnt_e2 (tk : T.Wk Y F ctr sd) :
    (univ.filter fun p : F.P × F.P => F.Nbr p.1 p.2 ∧ (∃ c, Y.mn p.1 c ∧ Y.mn p.2 c) ∧ T.k (Y.vp ctr p.1) = 2).card = 6 * (univ.filter fun x => T.tq x).card := by
  rw [mul_comm, ← show Fintype.card (Fin 3 × Bool) = 6 by simp, ← card_univ (α := Fin 3 × Bool), ← card_product]
  symm
  have hz := tk.z1
  refine card_nbij (fun p => (F.pk p.1 (8*T.zt+(2*p.2.1.1+1)), F.nx (F.pk p.1 (8*T.zt+(2*p.2.1.1+1))) p.2.2)) (fun p hp => ?_) (fun p hp p' hp' h => ?_) fun v hv => ?_
  · obtain ⟨x, j, d⟩ := p
    have h1 : T.tq x := (mem_filter.1 (mem_product.1 hp).1).2
    obtain ⟨c, h2, h3, h4⟩ := tq_st tk h1 (p := 2*j.1+1) (by omega)
    have h5 : Y.st (F.nx (F.pk x (8*T.zt+(2*j.1+1))) d) = .m c := by
      show Y.st (F.pk x (if d then (F.pk x (8*T.zt+(2*j.1+1))).2.1 + 1 else (F.pk x (8*T.zt+(2*j.1+1))).2.1 - 1)) = _
      rw [UF.pk_snd (by omega)]
      cases d
      · obtain ⟨c', h6, -, h7⟩ := tq_st tk h1 (p := 2*j.1) (by omega)
        rw [h2] at h6; cases h6; exact h7
      · obtain ⟨c', h6, -, h7⟩ := tq_st tk h1 (p := 2*j.1+2) (by omega)
        rw [h2] at h6; cases h6; exact h7
    refine mem_filter.2 ⟨mem_univ _, (nx_nbr (by omega) h3 _).2 ⟨d, rfl⟩, ⟨c, .inl h4, .inl h5⟩, ?_⟩
    show T.k (Y.vp ctr (F.pk x (8*T.zt+(2*j.1+1)))) = 2
    rw [vp_m h4]; exact tq_k tk h1 j
  · obtain ⟨x, j, d⟩ := p
    obtain ⟨x', j', d'⟩ := p'
    have h1 : T.tq x := (mem_filter.1 (mem_product.1 (mem_coe.1 hp)).1).2
    have h1' : T.tq x' := (mem_filter.1 (mem_product.1 (mem_coe.1 hp')).1).2
    obtain ⟨-, -, h3, -⟩ := tq_st tk h1 (p := 2*j.1+1) (by omega)
    obtain ⟨-, -, h3', -⟩ := tq_st tk h1' (p := 2*j'.1+1) (by omega)
    have h0 : F.pk x (8*T.zt+(2*j.1+1)) = F.pk x' (8*T.zt+(2*j'.1+1)) := congrArg Prod.fst h
    obtain ⟨h4, h5⟩ := UF.pk_inj (F := F) (by omega) (by omega) h0
    subst h4
    obtain rfl : j = j' := Fin.ext (by omega)
    have h6 := nx_inj (F := F) (by omega) h3 (congrArg Prod.snd h)
    subst h6; rfl
  · obtain ⟨u, v⟩ := v
    obtain ⟨-, h1, ⟨c, h2, -⟩, h3⟩ := mem_filter.1 (mem_coe.1 hv)
    have h3 : T.k (Y.vp ctr u) = 2 := h3
    have h2 : Y.mn u c := h2
    rcases h2 with h2 | ⟨γ, σ, h2⟩
    · rw [vp_m h2] at h3
      obtain ⟨h4, j, h5⟩ := tq_of h3
      obtain ⟨-, -, h6, -⟩ := tq_st tk h4 (p := 2*j.1+1) (by omega)
      have h1 : F.Nbr u v := h1
      rw [h5] at h1
      obtain ⟨d, h7⟩ := (nx_nbr (F := F) (by omega) h6 v).1 h1
      refine ⟨(u.1, j, d), mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h4⟩, mem_univ _⟩), ?_⟩
      show (F.pk u.1 (8*T.zt+(2*j.1+1)), F.nx (F.pk u.1 (8*T.zt+(2*j.1+1))) d) = (u, v)
      rw [h7, ← h5]
    · rw [vp_s h2] at h3
      obtain ⟨h4, j, h5⟩ := tq_of h3
      exact absurd h5 (tk.q2 _ h4 γ _ (by omega) (by omega))

theorem cnt_e1 (ok : Y.Ok F ctr sd) (tk : T.Ok Y F ctr sd) (ga : Gads ctr sd) (cm : ∀ γ c, Y.st (ctr γ) = .m c → ∃ x z, Y.base x = some c ∧ z < Y.Zb ∧ Y.bk x z = .sd γ) :
    (univ.filter fun p : F.P × F.P => F.Nbr p.1 p.2 ∧ (∃ c, Y.mn p.1 c ∧ Y.mn p.2 c) ∧ T.k (Y.vp ctr p.1) = 1).card = 5 * (univ.filter fun x => T.tl x).card := by
  have data : ∀ x : {x // T.tl x}, ∃ γ y c, ctr γ = F.pk x.1 0 ∧ F.up x.1 = some (.inr y) ∧ Y.st (F.pk x.1 0) = .m c ∧ T.k (F.pk x.1 0) = 1 ∧ Y.st (F.lst y) = .m c := by
    rintro ⟨x, h⟩
    obtain ⟨-, h2, -, γ, h5⟩ := tk.l1 x h
    obtain ⟨⟨y, h3, h4⟩, -⟩ := tk.l2 x h
    obtain ⟨c, h6, h7⟩ := tl_st ok tk.toWk h
    obtain ⟨c', h8⟩ := Option.ne_none_iff_exists'.1 h4
    obtain ⟨rfl, -⟩ := ok.lnk _ _ _ _ h3 (ok.base_m h6) h8
    exact ⟨γ, y, c, h5, h3, h6, h7, by unfold UF.lst; rw [Lay.st_pk (UF.lst_lt y)]; exact ok.last h8⟩
  choose g y c h1 h2 h3 h4 h5 using data
  have h6 : ∀ x, Y.st (ctr (g x)) = .m (c x) := fun x => by rw [h1]; exact h3 x
  have e : 5 * (univ.filter fun x => T.tl x).card = (univ : Finset ({x // T.tl x} × Option (Bool × Bool))).card := by
    rw [card_univ, Fintype.card_prod, Fintype.card_subtype, mul_comm]; simp
  rw [e]
  symm
  refine card_nbij (fun p => p.2.elim (F.pk p.1.1 0, F.lst (y p.1)) fun d => (sd (g p.1) d.1, F.nx (sd (g p.1) d.1) d.2)) (fun p _ => ?_) (fun p _ p' _ h => ?_) fun v hv => ?_
  · obtain ⟨x, _ | ⟨σ, d⟩⟩ := p
    · refine mem_filter.2 ⟨mem_univ _, .inr (.inr ⟨y x, x.1, h2 x, rfl, rfl⟩), ⟨c x, .inl (h3 x), .inl (h5 x)⟩, ?_⟩
      show T.k (Y.vp ctr (F.pk x.1 0)) = 1
      rw [vp_m (h3 x)]; exact h4 x
    · obtain ⟨s1, ⟨x', k, k0, k1, e1⟩, s3⟩ := side_nx ok cm (h6 x) σ
      refine mem_filter.2 ⟨mem_univ _, ?_, ⟨c x, .inr ⟨_, _, s1⟩, .inl (s3 d)⟩, ?_⟩
      · show F.Nbr (sd (g x) σ) (F.nx (sd (g x) σ) d)
        rw [e1]; exact (nx_nbr k0 k1 _).2 ⟨d, rfl⟩
      · show T.k (Y.vp ctr (sd (g x) σ)) = 1
        rw [vp_s s1, h1]; exact h4 x
  · obtain ⟨x, o⟩ := p
    obtain ⟨x', o'⟩ := p'
    rcases o with _ | ⟨σ, d⟩ <;> rcases o' with _ | ⟨σ', d'⟩
    · have h : F.pk x.1 0 = F.pk x'.1 0 := congrArg Prod.fst h
      rw [Subtype.ext (UF.pk_inj (F.pos _) (F.pos _) h).1]
    · have h : F.pk x.1 0 = sd (g x') σ' := congrArg Prod.fst h
      exact absurd ((h1 x).trans h) (ga.cs _ _ _)
    · have h : sd (g x) σ = F.pk x'.1 0 := congrArg Prod.fst h
      exact absurd ((h1 x').trans h.symm) (ga.cs _ _ _)
    · have h7 : sd (g x) σ = sd (g x') σ' := congrArg Prod.fst h
      have h8 : F.nx (sd (g x) σ) d = F.nx (sd (g x') σ') d' := congrArg Prod.snd h
      obtain ⟨h9, rfl⟩ := ga.sinj _ _ _ _ h7
      obtain rfl : x = x' := Subtype.ext (UF.pk_inj (F.pos _) (F.pos _) ((h1 x).symm.trans (h9 ▸ h1 x'))).1
      obtain ⟨-, ⟨x₁, k, k0, k1, e1⟩, -⟩ := side_nx ok cm (h6 x) σ
      rw [e1] at h8
      rw [nx_inj k0 k1 h8]
  · obtain ⟨u, v⟩ := v
    obtain ⟨-, a1, ⟨c', a2, -⟩, a3⟩ := mem_filter.1 (mem_coe.1 hv)
    have a1 : F.Nbr u v := a1
    have a2 : Y.mn u c' := a2
    have a3 : T.k (Y.vp ctr u) = 1 := a3
    rcases a2 with a2 | ⟨γ, σ, a2⟩
    · rw [vp_m a2] at a3
      obtain ⟨a4, a5⟩ := tl_of tk.toWk a3
      have b1 := (tk.l1 _ a4).1
      have b2 := (tk.l2 _ a4).2
      refine ⟨(⟨u.1, a4⟩, none), mem_coe.2 (mem_univ _), ?_⟩
      show (F.pk u.1 0, F.lst (y ⟨u.1, a4⟩)) = (u, v)
      rw [← a5]
      congr 1
      rcases a1 with a1 | a1
      · have a6 : u = F.lst u.1 := a5.trans (congrArg (F.pk u.1) (show 0 = F.len u.1 - 1 by omega))
        rw [a6] at a1
        obtain ⟨y', a7, -⟩ := UF.par_lst.1 a1
        exact absurd a7 (b2 y')
      · refine UF.par_uniq (F := F) (v := u) ?_ a1
        exact .inr ⟨_, u.1, h2 ⟨u.1, a4⟩, rfl, a5⟩
    · rw [vp_s a2] at a3
      obtain ⟨a4, a5⟩ := tl_of tk.toWk a3
      have a6 : γ = g ⟨(ctr γ).1, a4⟩ := ga.inj (a5.trans (h1 ⟨(ctr γ).1, a4⟩).symm)
      have a7 := (ok.side_of_st a2).1
      obtain ⟨-, ⟨x₁, k, k0, k1, e1⟩, -⟩ := side_nx ok cm (h6 ⟨(ctr γ).1, a4⟩) σ
      rw [← a6] at e1
      rw [a7, e1] at a1
      obtain ⟨d, a8⟩ := (nx_nbr k0 k1 v).1 a1
      refine ⟨(⟨(ctr γ).1, a4⟩, some (σ, d)), mem_coe.2 (mem_univ _), ?_⟩
      show (sd (g ⟨(ctr γ).1, a4⟩) σ, F.nx (sd (g ⟨(ctr γ).1, a4⟩) σ) d) = (u, v)
      rw [← a6, e1, a8, a7, e1]

/-- Cardinality of a filter does not depend on the decision procedure. -/
theorem cd {α : Type} [Fintype α] {p : α → Prop} {i j : DecidablePred p} {n : ℕ} (h : (@Finset.filter α p i univ).card = n) : (@Finset.filter α p j univ).card = n := by convert h

/-- **The row data are balanced.** -/
theorem Lay.bal [Fintype R] [Fintype J₀] (ok : Y.Ok F ctr sd) (tk : T.Ok Y F ctr sd) (ga : Gads ctr sd) (hj : Nam Y F jv) (nbs : ∀ γ σ u, F.Nbr u (sd γ σ) → ∀ γ', ctr γ' ≠ u)
    (cm : ∀ γ c, Y.st (ctr γ) = .m c → ∃ x z, Y.base x = some c ∧ z < Y.Zb ∧ Y.bk x z = .sd γ) (hm : Marks F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)))
    {t : ℕ} (hq : ∀ β, (univ.filter fun x => T.tq x ∧ Y.hf x = β).card = t) (hl : ∀ β, (univ.filter fun x => T.tl x ∧ Y.hf x = β).card = t) : (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).Bal (2*t) := by
  have two : ∀ P : X → Prop, (∀ β, (univ.filter fun x => P x ∧ Y.hf x = β).card = t) → (univ.filter P).card = 2*t := fun P h => by
    rw [← filter_card_add_filter_neg_card_eq_card (fun x => Y.hf x = true), filter_filter, filter_filter, two_mul]
    refine congrArg₂ _ ((congrArg _ (filter_congr fun x _ => by simp)).trans (h true)) ((congrArg _ (filter_congr fun x _ => by simp)).trans (h false))
  have va : ∀ (a : Fin 3), (a = 0 ∨ a = 1) → ∀ k β, (univ.filter fun o : (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).V a => T.k (Y.pw F jv o.1.1 o.1.2) = k ∧ Y.hf (Y.pw F jv o.1.1 o.1.2).1 = β).card =
      (univ.filter fun v : F.P => (∃ c, Y.st v = .m c) ∧ ((∃ γ, ctr γ = v) ↔ a = 1) ∧ T.k v = k ∧ Y.hf v.1 = β).card := fun a ha k β =>
    by have h := Lay.V_card (T := T) (sn := sn) (q := q) (hL := hL) (J₀ := J₀) ok hj cm a ha fun v => T.k v = k ∧ Y.hf v.1 = β; convert h
  have cs : ∀ {ρ : R} {i : J₀} {a : Fin 3}, ((Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).D ρ).cla i = some a → ∃ v : F.P, Y.pw F jv ρ i = v ∧ ((∃ γ, ctr γ = v) ↔ a = 1) := fun {ρ i a} h => by
    obtain ⟨v, h1, rfl⟩ := Lay.cla_some h
    refine ⟨v, pw_eq hj h1, ?_⟩
    rw [Lay.cla_eq ok hj cm h1] at h
    by_cases h2 : ∃ γ, ctr γ = v
    · rw [if_pos h2] at h; exact ⟨fun _ => (Option.some.inj h).symm, fun _ => h2⟩
    · rw [if_neg h2] at h; exact ⟨fun h3 => absurd h3 h2, fun h3 => absurd ((Option.some.inj h).trans h3) (by decide)⟩
  constructor
  · intro ρ i h
    obtain ⟨v, h1, h2⟩ := cs h
    show T.k (Y.pw F jv ρ i) = 0 ∨ T.k (Y.pw F jv ρ i) = 2
    rw [h1]
    have h3 : T.k v ≠ 1 := fun h3 => by
      obtain ⟨h4, h5⟩ := tl_of tk.toWk h3
      obtain ⟨γ, h6⟩ := (tk.l1 _ h4).2.2.2
      exact absurd (h2.1 ⟨γ, h6.trans h5.symm⟩) (by decide)
    have := Tlt.Wk.k_le (T := T) v; omega
  · intro ρ i h
    obtain ⟨v, h1, h2⟩ := cs h
    show T.k (Y.pw F jv ρ i) = 0 ∨ T.k (Y.pw F jv ρ i) = 1
    rw [h1]
    have h3 : T.k v ≠ 2 := fun h3 => by
      obtain ⟨h4, j, h5⟩ := tq_of h3
      obtain ⟨γ, h6⟩ := h2.2 rfl
      exact tk.q2 _ h4 γ _ (by omega) (by omega) (h6.trans h5)
    have := Tlt.Wk.k_le (T := T) v; omega
  · intro β
    have h1 := (va 0 (.inl rfl) 2 β).trans (cd (cnt_q tk.toWk β))
    have h2 := fun β => (va 1 (.inr rfl) 1 β).trans ((cd (cnt_l ok tk.toWk fun x => Y.hf x = β)).trans (cd (hl β)))
    rw [hq] at h1
    refine (Eq.trans (by congr) h1).trans ((show 3*t = t + 2*t by ring).trans (congrArg₂ (fun a b => a + 2*b) (Eq.trans (by congr) (h2 β)).symm (Eq.trans (by congr) (h2 !β)).symm))
  · have h1 := (Lay.V_card (T := T) (sn := sn) (q := q) (hL := hL) (J₀ := J₀) ok hj cm 1 (.inr rfl) fun v => T.k v = 1 ∧ True)
    refine Eq.trans (congrArg _ (filter_congr fun o _ => (and_iff_left trivial).symm)) (cd (h1.trans ((cd (cnt_l ok tk.toWk fun _ => True)).trans ?_)))
    have h5 : (univ.filter fun x => T.tl x ∧ True).card = 2*t := by simp only [and_true]; exact cd (two _ hl)
    exact cd h5
  · refine (Eq.trans (by congr) (Lay.E_card (T := T) (sn := sn) (q := q) (hL := hL) (J₀ := J₀) ok tk.toWk hj nbs hm one_ne_zero)).trans ((cd (cnt_e1 ok tk ga cm)).trans ?_)
    rw [two _ hl]
  · refine (Eq.trans (by congr) (Lay.E_card (T := T) (sn := sn) (q := q) (hL := hL) (J₀ := J₀) ok tk.toWk hj nbs hm two_ne_zero)).trans ((cd (cnt_e2 tk.toWk)).trans ?_)
    rw [two _ hq]
  · exact fun ρ i => Tlt.Wk.k_le _
end LargeTrees.LongChains
