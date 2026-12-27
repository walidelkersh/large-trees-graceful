import LargeTrees.LongChains.Layout.Positions

/-!
# Classes 3/4: the layout gives the marks of the rows

`Lay.Ok`: conditions on units only. `Lay.mrk`: marks of the main rows. **`Lay.Ok.near`**: linked packets; **`Lay.Ok.marks`**: `Marks`, the hypothesis of `shp_pk`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {X R Γ Ix 𝔹 J : Type} {F : UF X} {Y : Lay X R Γ Ix 𝔹 J}

theorem UF.par_mid {x : X} {k : ℕ} (hk : k + 1 < F.len x) {u : F.P} : F.Par u (F.pk x (k+1)) ↔ u = F.pk x k :=
  ⟨fun h => UF.par_uniq h (.inl ⟨x, k, hk, rfl, rfl⟩), by rintro rfl; exact .inl ⟨x, k, hk, rfl, rfl⟩⟩

/-- Conditions on the units of a layout. -/
structure Lay.Ok (Y : Lay X R Γ Ix 𝔹 J) (F : UF X) (ctr : Γ → F.P) (sd : Γ → Bool → F.P) : Prop where
  Z2 : 2 ≤ Y.Zb
  n1 : 0 < Y.n₁
  b0 : ∀ x, Y.bk x 0 = .pl
  bl : ∀ x, Y.bk x (Y.Zb-1) = .pl
  e1 : ∀ γ, Y.ep γ ≤ 1
  len : ∀ x c, Y.base x = some c → (F.len x ≤ 8 ∧ Y.zk x = none) ∨ 8*Y.Zb < F.len x ∧ (Y.zk x ≠ none → 8*Y.Zb+2*Y.n₁+6 < F.len x)
  lnk : ∀ x y c c', F.up x = some (.inr y) → Y.base x = some c → Y.base y = some c' → c = c' ∧ Y.hf x = Y.hf y
  con : ∀ x c r, F.up x = some (.inl c) → Y.base x = some r → F.len x = 1 ∧ ∀ y, F.up y = some (.inr x) → Y.st (F.pk y 0) ≠ .z
  sp : ∀ x k, Y.base x = none → Y.sp x k = .g ∨ Y.sp x k = .z ∨ ∃ r j σ, Y.sp x k = .b r j σ
  side : ∀ x z γ c, Y.base x = some c → z < Y.Zb → Y.bk x z = .sd γ → 8*Y.Zb < F.len x ∧ Y.st (ctr γ) = .m c ∧ Y.hf x = !Y.hf (ctr γ).1 ∧ ∀ σ, sd γ σ = F.pk x (8*z+(1+Y.ep γ+if σ then 4 else 0))
  zki : ∀ x x' i, Y.zk x = some i → Y.zk x' = some i → x = x'

/-- Place of the string packet `w` of a hole, counted behind the blocks. -/
def spl (n₁ : ℕ) (e : Bool) (w : ℕ) : ℕ := if e then n₁+6+w else n₁-1-w

namespace Lay.Ok
variable {ctr : Γ → F.P} {sd : Γ → Bool → F.P} (ok : Y.Ok F ctr sd)
include ok

theorem of_none {x : X} (h : Y.base x = none) (k : ℕ) : Y.sa x k = .g ∨ Y.sa x k = .z ∨ ∃ r j σ, Y.sa x k = .b r j σ := by
  rw [Lay.sa_none h]; exact ok.sp x k h

theorem of_s {x : X} {k : ℕ} {γ σ c} (h : Y.sa x k = .s γ σ c) : Y.base x = some c ∧ k < 8*Y.Zb ∧ Y.bk x (k/8) = .sd γ ∧ k%8 = 1+Y.ep γ+if σ then 4 else 0 := by
  rcases hb : Y.base x with _ | c'
  · rcases ok.of_none hb k with h1 | h1 | ⟨_, _, _, h1⟩ <;> rw [h1] at h <;> cases h
  by_cases hk : k < 8*Y.Zb
  · rw [Lay.sa_blk hb hk] at h
    rcases hB : Y.bk x (k/8) with _ | _ | j | γ' <;> rw [hB] at h
    · cases h
    · cases h
    · have h : (if k%8 = 3 ∨ k%8 = 4 then .r j else .g : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h
    · have h : (if k%8 = 1 + Y.ep γ' then .s γ' false c' else if k%8 = 5 + Y.ep γ' then .s γ' true c' else .m c' : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h with h1 h2
      · cases h; exact ⟨rfl, hk, rfl, h1⟩
      · cases h; exact ⟨rfl, hk, rfl, by rw [h2, if_pos rfl]; omega⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = 8*Y.Zb + j := ⟨k - 8*Y.Zb, by omega⟩
    rw [Lay.sa_zone hb] at h
    rcases hz : Y.zk x with _ | i <;> rw [hz] at h
    · cases h
    · have h : (if j < Y.n₁ then .t c' i false (Y.n₁-1-j) else if j < Y.n₁+6 then .i else if j < 2*Y.n₁+6 then .t c' i true (j-Y.n₁-6) else .m c' : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h

theorem of_t {x : X} {k : ℕ} {c i e w} (h : Y.sa x k = .t c i e w) : Y.base x = some c ∧ Y.zk x = some i ∧ w < Y.n₁ ∧ k = 8*Y.Zb + spl Y.n₁ e w := by
  rcases hb : Y.base x with _ | c'
  · rcases ok.of_none hb k with h1 | h1 | ⟨_, _, _, h1⟩ <;> rw [h1] at h <;> cases h
  by_cases hk : k < 8*Y.Zb
  · rw [Lay.sa_blk hb hk] at h
    rcases hB : Y.bk x (k/8) with _ | _ | j | γ' <;> rw [hB] at h
    · cases h
    · cases h
    · have h : (if k%8 = 3 ∨ k%8 = 4 then .r j else .g : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h
    · have h : (if k%8 = 1 + Y.ep γ' then .s γ' false c' else if k%8 = 5 + Y.ep γ' then .s γ' true c' else .m c' : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h
  · obtain ⟨j, rfl⟩ : ∃ j, k = 8*Y.Zb + j := ⟨k - 8*Y.Zb, by omega⟩
    rw [Lay.sa_zone hb] at h
    rcases hz : Y.zk x with _ | i' <;> rw [hz] at h
    · cases h
    · have h : (if j < Y.n₁ then .t c' i' false (Y.n₁-1-j) else if j < Y.n₁+6 then .i else if j < 2*Y.n₁+6 then .t c' i' true (j-Y.n₁-6) else .m c' : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h with h1 h2 h3
      · cases h; exact ⟨rfl, rfl, by omega, by show _ = _ + (Y.n₁-1-(Y.n₁-1-j)); omega⟩
      · cases h; exact ⟨rfl, rfl, by omega, by show _ = _ + (Y.n₁+6+(j-Y.n₁-6)); omega⟩

theorem of_m {x : X} {k : ℕ} {c} (h : Y.sa x k = .m c) : Y.base x = some c := by
  rcases hb : Y.base x with _ | c'
  · rcases ok.of_none hb k with h1 | h1 | ⟨_, _, _, h1⟩ <;> rw [h1] at h <;> cases h
  by_cases hk : k < 8*Y.Zb
  · rw [Lay.sa_blk hb hk] at h
    rcases hB : Y.bk x (k/8) with _ | _ | j | γ' <;> rw [hB] at h
    · cases h; rfl
    · cases h
    · have h : (if k%8 = 3 ∨ k%8 = 4 then .r j else .g : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h
    · have h : (if k%8 = 1 + Y.ep γ' then .s γ' false c' else if k%8 = 5 + Y.ep γ' then .s γ' true c' else .m c' : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h; cases h; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = 8*Y.Zb + j := ⟨k - 8*Y.Zb, by omega⟩
    rw [Lay.sa_zone hb] at h
    rcases hz : Y.zk x with _ | i' <;> rw [hz] at h
    · cases h; rfl
    · have h : (if j < Y.n₁ then .t c' i' false (Y.n₁-1-j) else if j < Y.n₁+6 then .i else if j < 2*Y.n₁+6 then .t c' i' true (j-Y.n₁-6) else .m c' : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h; cases h; rfl

omit ok in
theorem to_s {x : X} {z : ℕ} {γ c} (hb : Y.base x = some c) (hz : z < Y.Zb) (hB : Y.bk x z = .sd γ) (he : Y.ep γ ≤ 1) (σ : Bool) : Y.sa x (8*z+(1+Y.ep γ+if σ then 4 else 0)) = .s γ σ c := by
  have h1 : 1+Y.ep γ+(if σ then 4 else 0) < 8 := by split_ifs <;> omega
  rw [Lay.sa_blk hb (by omega), show (8*z+(1+Y.ep γ+if σ then 4 else 0))/8 = z by omega, show (8*z+(1+Y.ep γ+if σ then 4 else 0))%8 = 1+Y.ep γ+if σ then 4 else 0 by omega, hB]
  cases σ
  · exact if_pos rfl
  · exact (if_neg (show ¬ 1+Y.ep γ+4 = 1+Y.ep γ by omega)).trans (if_pos (by show 1+Y.ep γ+4 = _; omega))

omit ok in
theorem to_t {x : X} {c i} (hb : Y.base x = some c) (hz : Y.zk x = some i) {w : ℕ} (hw : w < Y.n₁) (e : Bool) : Y.sa x (8*Y.Zb+spl Y.n₁ e w) = .t c i e w := by
  rw [Lay.sa_zone hb, hz]
  cases e
  · exact (if_pos (show Y.n₁-1-w < Y.n₁ by omega)).trans (by show Sts.t c i false (Y.n₁-1-(Y.n₁-1-w)) = _; rw [show Y.n₁-1-(Y.n₁-1-w) = w by omega])
  · exact (if_neg (show ¬ Y.n₁+6+w < Y.n₁ by omega)).trans ((if_neg (show ¬ Y.n₁+6+w < Y.n₁+6 by omega)).trans ((if_pos (show Y.n₁+6+w < 2*Y.n₁+6 by omega)).trans (by show Sts.t c i true (Y.n₁+6+w-Y.n₁-6) = _; rw [show Y.n₁+6+w-Y.n₁-6 = w by omega])))

theorem spl_lt {x : X} {c i} (hb : Y.base x = some c) (hz : Y.zk x = some i) {w : ℕ} (hw : w < Y.n₁) (e : Bool) : 8*Y.Zb+spl Y.n₁ e w + 1 < F.len x := by
  rcases ok.len x c hb with ⟨-, h⟩ | ⟨-, h⟩
  · rw [hz] at h; cases h
  · have := h (by rw [hz]; simp)
    unfold spl; split_ifs <;> omega

theorem first {x : X} {c} (h : Y.base x = some c) : Y.sa x 0 = .m c := Lay.end0 h (by have := ok.Z2; omega) (ok.b0 x) (by omega)
theorem last {x : X} {c} (h : Y.base x = some c) : Y.sa x (F.len x - 1) = .m c :=
  Lay.endl h (by have := ok.Z2; omega) (ok.b0 x) ((ok.len x c h).imp (fun h => ⟨F.pos x, h.1⟩) id)

/-- **Linked packets of rows** lie in the same row and half and have neighbouring statuses. -/
theorem near {u v : F.P} (h : F.Par u v) {c c'} (hu : Y.base u.1 = some c) (hv : Y.base v.1 = some c') : c = c' ∧ Y.hf u.1 = Y.hf v.1 ∧ Lay.Nb Y.n₁ c (Y.st u) (Y.st v) := by
  rcases h with ⟨x, k, hk, rfl, rfl⟩ | ⟨x, y, hy, rfl, rfl⟩
  · have hu : Y.base x = some c := hu
    have hv : Y.base x = some c' := hv
    rw [hu] at hv; cases hv
    refine ⟨rfl, rfl, ?_⟩
    rw [Lay.st_pk (by omega), Lay.st_pk hk]
    exact Lay.adj hu ok.n1 ok.e1 (ok.bl x) k
  · obtain ⟨rfl, h2⟩ := ok.lnk _ _ _ _ hy hv hu
    refine ⟨rfl, h2.symm, ?_⟩
    rw [UF.lst, Lay.st_pk (UF.lst_lt x), Lay.st_pk (F.pos y), ok.last (x := x) hu, ok.first (x := y) hv]
    exact .mm

theorem base_m {v : F.P} {c} (h : Y.st v = .m c) : Y.base v.1 = some c := ok.of_m h
theorem base_s {v : F.P} {γ σ c} (h : Y.st v = .s γ σ c) : Y.base v.1 = some c := (ok.of_s h).1
theorem base_t {v : F.P} {c i e w} (h : Y.st v = .t c i e w) : Y.base v.1 = some c := (ok.of_t h).1

/-- A packet with the status of a side is this side; its centre is a main packet of the row, the other side has the matching status. -/
theorem side_of_st {v : F.P} {γ σ c} (h : Y.st v = .s γ σ c) : v = sd γ σ ∧ Y.st (ctr γ) = .m c ∧ Y.hf v.1 = !Y.hf (ctr γ).1 ∧ ∀ τ, Y.st (sd γ τ) = .s γ τ c := by
  obtain ⟨h1, h2, h3, h4⟩ := ok.of_s h
  obtain ⟨h5, h6, h7, h8⟩ := ok.side _ _ _ _ h1 (by omega) h3
  refine ⟨?_, h6, h7, fun τ => ?_⟩
  · rw [h8, ← h4, show 8*(v.2.1/8) + v.2.1%8 = v.2.1 by omega, UF.pk_self]
  · have := ok.e1 γ
    rw [h8, Lay.st_pk (by split_ifs <;> omega)]
    exact to_s h1 (by omega) h3 (ok.e1 γ) τ
end Lay.Ok

/-! ### Marks -/
section marks
variable {J₀ St : Type} {q L : ℕ}

/-- String packet with place `w`. -/
def svi (w : ℕ) : SV q L := if h : ∃ x : SV q L, svn x = w then h.choose else .inl 0
theorem svn_svi {w : ℕ} (h : w < q+14+14*L) : svn (svi w : SV q L) = w := by
  have h1 := svn_sur h; unfold svi; rw [dif_pos h1]; exact h1.choose_spec
theorem svi_svn (w : SV q L) : svi (svn w) = w := svn_inj (svn_svi (svn_lt w))

/-- Marks of the main rows: `jv` names the main packets of a row, `sn` its strings. -/
def Lay.mrk (Y : Lay X R Γ Ix 𝔹 J) (ctr : Γ → F.P) (jv : F.P → J₀) (sn : Ix → Bool → St) (v : F.P) : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool) := match Y.st v with
  | .m c => some (c, .inl (jv v), none)
  | .s γ σ c => some (c, .inl (jv (ctr γ)), some σ)
  | .t c i e w => some (c, .inr (sn i e, svi w), none)
  | _ => none

variable {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {jv : F.P → J₀} {sn : Ix → Bool → St}

theorem mk_m {v : F.P} {c} (h : Y.st v = .m c) : (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl (jv v), none) := by unfold Lay.mrk; rw [h]
theorem mk_s {v : F.P} {γ σ c} (h : Y.st v = .s γ σ c) : (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl (jv (ctr γ)), some σ) := by unfold Lay.mrk; rw [h]
theorem mk_t {v : F.P} {c i e w} (h : Y.st v = .t c i e w) : (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inr (sn i e, svi w), none) := by unfold Lay.mrk; rw [h]

/-- The three kinds of marked packets. -/
theorem mk_cases {v : F.P} {c i σ} (h : (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, i, σ)) :
    (Y.st v = .m c ∧ i = .inl (jv v) ∧ σ = none) ∨ (∃ γ τ, Y.st v = .s γ τ c ∧ i = .inl (jv (ctr γ)) ∧ σ = some τ) ∨ ∃ h e w, Y.st v = .t c h e w ∧ i = .inr (sn h e, svi w) ∧ σ = none := by
  unfold Lay.mrk at h
  rcases h1 : Y.st v with _ | _ | _ | _ | c' | ⟨γ, τ, c'⟩ | ⟨c', h', e, w⟩ | _ <;> rw [h1] at h <;> cases h
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr (.inl ⟨γ, τ, rfl, rfl, rfl⟩)
  · exact .inr (.inr ⟨h', e, w, rfl, rfl, rfl⟩)

theorem mk_inl {v : F.P} {c j σ} (h : (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl j, σ)) :
    (Y.st v = .m c ∧ j = jv v ∧ σ = none) ∨ ∃ γ τ, Y.st v = .s γ τ c ∧ j = jv (ctr γ) ∧ σ = some τ := by
  rcases mk_cases h with ⟨h1, h2, h3⟩ | ⟨γ, τ, h1, h2, h3⟩ | ⟨h', e, w, h1, h2, h3⟩
  exacts [.inl ⟨h1, Sum.inl.inj h2, h3⟩, .inr ⟨γ, τ, h1, Sum.inl.inj h2, h3⟩, nomatch h2]

theorem mk_inr {v : F.P} {c s w σ} (h : (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inr (s, w), σ)) :
    ∃ i e w', Y.st v = .t c i e w' ∧ s = sn i e ∧ w = svi w' ∧ σ = none := by
  rcases mk_cases h with ⟨h1, h2, h3⟩ | ⟨γ, τ, h1, h2, h3⟩ | ⟨h', e, w, h1, h2, h3⟩
  exacts [(nomatch h2), (nomatch h2), ⟨h', e, w, h1, congrArg Prod.fst (Sum.inr.inj h2), congrArg Prod.snd (Sum.inr.inj h2), h3⟩]

/-- Marked packets lie in units of the row. -/
theorem Lay.Ok.mk_base (ok : Y.Ok F ctr sd) {v : F.P} {c i σ} (h : (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, i, σ)) : Y.base v.1 = some c := by
  rcases mk_cases h with ⟨h1, -⟩ | ⟨γ, τ, h1, -⟩ | ⟨h', e, w, h1, -⟩
  exacts [ok.base_m h1, ok.base_s h1, ok.base_t h1]

set_option maxHeartbeats 1000000 in
/-- **The layout gives the marks.** -/
theorem Lay.Ok.marks [Fintype X] (ok : Y.Ok F ctr sd) (ga : Gads ctr sd) (hL : 0 < L) (hn : Y.n₁ = q+14+14*L) (hj : ∀ u v c, Y.st u = .m c → Y.st v = .m c → jv u = jv v → u = v)
    (hs : ∀ x x' c i i' e e', Y.base x = some c → Y.base x' = some c → Y.zk x = some i → Y.zk x' = some i' → sn i e = sn i' e' → i = i' ∧ e = e') :
    Marks F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) := by
  -- a string packet is determined by its string and its place
  have tq : ∀ {u v : F.P} {c i i' e e' w w'}, Y.st u = .t c i e w → Y.st v = .t c i' e' w' → sn i e = sn i' e' → (svi w : SV q L) = svi w' → i = i' ∧ e = e' ∧ w = w' ∧ u = v := by
    intro u v c i i' e e' w w' h1 h2 h3 h4
    obtain ⟨a1, a2, a3, a4⟩ := ok.of_t h1
    obtain ⟨b1, b2, b3, b4⟩ := ok.of_t h2
    obtain ⟨rfl, rfl⟩ := hs _ _ _ _ _ _ _ a1 b1 a2 b2 h3
    have h5 : w = w' := by rw [← svn_svi (q := q) (L := L) (by omega : w < _), ← svn_svi (q := q) (L := L) (by omega : w' < _), h4]
    subst h5
    exact ⟨rfl, rfl, rfl, by rw [← UF.pk_self u, ← UF.pk_self v, a4, b4, ok.zki _ _ _ a2 b2]⟩
  -- all packets of a string are there
  have ta : ∀ {v : F.P} {c i e w}, Y.st v = .t c i e w → ∀ w' < Y.n₁, 8*Y.Zb + spl Y.n₁ e w' + 1 < F.len v.1 ∧ Y.st (F.pk v.1 (8*Y.Zb + spl Y.n₁ e w')) = .t c i e w' := by
    intro v c i e w h w' hw'
    obtain ⟨a1, a2, a3, a4⟩ := ok.of_t h
    have h1 := ok.spl_lt a1 a2 hw' e
    exact ⟨h1, by rw [Lay.st_pk (by omega)]; exact Lay.Ok.to_t a1 a2 hw' e⟩
  have hl : (svi (Y.n₁-1) : SV q L) = lstV hL := svn_inj (by rw [svn_svi (by omega), svn_lst, hn])
  have hz := ok.Z2
  -- linked marked packets
  have nb : ∀ {l : F.Lk} {u v : F.P} {c c' i j σ τ}, Jn F.la F.lb l u v → (Y.mrk ctr jv sn u : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, i, σ) → (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c', j, τ) →
      c = c' ∧ (Lay.Nb Y.n₁ c (Y.st u) (Y.st v) ∨ Lay.Nb Y.n₁ c (Y.st v) (Y.st u)) := by
    intro l u v c c' i j σ τ h h1 h2
    rcases UF.jn_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
    · obtain ⟨h4, -, h5⟩ := ok.near h3 (ok.mk_base h1) (ok.mk_base h2); exact ⟨h4, .inl h5⟩
    · obtain ⟨h4, -, h5⟩ := ok.near h3 (ok.mk_base h2) (ok.mk_base h1); exact ⟨h4.symm, .inr (h4 ▸ h5)⟩
  constructor
  · -- inj
    rintro v v' ⟨c, i, σ⟩ h1 h2
    rcases mk_cases h1 with ⟨a1, a2, a3⟩ | ⟨γ, τ, a1, a2, a3⟩ | ⟨i₁, e, w, a1, a2, a3⟩ <;> rcases mk_cases h2 with ⟨b1, b2, b3⟩ | ⟨γ', τ', b1, b2, b3⟩ | ⟨i₂, e', w', b1, b2, b3⟩
    · exact hj _ _ _ a1 b1 (Sum.inl.inj (a2.symm.trans b2))
    · rw [a3] at b3; cases b3
    · rw [a2] at b2; cases b2
    · rw [a3] at b3; cases b3
    · obtain ⟨c1, c2, -, -⟩ := ok.side_of_st a1
      obtain ⟨d1, d2, -, -⟩ := ok.side_of_st b1
      have h3 := ga.inj (hj _ _ _ c2 d2 (Sum.inl.inj (a2.symm.trans b2)))
      have h4 := Option.some.inj (a3.symm.trans b3)
      rw [c1, d1, h3, h4]
    · rw [a2] at b2; cases b2
    · rw [a2] at b2; cases b2
    · rw [a2] at b2; cases b2
    · have h3 := Sum.inr.inj (a2.symm.trans b2)
      exact (tq a1 b1 (congrArg Prod.fst h3) (congrArg Prod.snd h3)).2.2.2
  · -- side
    intro c i σ v h
    rcases mk_cases h with ⟨a1, a2, a3⟩ | ⟨γ, τ, a1, a2, a3⟩ | ⟨i₁, e, w, a1, a2, a3⟩
    · exact ⟨v, by rw [← a3]; exact h⟩
    · exact ⟨ctr γ, by rw [mk_m (ok.side_of_st a1).2.1, a2]⟩
    · exact ⟨v, by rw [← a3]; exact h⟩
  · -- gad
    intro c i τ v h σ
    rcases mk_cases h with ⟨a1, a2, a3⟩ | ⟨γ, τ', a1, a2, a3⟩ | ⟨i₁, e, w, a1, a2, a3⟩
    · cases a3
    · rcases σ with _ | σ
      · exact ⟨ctr γ, by rw [mk_m (ok.side_of_st a1).2.1, a2]⟩
      · exact ⟨sd γ σ, by rw [mk_s ((ok.side_of_st a1).2.2.2 σ), a2]⟩
    · cases a3
  · -- sstr
    intro c s w σ v h
    obtain ⟨i, e, w', a1, rfl, rfl, a4⟩ := mk_inr h
    refine ⟨a4, fun w'' => ⟨F.pk v.1 (8*Y.Zb + spl Y.n₁ e (svn w'')), ?_⟩⟩
    rw [mk_t (ta a1 (svn w'') (hn ▸ svn_lt w'')).2, svi_svn]
  · -- ct
    rintro l c ⟨c', i, σ⟩ h h3
    obtain ⟨y, h1, h2⟩ := UF.la_inl h
    have h4 := ok.mk_base h3
    rw [h2] at h3 h4
    rw [mk_m ((Lay.st_pk (F.pos y)).trans (ok.first h4))] at h3
    cases h3; exact ⟨_, rfl⟩
  · exact fun l l' u v h h' => UF.jn_uq h h'
  · exact fun l u v ρ ρ' i j σ τ h h1 h2 => (nb h h1 h2).1
  · -- ss
    intro l u v ρ s w s' w' σ τ h h1 h2
    obtain ⟨i, e, k, a1, rfl, rfl, -⟩ := mk_inr h1
    obtain ⟨i', e', k', b1, rfl, rfl, -⟩ := mk_inr h2
    have h3 := (nb h h1 h2).2
    have ka := (ok.of_t a1).2.2.1
    have kb := (ok.of_t b1).2.2.1
    rw [a1, b1] at h3
    have up : k' = k + 1 → ∃ r : SL q L, lo r = svi k ∧ hi r = svi k' := fun h4 => svn_succ (by rw [svn_svi (by omega), svn_svi (by omega), h4])
    have dn : k = k' + 1 → ∃ r : SL q L, lo r = svi k' ∧ hi r = svi k := fun h4 => svn_succ (by rw [svn_svi (by omega), svn_svi (by omega), h4])
    rcases h3 with h3 | h3 <;> cases h3
    · obtain ⟨r, h5, h6⟩ := dn rfl; exact ⟨rfl, r, .inr ⟨h6.symm, h5.symm⟩⟩
    · obtain ⟨r, h5, h6⟩ := up rfl; exact ⟨rfl, r, .inl ⟨h5.symm, h6.symm⟩⟩
    · obtain ⟨r, h5, h6⟩ := up rfl; exact ⟨rfl, r, .inl ⟨h5.symm, h6.symm⟩⟩
    · obtain ⟨r, h5, h6⟩ := dn rfl; exact ⟨rfl, r, .inr ⟨h6.symm, h5.symm⟩⟩
  · -- sm
    intro l u v ρ s w j σ τ h h1 h2
    have h3 := (nb h h1 h2).2
    obtain ⟨i, e, k, a1, rfl, rfl, -⟩ := mk_inr h1
    rcases mk_inl h2 with ⟨b1, -, b3⟩ | ⟨γ, τ', b1, -, -⟩
    · rw [a1, b1] at h3
      rcases h3 with h3 | h3 <;> cases h3 <;> exact ⟨hl, b3⟩
    · rw [a1, b1] at h3
      rcases h3 with h3 | h3 <;> cases h3
  · -- se
    intro ρ s w σ x h r
    obtain ⟨i, e, k, a1, rfl, rfl, -⟩ := mk_inr h
    have h1 := svn_hi r
    have h2 := svn_lt (hi r)
    have c1 := ta a1 (svn (lo r)) (by omega)
    have c2 := ta a1 (svn (hi r)) (by omega)
    have m1 : (Y.mrk ctr jv sn (F.pk x.1 (8*Y.Zb + spl Y.n₁ e (svn (lo r)))) : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inr (sn i e, lo r), none) := by rw [mk_t c1.2, svi_svn]
    have m2 : (Y.mrk ctr jv sn (F.pk x.1 (8*Y.Zb + spl Y.n₁ e (svn (hi r)))) : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inr (sn i e, hi r), none) := by rw [mk_t c2.2, svi_svn]
    cases e
    · have h3 : 8*Y.Zb + spl Y.n₁ false (svn (lo r)) = 8*Y.Zb + spl Y.n₁ false (svn (hi r)) + 1 := by show _ + (Y.n₁-1-_) = _ + (Y.n₁-1-_) + 1; omega
      obtain ⟨l, h4, h5⟩ := UF.lk_of ((UF.par_in (F := F) c2.1).2 rfl)
      exact ⟨l, _, _, .inr ⟨h4, h5.trans (by rw [h3])⟩, m1, m2⟩
    · have h3 : 8*Y.Zb + spl Y.n₁ true (svn (hi r)) = 8*Y.Zb + spl Y.n₁ true (svn (lo r)) + 1 := by show _ + (Y.n₁+6+_) = _ + (Y.n₁+6+_) + 1; omega
      obtain ⟨l, h4, h5⟩ := UF.lk_of ((UF.par_in (F := F) c1.1).2 rfl)
      exact ⟨l, _, _, .inl ⟨h4, h5.trans (by rw [h3])⟩, m1, m2⟩
  · -- sa
    intro ρ s w σ x h
    obtain ⟨i, e, k, a1, rfl, rfl, -⟩ := mk_inr h
    obtain ⟨hb, hzk, -, -⟩ := ok.of_t a1
    have c1 := ta a1 (Y.n₁-1) (by omega)
    have m1 : (Y.mrk ctr jv sn (F.pk x.1 (8*Y.Zb + spl Y.n₁ e (Y.n₁-1))) : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inr (sn i e, lstV hL), none) := by rw [mk_t c1.2, hl]
    -- the first end of the anchor link is this packet
    have uq : ∀ {u : F.P}, (Y.mrk ctr jv sn u : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inr (sn i e, lstV hL), none) → u = F.pk x.1 (8*Y.Zb + spl Y.n₁ e (Y.n₁-1)) := by
      intro u hu
      obtain ⟨i', e', k', d1, d2, d3, -⟩ := mk_inr hu
      exact (tq d1 c1.2 d2.symm (d3.symm.trans hl.symm)).2.2.2
    cases e
    · have e1 : 8*Y.Zb + spl Y.n₁ false (Y.n₁-1) = (8*Y.Zb-1) + 1 := by show _ + (Y.n₁-1-(Y.n₁-1)) = _; omega
      rw [e1] at c1 m1 uq
      have s1 : Y.st (F.pk x.1 (8*Y.Zb-1)) = .m ρ := by
        rw [Lay.st_pk (by omega), Lay.sa_blk hb (by omega), show (8*Y.Zb-1)/8 = Y.Zb-1 by omega, ok.bl]; rfl
      refine ⟨jv (F.pk x.1 (8*Y.Zb-1)), ?_, ?_⟩
      · obtain ⟨l, h4, h5⟩ := UF.lk_of ((UF.par_in (F := F) (x := x.1) (k := 8*Y.Zb-1) (by omega)).2 rfl)
        exact ⟨l, _, _, .inr ⟨h4, h5⟩, m1, mk_m s1⟩
      · rintro j ⟨l, u, v, h1, h2, h3⟩
        rcases mk_inl h3 with ⟨b1, rfl, -⟩ | ⟨γ, τ', -, -, b3⟩
        · obtain rfl := uq h2
          rcases UF.jn_iff.1 h1 with ⟨h4, -⟩ | ⟨h4, -⟩
          · rw [(UF.par_in (by omega)).1 h4] at b1
            exfalso
            rw [Lay.st_pk (by omega), show 8*Y.Zb-1+1+1 = 8*Y.Zb+1 by omega, Lay.sa_zone hb, hzk] at b1
            have b1 : (if 1 < Y.n₁ then .t ρ i false (Y.n₁-1-1) else if 1 < Y.n₁+6 then .i else if 1 < 2*Y.n₁+6 then .t ρ i true (1-Y.n₁-6) else .m ρ : Sts R Γ Ix 𝔹 J) = .m ρ := b1
            split_ifs at b1; omega
          · rw [(UF.par_mid (by omega)).1 h4]
        · cases b3
    · have e1 : 8*Y.Zb + spl Y.n₁ true (Y.n₁-1) = (8*Y.Zb+2*Y.n₁+4) + 1 := by show _ + (Y.n₁+6+(Y.n₁-1)) = _; omega
      rw [e1] at c1 m1 uq
      have s1 : Y.st (F.pk x.1 (8*Y.Zb+2*Y.n₁+4+1+1)) = .m ρ := by
        rw [Lay.st_pk (by omega), show 8*Y.Zb+2*Y.n₁+4+1+1 = 8*Y.Zb+(2*Y.n₁+6) by omega, Lay.sa_zone hb, hzk]
        show (if _ then _ else _) = _
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      refine ⟨jv (F.pk x.1 (8*Y.Zb+2*Y.n₁+4+1+1)), ?_, ?_⟩
      · obtain ⟨l, h4, h5⟩ := UF.lk_of ((UF.par_in (F := F) (x := x.1) (k := 8*Y.Zb+2*Y.n₁+4+1) (by omega)).2 rfl)
        exact ⟨l, _, _, .inl ⟨h4, h5⟩, m1, mk_m s1⟩
      · rintro j ⟨l, u, v, h1, h2, h3⟩
        rcases mk_inl h3 with ⟨b1, rfl, -⟩ | ⟨γ, τ', -, -, b3⟩
        · obtain rfl := uq h2
          rcases UF.jn_iff.1 h1 with ⟨h4, -⟩ | ⟨h4, -⟩
          · rw [(UF.par_in (by omega)).1 h4]
          · rw [(UF.par_mid (by omega)).1 h4] at b1
            exfalso
            rw [Lay.st_pk (by omega), show 8*Y.Zb+2*Y.n₁+4 = 8*Y.Zb+(2*Y.n₁+4) by omega, Lay.sa_zone hb, hzk] at b1
            have b1 : (if 2*Y.n₁+4 < Y.n₁ then .t ρ i false (Y.n₁-1-(2*Y.n₁+4)) else if 2*Y.n₁+4 < Y.n₁+6 then .i else if 2*Y.n₁+4 < 2*Y.n₁+6 then .t ρ i true (2*Y.n₁+4-Y.n₁-6) else .m ρ : Sts R Γ Ix 𝔹 J) = .m ρ := b1
            split_ifs at b1; omega
        · cases b3
end marks
end LargeTrees.LongChains
