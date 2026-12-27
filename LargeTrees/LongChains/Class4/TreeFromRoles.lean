import LargeTrees.LongChains.Class4.ForestRolesToLayout
import LargeTrees.LongChains.Class4.LayoutFinish
import LargeTrees.LongChains.Class4.RowsLabelling
import LargeTrees.LongChains.Class4.TreeInterface

/-!
# Class 4: a tree with units, roles and rows is graceful

**`lay_tree`**: `unit_lay`, `rol4_of`, `lay4_use` and `lay4_finish` put together.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open scoped Classical

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lay_tree {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {U₁ T_u u v₀ Δt L n₁ Zb N₁ W_row c₁ W M B k ℓ Bs r j₀ BL Xm X₂ q₂ Sc Bc : ℕ} {e b : ℤ} {ε₃ s ρ β ρ₂ X₀ X₁ η c βF ω ω₂ c₄ q zt : ℝ}
    -- constants
    (hU₁ : 10^9 ≤ U₁) (hL : L = 108000*1022) (hn₁ : n₁ = 500+14+14*L) (hZb : Zb = ZbC U₁) (hTu : T_u = 10^5*Zb + 2*n₁ + 10^12 + kP.n + 2*U₁ + 2000)
    (hε0 : 0 < ε₃) (hε1 : ε₃ ≤ 1/T_u) (hκs : ((Δt+7 : ℕ):ℝ)*s ≤ ε₃) (hs0 : 0 < s) (hs1 : s ≤ 1) (hs2 : s ≤ 1/(10^6*T_u))
    (hu : 0 < u) (hρ : 0 < ρ) (hβ : 0 < β) (hρ₂ : 0 < ρ₂) (hη : 0 < η) (hsβ : β ≤ s/10^30) (hρ₂β : ρ₂ ≤ β/1000) (hbu : 3 ≤ β*u) (hρ₂s : ρ₂ ≤ (β*s)^2/10^66) (hβρ : β ≤ ρ/1000)
    (hX₀ : 0 < X₀) (hX₁ : X₀ < X₁) (hX₁u : 2*X₁ + 3 ≤ ρ₂/48*(20*u))
    (hv1 : 1000000 ≤ v₀) (hv2 : 10^20/s ≤ (v₀:ℝ)) (hv3 : (10:ℝ)^15 ≤ (v₀:ℝ)*β) (hWr : W_row = max (3*Fintype.card kP.J) (2*v₀*(3*T_u+8)))
    (hc : 10*(2*2^L)^(4*v₀) ≤ c) (hc₁ : 20*(N₁+2*U₁+2+1) ≤ c₁) (hq0 : 0 < q) (hq : 416*u*c^2*q ≤ 1)
    -- start
    (hsh : Shifts W e b) (he : e ≤ 18 + 16*(2*(20000+40000)+1)) (hb : (40000:ℤ)*b ≤ 2*W) (hW1 : 10^11 ≤ W) (hW2 : 10^9*v₀*T_u ≤ W)
    -- constants for `k`
    (K : HubK U₁ Δt u N₁ W_row v₀ L c₁ s ρ β ρ₂ X₀ X₁ η c βF k zt B ℓ Bs r j₀ BL Xm X₂ q₂ Sc Bc)
    -- the tree
    {rp : UnitRows G kP (kq4 j₀ ρ₂) U₁ T_u u v₀ 1 ε₃ β ρ₂ X₀ X₁ η BL N₁ W e b} {x : Fin n} {far : Bool} {y sp : Fin U₁ → Fin n}
    {Xs seed res Cs Tl : Finset rp.X} {π₀ : rp.X → ℕ} {tp : rp.X → rp.X} {Ps Hs w₀ : rp.X → Prop} {Kc : Option rp.X → Finset rp.X} {κ : Bool}
    (rd : Rdy rp x far y sp Δt M B k ω ω₂ c₄ q zt βF Xs seed res Cs Tl π₀ tp Ps Hs w₀ Kc κ) : Graceful G := by

  classical
  let T := ⌈6*(X₁*rp.b')⌉₊
  let Ct := (insertNone Cs).biUnion (kcOn Cs Kc)
  let N := N₁+2*U₁+2
  let o₀ := N₁+U₁+2
  have hU2 : 2 ≤ U₁ := by omega
  have hX : 0 < X₁ := hX₀.trans hX₁
  have hTu3 : 3 ≤ T_u*(2*W+1) := by
    have hTu3 : 3 ≤ T_u := by omega
    have hm := Nat.mul_le_mul_left T_u (show 1 ≤ 2*W+1 by omega)
    exact hTu3.trans (by simpa only [mul_one] using hm)
  have hZ : 1 ≤ Zb := by have := hZb ▸ (ZbC_ge U₁).1; omega
  have hWr2 : 2 ≤ W_row := by
    have hw : 2 ≤ 2*v₀*(3*T_u+8) := by nlinarith only [hv1, Nat.zero_le T_u]
    rw [hWr]
    exact hw.trans (le_max_right _ _)
  have hb' : 0 < rp.b' := by have := K.x7; have := K.b2; have := rd.bb; omega
  have hbR : (1:ℝ) ≤ rp.b' := by exact_mod_cast hb'
  have hH : 20*u*rp.b'+2*rp.T' = rp.H := rp.h_even_ok.2.2.2
  have hHb : (20:ℝ)*u*rp.b' ≤ rp.H := by exact_mod_cast (show 20*u*rp.b' ≤ rp.H by omega)
  have hbR0 : (0:ℝ) < rp.b' := Nat.cast_pos.2 hb'
  have hTP : (0:ℝ) < 6*(X₁*rp.b') := mul_pos (by norm_num) (mul_pos hX hbR0)
  have hTceil : (T:ℝ) ≤ 6*(X₁*rp.b')+1 := (Nat.ceil_lt_add_one hTP.le).le
  have hTpos : 1 ≤ T := Nat.cast_pos.1 (hTP.trans_le (Nat.le_ceil _))
  have hβ1 : β ≤ 1 := by linarith only [hsβ, hs1]
  have hβs1 : β*s ≤ 1 := by
    have hm := mul_le_mul hβ1 hs1 hs0.le (by norm_num : (0:ℝ) ≤ 1)
    simpa only [one_mul] using hm
  have hρ₂1 : ρ₂ ≤ 1/10^66 := by
    have ha := mul_le_mul_of_nonneg_right hβs1 (show 0 ≤ β*s by positivity)
    nlinarith only [ha, hβs1, hρ₂s]
  have hCtN : Ct ⊆ rp.N_all := fun i hi => by
    obtain ⟨t, _, ht⟩ := mem_biUnion.1 hi
    exact (rd.ro.k_na t i (mem_kcOn.1 ht).2).1
  have hCt1 : ∀ i ∈ Ct, (rp.U.C i).length = 1 := by
    intro i hi
    obtain ⟨t, hs, ht⟩ := mem_biUnion.1 hi
    have hk := (mem_kcOn.1 ht).2
    cases t with
    | none =>
      rcases rd.ro.k_none i hk with h | ⟨y, hy, h⟩
      · exact rd.ti.att i h
      · exact (rd.ti.xs y (rd.ro.ws y hy).1).2.1 i (uPar_some.1 h)
    | some y =>
      have hy : y ∈ Xs := (rd.ro.cs y (some_mem_insertNone.1 hs)).elim
        (fun h => (rd.ro.ps y h).1) (fun h => (rd.ro.hs y h).1)
      exact (rd.ti.xs y hy).2.1 i (uPar_some.1 (rd.ro.k_some y i hk))
  have hCtCount : Ct.card ≤ 3*T+3 := by
    refine le_trans card_biUnion_le ?_
    rw [sum_congr rfl fun t ht => by rw [kcOn_eq ht]]
    exact rd.ro.k_le
  have hCtK : (Ct.card:ℝ) ≤ ρ₂*rp.H := by
    have hct : (Ct.card:ℝ) ≤ 3*(T:ℝ)+3 := by exact_mod_cast hCtCount
    have hRate : 18*X₁+6 ≤ ρ₂*(20*u) := by
      nlinarith only [hX₁u, mul_nonneg hρ₂.le (Nat.cast_nonneg (α := ℝ) u)]
    have hScale := mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg (α := ℝ) rp.b')
    have hHScale := mul_le_mul_of_nonneg_left hHb hρ₂.le
    nlinarith only [hct, hTceil, hScale, hHScale, hbR]
  obtain ⟨P, hSpread⟩ := unit_lay rp (kB := 1) (kt := 3) (κ := Δt+7)
    kP_ok (by simp) hU2 hL hn₁ hZb hTu hε0 hε1 (by decide) le_rfl (by omega) hκs hs0 hs1 hs2
    le_rfl le_rfl hu hρ hβ hρ₂ hsβ hρ₂β hbu hρ₂s hβρ hρ₂1 hv1 hv2 hv3 hWr
    hsh he hb hW1 hW2 hCtN hCt1 hCtK
  obtain ⟨σc, hσcases, hcx, hσLo, hσHi⟩ :
      ∃ σc : ℕ, ((far = false → σc = U₁) ∧
        (far = true → ∀ i < U₁, rp.x_sp i + 1 < σc ∨ rp.H < rp.x_sp i + σc)) ∧
        (∀ i, Att4 rp.U x far rp.su i → rp.ct_u i = 2*(U₁:ℤ)-σc+1) ∧
        U₁ ≤ σc ∧ σc ≤ 2*U₁+1+N₁ := by
    cases far with
    | false =>
      exact ⟨U₁, ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩,
        fun i hi => Bool.noConfusion hi.1, le_rfl, by omega⟩
    | true =>
      obtain ⟨p, hp, hs, hatt⟩ := rd.con rfl
      refine ⟨2*U₁+2+p, ⟨fun h => Bool.noConfusion h, ?_⟩, ?_, by omega, by omega⟩
      · intro _ i hi
        have hsp := rp.h_sp_ok.2.1 i hi
        rw [hs i hi] at hsp
        have he : (-1-(p:ℤ)-(rp.x_sp i:ℤ)) = -(↑(p+1+rp.x_sp i):ℤ) := by push_cast; ring
        rw [he, Int.natAbs_neg, Int.natAbs_natCast] at hsp
        exact Or.inr (by omega)
      · intro i hi
        rw [hatt i hi]
        push_cast
        ring
  let dz := ⌈2*(q*zt*rp.H+1)⌉₊
  have hBcB : Bc ≤ B := by have := K.b2; omega
  have ro := rol4_of P hTu3 rd.ti rd.par rd.ro rfl rfl rd.tc rd.ne
    (σc := σc) (dz' := dz) hσcases hcx hBcB (Nat.le_ceil _)
  let nP := (univ.filter Ps).card
  let nF := 2*rp.X_cut.card
  have hPB : nP*B ≤ 2*T+2 := rd.ro.np
  have hPBc : nP*Bc ≤ 2*T := by
    have hm := Nat.mul_le_mul_left nP K.b2
    rw [← mul_assoc, mul_comm nP 2, mul_assoc] at hm
    omega
  have hFBound : (nF:ℝ) ≤ βF*rp.b' := by
    simpa only [nF, Nat.cast_mul, Nat.cast_ofNat] using rd.cF
  obtain ⟨Dm, NB, X₃, hX₃, hX₃T, hDH, hH4, hDm, hNB, hT3, htm, hℓb, hbT, hDT, hNT, hoT, hκ⟩ :=
    K.big rp.b' rp.T' rp.H rd.bb rp.h_even_ok.2.1 rd.t3 hH nF nP hFBound hPBc
  have hFz : Fintype.card P.D.Fz ≤ nF := by
    let F := rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u
    let f : P.D.Fz → {i : rp.X // i ∈ rp.X_cut} × Fin 2 := fun v =>
      (⟨v.1.1, ((P.hDfz _).1 v.2).2.1⟩, ⟨v.1.2.1, v.1.2.2.trans_le (by
        rcases P.hsh_spec v.1.1 ((P.hDfz _).1 v.2).1 with h | h
        · exact h.2.1.trans_le (by decide)
        · exact h.2.2.2.1.le)⟩)
    have hf : Function.Injective f := by
      intro v w he
      have h1 := congrArg (fun p : {i : rp.X // i ∈ rp.X_cut} × Fin 2 => p.1.1) he
      have h2 := congrArg (fun p : {i : rp.X // i ∈ rp.X_cut} × Fin 2 => p.2.1) he
      exact Subtype.ext ((UF.pk_self v.1).symm.trans
        ((congrArg₂ F.pk h1 h2).trans (UF.pk_self w.1)))
    have h := Fintype.card_le_of_injective f hf
    simpa [nF, Fintype.card_prod, Fintype.card_coe, mul_comm] using h
  have hztB : zt*(B:ℝ) ≤ zt*rp.b' :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 rd.bb) K.zt0.le
  have hc0 : 0 ≤ c := (by positivity : (0:ℝ) ≤ 10*(2*2^L)^(4*v₀)).trans hc
  have hH26 : (rp.H:ℝ) ≤ 26*u*rp.b' := by
    have h' : rp.H ≤ 26*u*rp.b' := by
      nlinarith only [hH, rp.h_even_ok.2.2.1, Nat.mul_le_mul_right rp.b' hu]
    exact_mod_cast h'
  have hzt0 := K.zt0
  have hdz : 2*((dz:ℝ)*(c*(2*(c/rp.b')))) ≤ zt := by
    have hA : 0 ≤ 2*(q*zt*rp.H+1) := by clear hZb hWr; positivity
    have hRound : (dz:ℝ) ≤ 2*(q*zt*rp.H+1)+1 := (Nat.ceil_lt_add_one hA).le
    have hm : (4*c^2)*(dz:ℝ) ≤ (4*c^2)*(2*(q*zt*rp.H+1)+1) :=
      mul_le_mul_of_nonneg_left hRound (by positivity)
    have huH := mul_le_mul_of_nonneg_left hH26 (show 0 ≤ 8*c^2*q*zt by positivity)
    have hq' := mul_le_mul_of_nonneg_right hq (show 0 ≤ zt*(rp.b':ℝ) by clear hZb hWr; positivity)
    have h5 := K.b5.trans hztB
    have hz : (4*c^2)*(dz:ℝ) ≤ zt*rp.b' := by nlinarith only [hm, huH, hq', h5]
    calc
      _ = (4*c^2)*(dz:ℝ)/rp.b' := by ring
      _ ≤ zt := (div_le_iff₀ hbR0).2 hz
  have hzt : ((Xs.card+6*(nP+k)+1 : ℕ):ℝ) ≤ zt*rp.b' := by
    have hPB' : (nP:ℝ)*B ≤ 2*(T:ℝ)+2 := by exact_mod_cast hPB
    have h1 : (6*(nP:ℝ))*B ≤ 100*(X₁+1)*rp.b' := by
      nlinarith only [hPB', hTceil, hbR, mul_nonneg hX.le hbR0.le]
    have h2 := mul_le_mul_of_nonneg_right K.b3 (Nat.cast_nonneg (α := ℝ) rp.b')
    have h3 : (6*(nP:ℝ))*B ≤ (zt*rp.b'/10)*B := by nlinarith only [h1, h2]
    have hBreal : (0:ℝ) < B := by have := K.x7; have := K.b2; exact_mod_cast (show 0 < B by omega)
    have hnP := le_of_mul_le_mul_right h3 hBreal
    have hk := K.b4.trans hztB
    push_cast
    linarith only [hnP, hk, rd.xs, Nat.cast_nonneg (α := ℝ) k, mul_nonneg K.zt0.le hbR0.le]
  have hx₁K (t : Option rp.X) : rp.x₁ ∉ kcOn Cs Kc t := fun ht =>
    (rd.ro.k_na t rp.x₁ (mem_kcOn.1 ht).2).2.1 rfl
  have hTΔ (i : rp.X) (hi : P.D.tl i) :
      (univ.filter fun j => rp.U.up j = .inr i).card ≤ Δt := by
    refine (card_le_card fun j hj => ?_).trans (rd.ro.tl_kids i (rd.tc i (P.hDtl i hi).1))
    exact mem_filter.2 ⟨mem_univ _, uPar_some.2 (mem_filter.1 hj).2⟩
  have hqX : 10^60*(3*U₁+1)+U₁+10 ≤ rp.H-rp.q_tip ∧
      (rp.H-rp.q_tip)+(10^60*(3*U₁+1)+U₁+10) ≤ rp.H := by
    have := rd.q1
    have := rp.h_q_ok.2.1
    omega
  have hX' : 10^22*((((3*U₁+3 : ℕ):ℝ))+1)+U₁+1 ≤
      ((10^60*(3*U₁+1)+U₁+10 : ℕ):ℝ) := by
    push_cast
    norm_num
    linarith only [Nat.cast_nonneg (α := ℝ) U₁]
  obtain ⟨ql, hFull, hTip, hMir⟩ := lay4_use P K.K4 hU₁ hL hn₁ hu hs1 hβ hsβ hρ₂ hρ₂β hbu hη.le
    le_rfl hZ (by omega) (by decide) hWr2 K.r1 K.r2 hc le_rfl hX' (Bs := Bs) (oN := N₁) ro hx₁K hTΔ hdz
    hσLo (by omega) hσHi (by omega) hqX rd.q2
    (c₁ := c₁) (q₂ := q₂) (X₂ := X₂) (X₃ := X₃) (Dm := Dm) (NB := NB) (Sc := Sc) (nF := nF)
    (N := N) rfl rd.t3 hc₁ K.x2 K.x3 K.x4 K.x5 hX₃ hX₃T hDH hH4 hFz hDm le_rfl hNB K.x6 K.x7
    hT3 htm (by have := K.l3; omega) hℓb hbT hDT hNT hoT hκ K.r3 K.x1 hzt
  exact lay4_finish hG P hCtN hCt1 hSpread hsh hFull hTip hMir

end LargeTrees.LongChains
