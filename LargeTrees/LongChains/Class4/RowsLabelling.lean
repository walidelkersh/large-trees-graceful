import LargeTrees.LongChains.Class4.LayoutStatement
import LargeTrees.LongChains.Class4.RowUnitCounts
import LargeTrees.LongChains.Hubs.DesignLabels
import LargeTrees.LongChains.Hubs.RowLinks
import LargeTrees.LongChains.Layout.RenameBundles

/-!
# Class 4: the labelling of a tree dealt into rows

**`lay4_use`**: a layout `P : UnitLay`, units with roles `Rol4` and the number conditions give the labelling that `lay4_finish` needs, by `hp4` and `lay4`.
The counts are those of Class 3 (`LongChains/Class3/Finish.lean`); new: links to hubs count as main edges (`card_EdH`), and the frozen units are counted with the row packets to reuse `share_bounds`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

/-- Row packets next to a tilted unit under the start or a frozen unit are first packets of its children. -/
theorem Dsg.Wk.tl_kids {X R Λ Ix C E : Type} {F : UF X} [Fintype X] {mJ : ℕ} {n : ℕ → ℕ} {D : Dsg F R Λ Ix ((j : Fin mJ) × Fin (n j)) C} {K : Fk C E} {s c₀ m' : ℕ} {ct : ℕ → ℤ} {kB : ℕ} (ok : D.Wk K s c₀ m' ct kB)
    {x : X} (hx : D.tl x) (ht : ∀ y, F.up x = some (.inr y) → D.fz y) :
    (univ.filter fun v => F.Nbr (F.pk x 0) v ∧ ∃ c, (D.lay K s c₀ m').mn v c).card ≤ (univ.filter fun y => F.up y = some (.inr x)).card := by
  have a4 : F.pk x 0 = F.lst x := by unfold UF.lst; rw [(ok.tl1 x hx).1]
  have key : ∀ v, (F.Nbr (F.pk x 0) v ∧ ∃ c, (D.lay K s c₀ m').mn v c) → F.up v.1 = some (.inr x) ∧ v = F.pk v.1 0 := by
    rintro v ⟨h | h, c, h2⟩
    · rw [a4] at h; obtain ⟨y, h3, rfl⟩ := UF.par_lst.1 h; exact ⟨h3, rfl⟩
    · exfalso
      rcases h with ⟨x', k, h3, -, h4⟩ | ⟨x', y, h3, rfl, h4⟩
      · have := (UF.pk_inj (F.pos _) h3 h4).2; omega
      · obtain ⟨rfl, -⟩ := UF.pk_inj (F.pos _) (F.pos _) h4
        have h5 : (D.lay K s c₀ m').st (F.lst x') = .z := ok.st_z.2 (.inr ⟨.inl ⟨F.lst x', (ok.fz1 x' (ht x' h3)).1⟩, ht x' h3, .inl rfl⟩)
        rcases h2 with h2 | ⟨γ, σ, h2⟩ <;> rw [h5] at h2 <;> cases h2
  exact card_le_card_of_injOn (fun v => v.1) (fun v hv => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (key v (mem_filter.1 (mem_coe.1 hv)).2).1⟩)) fun v hv w hw h => by
    rw [(key v (mem_filter.1 (mem_coe.1 hv)).2).2, (key w (mem_filter.1 (mem_coe.1 hw)).2).2]; exact congrArg (F.pk · 0) h

set_option maxHeartbeats 6400000 in
/-- **From the layout and the roles of the units to the labelling.** -/
theorem lay4_use {n : ℕ} {G : SimpleGraph (Fin n)} {U₁ T_u u v₀ Δ : ℕ} {ε₃ β ρ₂ X₀ X₁ η : ℝ} {B_lay N₁ W : ℕ} {e b : ℤ} {j₀ : ℕ}
    {rp : UnitRows G kP (tier (j₀+4) (3/8*(1 - (1/10^7)/4)) (3/8*(1 - ρ₂/4))) U₁ T_u u v₀ Δ ε₃ β ρ₂ X₀ X₁ η B_lay N₁ W e b} {L n₁ Zb kB W_row Δt : ℕ} {s ρ : ℝ}
    (P : UnitLay rp L n₁ Zb kB W_row 3 (Δt+7) s ρ) {r yc Kh ℓ o₀ : ℕ} {c zt : ℝ} {B Xm : ℕ} (K4 : Lay4K U₁ kB Δt u s ρ β ρ₂ X₀ X₁ η r W_row yc Kh ℓ o₀ c zt j₀ B Xm)
    -- constants
    (hU₁ : 10^9 ≤ U₁) (hL : L = 108000*1022) (hn₁ : n₁ = 500+14+14*L) (hu : 0 < u) (hs1 : s ≤ 1) (hβ0 : 0 < β) (hsβ : β ≤ s/10^30) (hρ₂0 : 0 < ρ₂) (hρ₂β : ρ₂ ≤ β/1000) (hbu : 3 ≤ β*u) (hη : 0 ≤ η)
    (hBB : B ≤ B_lay) (hZb1 : 1 ≤ Zb) (hT1 : 1 < T_u*(2*W+1)) (hΔ : Δ ≤ 100) (hWr : 2 ≤ W_row) (hr_u : u ≤ r)
    (hr_card : W_row + (9*W_row^2 + 4*v₀*(Fintype.card (SV 500 L) + (Fintype.card (SL 500 L) + 1))) + 3*W_row ≤ r) (hc_st : 10*(2*2^L)^(4*v₀) ≤ c)
    (hyc : 3*U₁ + 3 ≤ yc) (hX' : 10^22*((yc:ℝ)+1) + U₁ + 1 ≤ ((10^60*(3*U₁+1) + U₁ + 10 : ℕ) : ℝ))
    -- roles
    {π : rp.X → ℕ} {Ps Hs w₀ Xt : rp.X → Prop} {Cs : Finset rp.X} {Kc : Option rp.X → Finset rp.X} {σc oN nP nH nX dz Bc Bs : ℕ}
    (ro : Rol4 P.D U₁ rp.c₀ σc rp.H rp.x_sp π Ps Hs w₀ Xt Cs Kc nP nH nX dz Bc ⌈6*(X₁*rp.b')⌉₊) (hx₁K : ∀ t, rp.x₁ ∉ Kc t)
    (hTΔ : ∀ x, P.D.tl x → (univ.filter fun y => rp.U.up y = .inr x).card ≤ Δt) (hdz : 2*((dz:ℝ)*(c*(2*(c/rp.b')))) ≤ zt)
    (hσ : U₁ ≤ σc) (hσo : σc ≤ U₁ + o₀) (hσN : σc ≤ 2*U₁ + 1 + oN) (hoN : oN ≤ o₀)
    (hqX : 10^60*(3*U₁+1) + U₁ + 10 ≤ rp.H - rp.q_tip ∧ (rp.H - rp.q_tip) + (10^60*(3*U₁+1) + U₁ + 10) ≤ rp.H) (hqN : rp.q_tip ≤ N₁)
    -- numbers of `hub_const`
    {c₁ q₂ X₂ X₃ Dm NB Sc nF N : ℕ} (hN : N = N₁ + 2*U₁ + 2) (hTo : rp.T' + oN ≤ 3*rp.b')
    (hc₁ : 20*(N+1) ≤ c₁) (hq₂ : X₂ + N + 2 ≤ 8*c₁*q₂) (hsX : 2*U₁ < X₂) (e1 : 10 ≤ η*X₂) (e2 : 20*((X₂:ℝ) + N) ≤ η/2*((8*c₁ : ℕ)*X₂)) (hX₃ : 2*Dm + N + 1 ≤ X₃) (hX₃T : X₃ + 2 ≤ rp.T') (hDH : 8*Dm + 8*N + 8 ≤ rp.H) (hH4 : 4*U₁ + 8 ≤ rp.H)
    (hnF : Fintype.card P.D.Fz ≤ nF) (hDm : 8*c₁*(q₂ + 50*(nF + (2*nH+1)*((2*nP+2)*3^(2*nH)+1)) + 2) + 800*NB ≤ Dm) (hKh : 2*nH + 1 ≤ Kh)
    (hNB : 256*((Kh+1)^4*(2*(2*ℓ)+6+1))*Bs + 768*((Kh+1)^4*(2*(2*ℓ)+6+1))*⌈6*(X₁*rp.b')⌉₊ < Bs*(NB+1)) (hSc : 4*(N+1) + 8*c₁*(q₂ + 2*3^(2*nH)) + (U₁ + o₀) ≤ Sc) (hSB : Sc + 1 ≤ Bc)
    (hT3 : rp.T' ≤ 3*(u*rp.b')) (htm : 2*⌈6*(X₁*rp.b')⌉₊ + (U₁ + o₀) + 4 ≤ u*rp.b') (hℓ : 0 < ℓ) (hℓb : ℓ ≤ rp.b') (hbT : rp.b' + (U₁ + o₀) ≤ rp.T') (hDT : Dm < rp.T') (hNT : N + 2 < rp.T') (hoT : oN < rp.T') (hκ : (Sc:ℝ)/Bc + 4/ℓ ≤ ρ₂)
    (hrK : 10000*((Kh+1)^4*(2*(2*ℓ)+7))*(Bs+1) ≤ r^2) (hXm : Xm ≤ X₂) (hzt : ((nX + 6*(nP+nH) + 1 : ℕ) : ℝ) ≤ zt*rp.b') :
    ∃ q : (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).P → ℕ, Full rp.H (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).la (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).lb q ∧
      q ((rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).pk rp.x₀ 0) = rp.H - rp.q_tip ∧
      ∀ γ : P.D.G, (∃ σ, q (P.D.sd kP γ σ) + q (P.D.ctr γ) = rp.H ∧ q (P.D.sd kP γ !σ) + q (P.D.ctr γ) + 1 = rp.H) ∨
        ∃ v, γ = .inl v ∧ v.1.1 ∈ (insertNone Cs).biUnion Kc ∧ 0 < q v.1 ∧ ∀ w, q w + q v.1 = rp.H ∨ q w + q v.1 + 1 = rp.H →
          (∃ r, w.1 = P.D.pu r ∧ 8*P.D.Zb+1 ≤ w.2.1 ∧ w.2.1 < 8*P.D.Zb+4) ∨ ∃ v σ, v.1.1 ∈ (insertNone Cs).biUnion Kc ∧ w = P.D.sd kP (.inl v) σ := by
  have hU2 : 2 ≤ U₁ := by omega
  have hLpos : 0 < L := by omega
  letI := P.fA
  let F := rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u
  let nb : ℕ → ℕ := fun j => bn (tier (j₀+4) (3/8*(1 - (1/10^7)/4)) (3/8*(1 - ρ₂/4))) X₀ X₁ (2*U₁) rp.b' j
  let eqB : ((j : Fin rp.mJ) × Fin (nb j)) ≃ Fin rp.K_bun := Fintype.equivOfCardEq (by rw [Fintype.card_sigma, Fintype.card_fin, rp.hKbun_eq]; exact sum_congr rfl fun j _ => Fintype.card_fin _)
  let D := P.D.reB eqB
  have ok : D.Wk kP U₁ rp.c₀ P.m' rp.ct_sp kB := Dsg.reB_wk P.ok
  let Y := D.lay kP U₁ rp.c₀ P.m'
  have hst_g : ∀ p : F.P, Y.st p = .g ↔ (P.D.lay kP U₁ rp.c₀ P.m').st p = .g := Dsg.reB_g P.ok
  have hst_z : ∀ p : F.P, Y.st p = .z ↔ (P.D.lay kP U₁ rp.c₀ P.m').st p = .z := Dsg.reB_z P.ok
  have hst_b : ∀ p : F.P, (∃ r i σ, Y.st p = .b r i σ) ↔ ∃ r i σ, (P.D.lay kP U₁ rp.c₀ P.m').st p = .b r i σ := Dsg.reB_b P.ok
  have hG0_eq : (univ.filter fun p : F.P => Y.st p = .g).card = (univ.filter fun p : F.P => (P.D.lay kP U₁ rp.c₀ P.m').st p = .g).card := congrArg card (filter_congr fun p _ => hst_g p)
  have hS0_eq : (univ.filter fun p : F.P => Y.st p = .z).card = (univ.filter fun p : F.P => (P.D.lay kP U₁ rp.c₀ P.m').st p = .z).card := congrArg card (filter_congr fun p _ => hst_z p)
  have hB_eq : (univ.filter fun p : F.P => ∃ r i σ, Y.st p = .b r i σ).card = (univ.filter fun p : F.P => ∃ r i σ, (P.D.lay kP U₁ rp.c₀ P.m').st p = .b r i σ).card := congrArg card (filter_congr fun p _ => hst_b p)
  have hG0_le : ((univ.filter fun p : F.P => Y.st p = .g).card : ℝ) ≤ 2*β*rp.H := by rw [hG0_eq]; exact P.h_G0_le
  have hS0_le : ((univ.filter fun p : F.P => Y.st p = .z).card : ℝ) ≤ β/10*rp.H := by rw [hS0_eq]; exact P.h_S0_le
  have hrest_hi : (2*P.m' + (univ.filter fun p : F.P => Y.st p = .g).card + (univ.filter fun p : F.P => Y.st p = .z).card + (univ.filter fun p : F.P => ∃ r i σ, Y.st p = .b r i σ).card : ℝ) ≤ 4*β*rp.H := by
    rw [hG0_eq, hS0_eq, hB_eq]; exact P.h_rest_hi
  have ga : Gads D.ctr (D.sd kP) := ok.gads (fun x y h => kP_ok.gap x y (by omega) (by omega)) kP_ok.flt
  have tok : D.tlt.Wk Y F D.ctr (D.sd kP) := Dsg.tokW D ok
  have hhh_ok : ∀ i, D.base (P.hh i) = some (P.cr i) ∧ D.zk (P.hh i) = some i := P.hhh_ok
  have rl := Dsg.rl D ok kP_ok hhh_ok P.hx₁.1 P.hx₁.2.1 (Dsg.reB_gk.2 P.hx₁.2.2.1) P.hx₁.2.2.2.1 P.hx₁.2.2.2.2
  -- names of the packets of a row
  have jvc : ∀ c : Fin rp.K_rows, ∃ f : {p : F.P // D.base p.1 = some c} → Fin W_row, Function.Injective f := fun c => by
    refine exists_inj_le ?_
    rw [Fintype.card_fin, Fintype.card_subtype]
    exact P.hbase_card c
  choose jvf hjvf using jvc
  obtain ⟨jv, hjv'⟩ : ∃ jv : F.P → Fin W_row, ∀ (p : F.P) (c) (h : D.base p.1 = some c), jv p = jvf c ⟨p, h⟩ := by
    refine ⟨fun p => match h : D.base p.1 with
      | none => ⟨0, by omega⟩
      | some c => jvf c ⟨p, h⟩, fun p c h => ?_⟩
    dsimp only; split
    · rename_i h'; exact absurd (h'.symm.trans h) (by simp)
    · rename_i c' h'; obtain rfl := Option.some.inj (h'.symm.trans h); rfl
  have hjv : Nam Y F jv := fun u v c hu hv heq => by
    rw [hjv' u c (ok.lok.base_m hu), hjv' v c (ok.lok.base_m hv)] at heq
    exact congrArg Subtype.val (hjvf c heq)
  obtain ⟨sn, hsn'⟩ : ∃ sn : Fin P.Ix_n → Bool → Fin (2*v₀) × Bool, ∀ i i' e e', sn i e = sn i' e' → (P.hhIx i).2 = (P.hhIx i').2 ∧ e = e' := by
    refine ⟨fun i e => (⟨(P.hhIx i).2.1.1*2 + b2n (P.hhIx i).2.2, by
      have := (P.hhIx i).2.1.2; have := b2n_lt (P.hhIx i).2.2; have := rp.h_v_lt; omega⟩, e), fun i i' e e' heq => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hv := congrArg Fin.val h1
    dsimp only at hv
    have h3 := b2n_lt (P.hhIx i).2.2; have h4 := b2n_lt (P.hhIx i').2.2
    exact ⟨Prod.ext (Fin.ext (by omega)) (b2n_inj (by omega)), h2⟩
  have hsn : ∀ x x' c i i' e e', D.base x = some c → D.base x' = some c → D.zk x = some i → D.zk x' = some i' → sn i e = sn i' e' → i = i' ∧ e = e' := by
    intro x x' c i i' e e' hbx hbx' hzx hzx' heq
    obtain ⟨h1, h2⟩ := hsn' i i' e e' heq
    have hxi : x = P.hh i := ok.zk2 x (P.hh i) i hzx (hhh_ok i).2
    have hxi' : x' = P.hh i' := ok.zk2 x' (P.hh i') i' hzx' (hhh_ok i').2
    have hci : (P.hhIx i).1 = c := by
      rw [← (P.hhh_eq i).2]; exact Option.some.inj ((hhh_ok i).1.symm.trans (hxi ▸ hbx))
    have hci' : (P.hhIx i').1 = c := by
      rw [← (P.hhh_eq i').2]; exact Option.some.inj ((hhh_ok i').1.symm.trans (hxi' ▸ hbx'))
    exact ⟨P.hhIx_inj (Prod.ext (hci.trans hci'.symm) h1), h2⟩
  -- hubs, contacts, forced part
  have ro' : Rol4 D U₁ rp.c₀ σc rp.H rp.x_sp π Ps Hs w₀ Xt Cs Kc nP nH nX dz Bc ⌈6*(X₁*rp.b')⌉₊ :=
    { ro with kc := fun s x hx => let ⟨a, b, c, d⟩ := ro.kc s x hx; ⟨Dsg.reB_gk.2 a, b, c, fun y h => Dsg.reB_gk.2 (d y h)⟩ }
  have hHe := rp.h_even_ok
  have hcon' : ∀ x c, F.up x = some (.inl c) → (c < 0 ∨ (rp.H : ℤ) ≤ c) ∧ -(N : ℤ) ≤ c ∧ c ≤ rp.H + N := fun x c h => by
    obtain ⟨h1, h2, h3⟩ := rp.hct_bd P.ln P.hpos x c h
    have hNle := rp.h_N_le
    exact ⟨h1, by omega, by omega⟩
  have hb0 : 0 < rp.b' := by omega
  have hHM : 20*(u*rp.b') + 2*rp.T' = rp.H := by rw [← mul_assoc]; exact hHe.2.2.2
  have h2N : 2*N < rp.H := by rw [hN]; exact rp.h_q_ok.2.2.2
  have hxN : ∀ i < U₁, rp.x_sp i ≤ N ∨ (rp.H ≤ rp.x_sp i + N ∧ rp.x_sp i ≤ rp.H) := by rw [hN]; exact rp.h_sp_ok.2.2.2.2.2.2.2
  obtain ⟨Ic, hIc⟩ : ∃ Ic, Ic + 2*σc = rp.H := ⟨rp.H - 2*σc, by omega⟩
  obtain ⟨q₀, eHub, tg, supOf, θ₁, G₁, cg, cn, o, y₂, Y₀, Y₁, Y₂, Z₂, h4⟩ := ok.hp4 (jv := jv) (sn := sn) hjv (q := 500) (L := L) (H := rp.H) (N := N) (c₁ := c₁) (q₂ := q₂) (X₀ := 10^60*(3*U₁+1) + U₁ + 10) (X₂ := X₂) (X₃ := X₃) (Dm := Dm) (y := rp.H - rp.q_tip) (σc := σc) (I := rp.I) (Ic := Ic) (M := u*rp.b') (b' := rp.b') (T' := rp.T') (oN := oN) (ℓ := ℓ) (Bs := Bs) (dz := dz)
    (nF := nF) (NB := NB) (Sc := Sc) (Bc := Bc) (Kh := Kh) (η := η) (κu := ρ₂) (γ₀ := .inl ⟨F.pk rp.x₁ 0, P.hx₁.1⟩) ro' (fun v hv t => by rw [← Sum.inl.inj hv]; exact hx₁K t)
    rp.h_sp_ok.1 hH4 rp.h_sp_ok.2.1 rp.h_sp_ok.2.2.1 rp.h_sp_ok.2.2.2.1 rp.h_sp_ok.2.2.2.2.1 hqX rp.h_sp_ok.2.2.2.2.2.2.1 hxN (.inr (by omega)) hcon'
    ⟨by omega, by omega⟩ hc₁ hq₂ hsX hη e1 e2 hX₃ hDH hnF hDm hKh hNB (by omega) hSB rp.h_mJ_ok.1 hIc hσ hσN hHM hT3 (by omega) hℓ hℓb (by omega) hDT hNT hoT hκ
  have ml : ∀ u v c, F.Nbr u v → Y.st u = .z → Y.st v = .m c → D.fz u.1 := by
    obtain ⟨rkF, upF, lwF, fr⟩ := Dsg.lfr ok kP_ok (N := N) h2N hcon' hxN
    intro u v c h1 h2 h3
    obtain ⟨i, h4⟩ := fr.ml u v c h1 h2 h3
    rw [h4]; exact i.2
  -- counts of the row packets
  let Z := Y.bulk D.tlt D.ctr jv sn 500 hLpos
  let cx := Dsg.Wk.cxD D kP U₁ rp.c₀ P.m' 500 L jv sn q₀
  obtain ⟨NH, hNH⟩ : ∃ NH, NH = Fintype.card (HLk (gbOf cx eHub) (fxOf cx eHub)) := ⟨_, rfl⟩
  have hn_eq : D.n₁ = 500 + 14 + 14 * L := P.hn₁.trans hn₁
  have hAn_eq : Fintype.card Z.An = 2 * P.Ix_n := by
    have := Dsg.Wk.card_An D ok kP_ok hLpos hjv hsn hhh_ok hn_eq
    simpa [Fintype.card_fin] using this
  have hrp_ok : ∀ k < P.m', ∃ c, D.base (D.rp k).1 = some c ∧ (D.rp k).2 < D.Zb ∧ 8 * D.Zb < F.len (D.rp k).1 ∧ D.bk P.m' (D.rp k).1 (D.rp k).2 = .re k := fun k hk => by
    obtain ⟨hlg, hbne, h2, hz⟩ := ok.rp1 k hk
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hbne
    exact ⟨c, hc, by omega, lt_of_le_of_lt (by omega : 8*D.Zb ≤ 8*D.Zb + 2*D.n₁ + 6) (ok.ll _ hlg).1, ok.bk_re hk⟩
  have hrp_ok' : ∀ x z k c, D.base x = some c → z < D.Zb → D.bk P.m' x z = .re k → 8 * D.Zb < F.len x ∧ k < P.m' ∧ D.rp k = (x, z) := fun x z k _ _ _ hbk => by
    obtain ⟨hk, hrp⟩ := Dsg.Wk.bk_re' hbk
    have hlg := (ok.rp1 k hk).1
    have hx : x = (D.rp k).1 := (congrArg Prod.fst hrp).symm
    exact ⟨hx ▸ lt_of_le_of_lt (by omega : 8*D.Zb ≤ 8*D.Zb + 2*D.n₁ + 6) (ok.ll _ hlg).1, hk, hrp⟩
  have hnbs : ∀ γ σ u, F.Nbr u (D.sd kP γ σ) → ∀ γ', D.ctr γ' ≠ u := fun γ σ u h => (rl.nbs γ σ u h).1
  obtain ⟨g0, hg0⟩ : ∃ g0, g0 = (univ.filter fun p : F.P => Y.st p = .g).card := ⟨_, rfl⟩
  obtain ⟨s0, hs0'⟩ : ∃ s0, s0 = (univ.filter fun p : F.P => Y.st p = .z).card := ⟨_, rfl⟩
  obtain ⟨bt, hbt⟩ : ∃ bt, bt = (univ.filter fun p : F.P => ∃ r i σ, Y.st p = .b r i σ).card := ⟨_, rfl⟩
  have hpart : Z.nl + (14 * L + 517) * Fintype.card Z.An + 2 * P.m' + g0 + s0 + bt = rp.H := by
    rw [hg0, hs0', hbt]; exact Dsg.Wk.packet_sum D ok kP_ok hLpos hjv hsn hhh_ok hn_eq rfl P.hln_sum rl.cm hrp_ok hrp_ok'
  have hG_lo : 6 * P.m' ≤ g0 := by rw [hg0]; exact (card_g_bounds D ok P.hmn).1
  rw [← hg0] at hG0_le hrest_hi; rw [← hs0'] at hS0_le hrest_hi; rw [← hbt] at hrest_hi
  obtain ⟨f, hf⟩ : ∃ f, f = (univ.filter fun x => D.fz x).card := ⟨_, rfl⟩
  have hf_le : f ≤ s0 := by
    rw [hf, hs0']
    refine card_le_card_of_injOn (fun x => F.pk x 0) (fun x hx => ?_) fun x _ x' _ h => congrArg Sigma.fst h
    have h1 : D.fz x := (mem_filter.1 (mem_coe.1 hx)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, ok.st_z.2 (.inr ⟨.inl ⟨F.pk x 0, (ok.fz1 _ h1).1⟩, h1, .inl rfl⟩)⟩)
  have hEH1 : P.Ix_n + (Fintype.card Z.Ed + NH) ≤ Z.nl + f := by
    have h := (ok.card_EdH ml hjv kP_ok hLpos hsn hhh_ok hn_eq rl.cm hnbs eHub (q₀ := q₀)).1
    rw [Fintype.card_fin] at h; rw [hNH, hf]; convert h
  obtain ⟨bd, hbd⟩ : ∃ bd, bd = (univ.filter fun x : rp.X => D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ D.gk U₁ rp.c₀ y).card := ⟨_, rfl⟩
  have hEH2 : Z.nl ≤ (Fintype.card Z.Ed + NH) + P.Ix_n + g0 + bd := by
    have h := (ok.card_EdH ml hjv kP_ok hLpos hsn hhh_ok hn_eq rl.cm hnbs eHub (q₀ := q₀)).2
    rw [Fintype.card_fin] at h; rw [hNH, hg0, hbd]; convert h
  have hIxnl : P.Ix_n ≤ Z.nl := by
    have h := (Dsg.Wk.card_Ed_bounds D ok kP_ok hLpos hjv hsn hhh_ok hn_eq rl.cm hnbs).1
    rw [Fintype.card_fin] at h; exact (Nat.le_add_right _ _).trans h
  have hH0 : (0:ℝ) < rp.H := by exact_mod_cast (by omega : 0 < rp.H)
  have hβH : 0 < β*rp.H := mul_pos hβ0 hH0
  have hbd_le : (bd : ℝ) ≤ 2*β*rp.H := by
    have h1 : bd ≤ (univ.filter fun x => rp.base x = none).card*(Δ+1) := by
      rw [hbd]; refine le_trans (card_le_card fun x hx => ?_) (P.gk_kids hT1)
      obtain ⟨a, y, b, c⟩ := (mem_filter.1 hx).2; exact mem_filter.2 ⟨mem_univ _, a, y, b, Dsg.reB_gk.1 c⟩
    have h2 := filter_card_add_filter_neg_card_eq_card (s := univ.filter fun x => rp.base x = none) fun x => T_u*(2*W+1) ≤ (rp.U.C x).length
    rw [filter_filter, filter_filter] at h2
    have h3 := rp.h_nonrow_lg_pkts; have h4 := rp.h_nonrow_sh_units
    have h5 : ((univ.filter fun x : rp.X => T_u * (2 * W + 1) ≤ (rp.U.C x).length ∧ rp.base x = none).card : ℝ)*7 ≤ 0.09*β*rp.H := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h3
      have : (0:ℝ) ≤ T_u := Nat.cast_nonneg _
      linarith only [this]
    have h6 : ((univ.filter fun x => rp.base x = none).card : ℝ) ≤ 0.0131*β*rp.H := by
      have h7 : (univ.filter fun x => rp.base x = none).card = (univ.filter fun x : rp.X => T_u * (2 * W + 1) ≤ (rp.U.C x).length ∧ rp.base x = none).card + (univ.filter fun x : rp.X => ¬ (T_u * (2 * W + 1) ≤ (rp.U.C x).length) ∧ rp.base x = none).card := by
        rw [← h2]; congr 1 <;> exact congrArg card (filter_congr fun x _ => and_comm)
      rw [h7]; push_cast; linarith only [h4, h5, hβH]
    have h8 : (bd:ℝ) ≤ (univ.filter fun x => rp.base x = none).card*((Δ:ℝ)+1) := by exact_mod_cast h1
    have h9 : ((Δ:ℝ)+1) ≤ 101 := by exact_mod_cast (by omega : Δ+1 ≤ 101)
    have h10 := mul_le_mul h6 h9 (by positivity) (by positivity)
    linarith only [h8, h10, hβH]
  have hAn2 : (Fintype.card Z.An : ℝ) = 2 * P.Ix_n := by exact_mod_cast hAn_eq
  have hsh := share_bounds (u := u) (b' := rp.b') (T' := rp.T') (H := rp.H) (L := L) (An := Fintype.card Z.An) (nl := Z.nl + f) (Ed := Fintype.card Z.Ed + NH) (m' := P.m') (G₀ := g0) (S₀c := s0 - f) (Btot := bt)
    hu hb0 hHe.2.2.2 hHe.2.2.1 hs1 hβ0 hsβ hρ₂0 hρ₂β hbu (by omega) (by rw [hAn_eq]; exact P.h_An_lo) (by rw [hAn_eq]; exact P.h_An_hi) P.h_m_lo hG_lo
    (by have h : ((s0 - f : ℕ) : ℝ) ≤ s0 := by exact_mod_cast Nat.sub_le _ _
        linarith only [h, hrest_hi])
    (by have h : ((P.Ix_n + (Fintype.card Z.Ed + NH) : ℕ) : ℝ) ≤ (Z.nl + f : ℕ) := by exact_mod_cast hEH1
        push_cast at h ⊢; linarith only [h, hAn2])
    (by have h : ((Z.nl : ℕ) : ℝ) ≤ ((Fintype.card Z.Ed + NH) + P.Ix_n + g0 + bd : ℕ) := by exact_mod_cast hEH2
        have h1 : (f:ℝ) ≤ s0 := by exact_mod_cast hf_le
        push_cast at h ⊢; linarith only [h, h1, hAn2, hG0_le, hS0_le, hbd_le, hβH])
  have hsh2 := share_bounds (u := u) (b' := rp.b') (T' := rp.T') (H := rp.H) (L := L) (An := Fintype.card Z.An) (nl := Z.nl) (Ed := Z.nl - P.Ix_n) (m' := P.m') (G₀ := g0) (S₀c := s0) (Btot := bt)
    hu hb0 hHe.2.2.2 hHe.2.2.1 hs1 hβ0 hsβ hρ₂0 hρ₂β hbu hpart (by rw [hAn_eq]; exact P.h_An_lo) (by rw [hAn_eq]; exact P.h_An_hi) P.h_m_lo hG_lo hrest_hi
    (by rw [Nat.cast_sub hIxnl]; linarith only [hAn2]) (by rw [Nat.cast_sub hIxnl]; linarith only [hAn2, hβH])
  -- `lay4`
  obtain ⟨θ, hθ1, hθ2, hθe⟩ := P.h_g_row_def
  have hM : ((20*u*rp.b' : ℕ) : ℝ) = 20*(u:ℝ)*(rp.b':ℝ) := by push_cast; ring
  have hM0 : (0:ℝ) < ((20*u*rp.b' : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 20*u*rp.b')
  have hV1 : (Fintype.card (Z.V 1) : ℝ) ≤ 2/10^4*(20*u*rp.b') := by
    have h1 : Fintype.card (Z.V 1) ≤ (univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card*Zb := by
      have h := Dsg.Wk.card_V1_le (sn := sn) (q := 500) D ok kP_ok hLpos hjv
      exact (by convert h : Fintype.card (Z.V 1) ≤ (univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card*D.Zb).trans_eq (congrArg ((univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card * ·) P.hZb)
    exact (Nat.cast_le.2 h1).trans P.h_V1_le
  have hNH20 : 20*(NH:ℝ) ≤ u*rp.b' := by
    have h1 : NH ≤ 2*(univ.filter fun x => D.base x ≠ none).card := by have h := ok.cx_all (q := 500) (L := L) (jv := jv) (sn := sn) (q₀ := q₀) ml eHub; rw [hNH]; convert h
    have h2 : (univ.filter fun x => D.base x ≠ none).card ≤ 2*(univ.filter fun x : rp.X => P.D.lg x ∧ P.D.base x ≠ none).card := by
      have h3 := rp.row_card
      have h4 : (univ.filter fun x => T_u*(2*W+1) ≤ (rp.U.C x).length ∧ rp.base x ≠ none).card = (univ.filter fun x : rp.X => P.D.lg x ∧ P.D.base x ≠ none).card := congrArg card (filter_congr fun x _ => by rw [P.hDlg, P.hDbase])
      have h5 : (univ.filter fun x => D.base x ≠ none).card = (univ.filter fun x => rp.base x ≠ none).card := congrArg card (filter_congr fun x _ => by show P.D.base x ≠ none ↔ _; rw [P.hDbase])
      rw [h5, ← h4]; exact h3
    have h3 : NH ≤ 4*((univ.filter fun x : rp.X => P.D.lg x ∧ P.D.base x ≠ none).card*Zb) := (h1.trans (Nat.mul_le_mul_left 2 h2)).trans (by have := Nat.le_mul_of_pos_right (univ.filter fun x : rp.X => P.D.lg x ∧ P.D.base x ≠ none).card hZb1; omega)
    have h4 : (NH:ℝ) ≤ 4*(((univ.filter fun x : rp.X => P.D.lg x ∧ P.D.base x ≠ none).card*Zb : ℕ) : ℝ) := by exact_mod_cast h3
    have h5 : (0:ℝ) ≤ u*rp.b' := by positivity
    linarith only [h4, P.h_V1_le, h5]
  have hcSt : Fintype.card (Fin (2*v₀) × Bool) = 4*v₀ := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hcEM : Fintype.card (EM (Fin W_row)) = 9*W_row^2 := by
    simp only [EM, Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; ring
  have htS : Y.st (F.pk F.x₀ 0) = .z := ok.st_z.2 (.inl (.inl rfl))
  have hc0 : 0 ≤ c := le_trans (by positivity) hc_st
  let Lg : F.P → Prop := fun w => (∃ r, w.1 = P.D.pu r ∧ 8*P.D.Zb+1 ≤ w.2.1 ∧ w.2.1 < 8*P.D.Zb+4) ∨ ∃ v σ, v.1.1 ∈ (insertNone Cs).biUnion Kc ∧ w = P.D.sd kP (.inl v) σ
  have LgA : ∀ d z σ, tg d = some z → Lg (D.sd kP (cg z) σ) := fun d z σ h => by
    obtain ⟨v, hv, hvC⟩ := h4.c5 d z h
    exact .inr ⟨v, σ, hvC, by rw [hv]; exact Dsg.reB_sd _ σ⟩
  have hpuL : ∀ r, 8*D.Zb + 2*D.n₁ + 6 < F.len (D.pu r) := fun r => (ok.ll _ (ok.pu1 r).1).1
  have LgB : ∀ r i, Lg (paV F D.pu (fun _ => 8*D.Zb+1) r i none) := fun r i => by
    have h1 := hpuL r
    have h2 : pps i ≤ 2 := by rcases i with _ | _ | _ <;> decide
    refine .inl ⟨eqB r, rfl, ?_, ?_⟩
    · show 8*D.Zb+1 ≤ min (8*D.Zb+1 + pps i) (F.len (D.pu r) - 1); omega
    · show min (8*D.Zb+1 + pps i) (F.len (D.pu r) - 1) < 8*D.Zb+4; omega
  have hE1 : ∀ k : ℕ, k = 2*P.Ix_n → ((6*(rp.K_rows*P.g_row) : ℕ):ℝ)*θ = 28*L*k := fun k hk => by rw [hk, ← hθe]; congr 2; ring
  have hdiv : ∀ x : ℝ, x = x/((20*u*rp.b' : ℕ):ℝ)*(20*(u:ℝ)*(rp.b':ℝ)) := fun x => by rw [← hM, div_mul_cancel₀ _ hM0.ne']
  obtain ⟨q, w1, w2, w3, w4⟩ := K4 (b' := rp.b') (T' := rp.T') (H := rp.H) (I := rp.I) (Ic := Ic) (σc := σc) (oN := oN) (mJ := rp.mJ) (N := N) (m' := P.m') (G₀ := g0) (nS := s0) (X' := 10^60*(3*U₁+1) + U₁ + 10) (X₂ := X₂) (X₃ := X₃) (L := L) (g := rp.K_rows*P.g_row) (y₂ := y₂) (Bs := Bs) (θ₁ := θ₁) (G₁ := G₁) (θ := θ)
    (a₀ := Fintype.card Z.An/((20*u*rp.b' : ℕ):ℝ)) (D := ((Fintype.card Z.Ed + NH : ℕ):ℝ)/((20*u*rp.b' : ℕ):ℝ)) (lam := (Z.nl:ℝ)/((20*u*rp.b' : ℕ):ℝ)) (Vs := (Fintype.card (Z.V 1):ℝ)/((20*u*rp.b' : ℕ):ℝ)) (κu := ρ₂) (Eu := 2)
    (hBB.trans hHe.1) hHe.2.1 hTo hHe.2.2.2 rp.h_mJ_ok.1 hIc hσ hσo hoN rp.h_mJ_ok.2.1 rp.h_mJ_ok.2.2.1 rp.h_mJ_ok.2.2.2 (by rw [hN]; exact rp.h_q_ok.2.2.1) hL
    (F := F) (Y := Y) (T := D.tlt) (ctr := D.ctr) (sd := D.sd kP) (jv := jv) (sn := sn) hLpos (Z := Z) rfl (S₀ := univ.filter fun v : F.P => Y.st v = .z) (q₀ := q₀) (cx := cx) (eHub := eHub) (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by intro h; cases h)
    hθ1 hθ2 (hE1 _ (by convert hAn_eq)) (by refine Eq.trans ?_ (hdiv _); congr!) (by refine Eq.trans ?_ (hdiv _); rw [hNH]; push_cast; congr!) (hdiv _) (by refine Eq.trans ?_ (hdiv _); congr!)
    hsh.2.2.2.1 hsh.2.2.2.2.1 hsh2.2.2.2.2.2.1 hsh2.2.2.2.2.2.2.1 hsh.2.2.2.2.2.2.2.1 hsh.2.2.2.2.2.2.2.2 (by rw [div_le_iff₀ hM0, hM]; exact hV1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
    (by rw [Fintype.card_fin]; exact rp.h_Krows_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr_u) (Nat.cast_nonneg _))) (by rw [hcSt]; exact hc_st) (by rw [hcSt, hcEM, Fintype.card_fin]; exact hr_card)
    rfl (by rw [← hNH]; exact hNH20) hrK h4.r1 h4.r2 h4.r3 (fun v ρ e h h' => ok.cx_k ml hjv h h') h4.r5
    (fun e he => le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h4.r6 e he)) (by positivity)) (by norm_num)) hdz)
    P.h_m_lo P.h_m_hi hG0_le hS0_le (by rw [Fintype.card_fin]; exact P.h_Ix_lo) (by rw [Fintype.card_fin]; exact P.h_Ix_hi) hX' hρ₂0.le le_rfl (by norm_num) (by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 2*10^7 ≤ U₁))
    P.hln_sum hcon' ga ok.lok tok hn_eq (pu := D.pu) (po := fun _ => 8*D.Zb+1) (fun r => ⟨Nat.le_add_left 1 _, by have h1 := hpuL r; show 8*D.Zb+1+3 ≤ F.len (D.pu r); omega⟩) (fun r r' h => .inl (ok.pu2 r r' h))
    rl.toPath hjv hsn P.htq_card (fun β => (P.htl_card β).trans (by ring))
    (fun x hx => by
      have hz : ∀ y, F.up x = some (.inr y) → D.fz y := fun y hy => by
        rcases ro.tc x hx with ⟨c, h⟩ | ⟨y', h, h'⟩
        · rw [h] at hy; cases hy
        · rw [h] at hy; cases hy; exact (ro.frz y (.inr (.inr (h'.imp id And.left)))).1
      have h9 := ok.tl_kids hx hz
      have h10 : (univ.filter fun y => F.up y = some (.inr x)).card ≤ Δt := (card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, (rp.U.uf_inr.1 (mem_filter.1 hy).2).2⟩).trans (hTΔ x hx)
      exact (by convert h9 : _ ≤ (univ.filter fun y => F.up y = some (.inr x)).card).trans h10)
    (fun c => by convert P.hbase_card c) hg0.ge
    h4.t1 h4.t2 h4.t3 h4.t4 (fun lo hi h1 h2 => h4.t5 lo hi h1 (Nat.cast_le.1 (h2.trans (Nat.le_ceil _)))) h4.t6 h4.t7 h4.c1 h4.c2 h4.c3 h4.c4 (Lg := Lg) LgA LgB
    rfl htS P.h_x0_len h4.fst (by have := h4.y1; omega) h4.y1s hXm hX₃T h4.y2 ((Nat.cast_le.2 h4.z2).trans hzt) hs0'.ge h4.mir
  refine ⟨q, w1, (w2 _ (mem_filter.2 ⟨mem_univ _, htS⟩)).trans h4.tip, fun γ => ?_⟩
  by_cases h : ∃ d z, tg d = some z ∧ cg z = γ
  · obtain ⟨d, z, h1, rfl⟩ := h
    rcases w4 d z h1 with ⟨σ, a, b⟩ | ⟨a, b⟩
    · refine .inl ⟨σ, ?_⟩
      rw [← Dsg.reB_ctr (e := eqB), ← Dsg.reB_sd (e := eqB), ← Dsg.reB_sd (e := eqB)]; exact ⟨a, b⟩
    · obtain ⟨v, hv, hvC⟩ := h4.c5 d z h1
      have h2 : D.ctr (cg z) = v.1 := by rw [hv]; rfl
      rw [h2] at a
      obtain ⟨t, h3, -⟩ := h4.t2 d z h1
      exact .inr ⟨v, hv, hvC, by omega, fun w hw => b w (by rwa [a] at hw)⟩
  · obtain ⟨σ, a, b⟩ := w3 γ fun d z h1 h2 => h ⟨d, z, h1, h2⟩
    refine .inl ⟨σ, ?_⟩
    rw [← Dsg.reB_ctr (e := eqB), ← Dsg.reB_sd (e := eqB), ← Dsg.reB_sd (e := eqB)]; exact ⟨a, b⟩

end LargeTrees.LongChains
