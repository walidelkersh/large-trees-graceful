import LargeTrees.LongChains.Class4.PathRows
import LargeTrees.LongChains.Contacts.GracefulWithLatePackets
import LargeTrees.LongChains.Layout.FromRows

/-!
# Class 4: from a labelled layout to a graceful tree

`UnitLay.Str`: packets that may stand next to a contact without a gadget: the path rows and the side packets of the contacts `Ct`.
**`lay4_finish`**: a labelling in which every gadget is in place, except contacts whose neighbouring labels belong to `Str`, makes the tree graceful (`USplit.graceful_late`).

Up to `P.sq` units with reserved packets are attached to a row (`UnitLay.Spread.row`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {kq : ℕ → ℝ} {U₁ T_u u v₀ Δ : ℕ}
    {ε₃ β ρ₂ X₀ X₁ η : ℝ} {B_lay N₁ W : ℕ} {e b : ℤ} {rp : UnitRows G kP kq U₁ T_u u v₀ Δ ε₃ β ρ₂ X₀ X₁ η B_lay N₁ W e b}
    {L n₁ Zb kB W_row kt κ : ℕ} {s ρ : ℝ}

/-- Packets of the path rows and side packets of the contacts `Ct`. -/
def UnitLay.Str (P : UnitLay rp L n₁ Zb kB W_row kt κ s ρ) (Ct : Finset rp.X) (w : (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).P) : Prop :=
  (∃ r, w.1 = P.D.pu r ∧ 8*P.D.Zb+1 ≤ w.2.1 ∧ w.2.1 < 8*P.D.Zb+4) ∨ ∃ v σ, v.1.1 ∈ Ct ∧ w = P.D.sd kP (.inl v) σ

private theorem late_crG {V X Γ : Type} [DecidableEq Γ] {keep : Γ → Prop}
    [DecidablePred keep] (own : V → X) (ctr : Γ → V) (sd : Γ → Bool → V)
    (S : Finset Γ) (hS : ∀ γ ∈ S, keep γ) (T : Finset X) :
    crG own (fun γ : Subtype keep => ctr γ.1) (fun γ => sd γ.1) (S.subtype keep) T =
      crG own ctr sd S T := by
  classical
  unfold crG
  let cross (γ : Γ) := ∃ σ, ¬ (own (ctr γ) ∈ T ↔ own (sd γ σ) ∈ T)
  change ((S.subtype keep).filter fun γ => cross γ.1).card = (S.filter cross).card
  have he : (S.subtype keep).filter (fun γ => cross γ.1) = (S.filter cross).subtype keep := by
    ext γ
    simp only [mem_filter, mem_subtype]
  rw [he, card_subtype, filter_true_of_mem fun γ hγ => hS γ (mem_filter.1 hγ).1]

private theorem late_wide {V X Γ : Type} [DecidableEq Γ] {keep : Γ → Prop}
    [DecidablePred keep] {own : V → X} {sh : X → Prop} {ctr : Γ → V} {sd : Γ → Bool → V}
    {S : Finset Γ} (hS : ∀ γ ∈ S, keep γ) (h : Wide own sh ctr sd S) :
    Wide own sh (fun γ : Subtype keep => ctr γ.1) (fun γ => sd γ.1) (S.subtype keep) := by
  refine ⟨fun γ hγ => h.ord γ.1 (mem_subtype.1 hγ), ?_⟩
  intro T hT hne hout
  rw [late_crG own ctr sd S hS]
  exact h.con T hT hne hout

private theorem late_keeps_wide {V X Γ : Type} {keep : Γ → Prop}
    {own : V → X} {sh : X → Prop} {ctr : Γ → V} {sd : Γ → Bool → V}
    {S : Finset Γ} (h : Wide own sh ctr sd S)
    (hd : ∀ γ, ¬ keep γ → sh (own (ctr γ))) :
    ∀ γ ∈ S, keep γ := fun γ hm =>
  Classical.byContradiction fun hg => (h.ord γ hm).1 (hd γ hg)

private theorem late_disjoint {Γ : Type} [DecidableEq Γ] (keep : Γ → Prop)
    [DecidablePred keep] {S T : Finset Γ} (h : Disjoint S T) :
    Disjoint (S.subtype keep) (T.subtype keep) :=
  disjoint_left.2 fun _ hs ht => disjoint_left.1 h (mem_subtype.1 hs) (mem_subtype.1 ht)

private theorem late_extra {V X Γ : Type} [Fintype Γ] {keep : Γ → Prop}
    [DecidablePred keep] (W : ℤ) (own : V → X) (sh : X → Prop) (d : X → ℤ)
    (ctr : Γ → V) (sd : Γ → Bool → V) (ga : Gads ctr sd)
    (drop : ∀ γ, ¬ keep γ → sh (own (ctr γ)) ∧ d (own (ctr γ)) = 0) (v : V)
    [Decidable (∃ γ σ, ¬ keep γ ∧ sd γ σ = v)] :
    extra W own sh d ctr sd v =
      extra W own sh d (fun γ : Subtype keep => ctr γ.1) (fun γ => sd γ.1) v +
        if ∃ γ σ, ¬ keep γ ∧ sd γ σ = v then W else 0 := by
  classical
  let S := (univ : Finset (Γ × Bool)).filter fun z => sd z.1 z.2 = v ∧ sh (own (ctr z.1))
  let w (z : Γ × Bool) := W - d (own (ctr z.1))
  let S' := (univ : Finset (Subtype keep × Bool)).filter
    fun z => sd z.1.1 z.2 = v ∧ sh (own (ctr z.1.1))
  let emb : Subtype keep × Bool ↪ Γ × Bool :=
    ⟨fun z => (z.1.1, z.2), fun z z' h =>
      Prod.ext (Subtype.ext (congrArg (Prod.fst : Γ × Bool → Γ) h)) (congrArg (Prod.snd : Γ × Bool → Bool) h)⟩
  have hm : S'.map emb = S.filter (fun z => keep z.1) := by
    ext z
    simp only [mem_map, S, S', mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨g, σ⟩, hg, rfl⟩
      exact ⟨hg, g.2⟩
    · intro hz
      exact ⟨(⟨z.1, hz.2⟩, z.2), hz.1, rfl⟩
  have hKeep : ∑ z ∈ S.filter (fun z => keep z.1), w z = ∑ z ∈ S', w (emb z) := by
    rw [← hm, sum_map]
  have hDrop : ∑ z ∈ S.filter (fun z => ¬ keep z.1), w z =
      if ∃ γ σ, ¬ keep γ ∧ sd γ σ = v then W else 0 := by
    by_cases h : ∃ γ σ, ¬ keep γ ∧ sd γ σ = v
    · rw [if_pos h]
      obtain ⟨γ, σ, hg, hv⟩ := h
      have hMem : (γ, σ) ∈ S.filter (fun z => ¬ keep z.1) :=
        mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hv, (drop γ hg).1⟩, hg⟩
      rw [sum_eq_single_of_mem (γ, σ) hMem]
      · exact sub_eq_self.2 (drop γ hg).2
      · intro z hz hn
        have he := (mem_filter.1 (mem_filter.1 hz).1).2.1
        obtain ⟨h1, h2⟩ := ga.sinj _ _ _ _ (he.trans hv.symm)
        exact (hn (Prod.ext h1 h2)).elim
    · rw [if_neg h]
      exact sum_eq_zero fun z hz => (h ⟨z.1, z.2, (mem_filter.1 hz).2,
        (mem_filter.1 (mem_filter.1 hz).1).2.1⟩).elim
  change (∑ z ∈ S, w z) = (∑ z ∈ S', w (emb z)) + _
  rw [← hKeep, ← hDrop]
  exact (sum_filter_add_sum_filter_not S (fun z => keep z.1) w).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- **From the labelled layout to the graceful tree.** -/
theorem lay4_finish (hG : G.IsTree) (P : UnitLay rp L n₁ Zb kB W_row kt κ s ρ) {Ct : Finset rp.X} (hCtN : Ct ⊆ rp.N_all)
    (hCt1 : ∀ x ∈ Ct, (rp.U.C x).length = 1) (sp : P.Spread Ct) (hs : Shifts W e b)
    {q : (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).P → ℕ}
    (full : Full rp.H (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).la (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).lb q)
    (tip : q ((rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).pk rp.x₀ 0) = rp.H - rp.q_tip)
    (mir : ∀ γ : P.D.G, (∃ σ, q (P.D.sd kP γ σ) + q (P.D.ctr γ) = rp.H ∧ q (P.D.sd kP γ !σ) + q (P.D.ctr γ) + 1 = rp.H) ∨
      ∃ v, γ = .inl v ∧ v.1.1 ∈ Ct ∧ 0 < q v.1 ∧ ∀ w, q w + q v.1 = rp.H ∨ q w + q v.1 + 1 = rp.H → P.Str Ct w) :
    Graceful G := by

  classical
  letI : Fintype P.A_ty := P.fA
  let F := rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u
  let D := P.D
  let Short := {v : F.P // ¬ D.lg v.1}
  let sh (x : rp.X) := ¬ D.lg x
  let d (x : rp.X) := shD (rp.U.C x).length
  let Str := P.Str Ct
  let live (γ : D.G) := ∃ σ, q (D.sd kP γ σ) + q (D.ctr γ) = rp.H ∧
    q (D.sd kP γ !σ) + q (D.ctr γ) + 1 = rp.H
  let Γ := Subtype live
  let ctr (γ : Γ) := D.ctr γ.1
  let sd (γ : Γ) := D.sd kP γ.1
  let Lt (x : rp.X) := ∃ v : Short, v.1.1 = x ∧ ¬ live (.inl v)
  have dropped (γ : D.G) (h : ¬ live γ) :
      ∃ v : Short, γ = .inl v ∧ v.1.1 ∈ Ct ∧ 0 < q v.1 ∧
        ∀ w, q w + q v.1 = rp.H ∨ q w + q v.1 + 1 = rp.H → Str w :=
    (mir γ).resolve_left h
  have hCtBase (x : rp.X) (hx : x ∈ Ct) : D.base x = none := by
    rw [P.hDbase, rp.hbase_def, rp.hbase_all_excl x]
    rw [rp.hXexcl_def]
    exact mem_union_right _ (mem_union_right _ (hCtN hx))
  have hCtSpec (v : Short) (hv : v.1.1 ∈ Ct) : d v.1.1 = 0 ∧ F.len v.1.1 = 1 := by
    have hLen : ((rp.U.C v.1.1).length : ℤ) = 1 := by exact_mod_cast hCt1 _ hv
    rcases P.hsh_spec v.1.1 v.2 with h | h
    · exact ⟨h.1, h.2.1⟩
    · omega
  have hLt (x : rp.X) (hx : Lt x) : sh x := by
    obtain ⟨v, rfl, _⟩ := hx
    exact v.2
  have hLtSpec {v : F.P} (hv : Lt v.1) :
      ∃ z : Short, z.1 = v ∧ ¬ live (.inl z) := by
    obtain ⟨z, hz, hNot⟩ := hv
    obtain ⟨y, hy, hCt, _⟩ := dropped (.inl z) hNot
    obtain rfl := Sum.inl.inj hy
    have h1 := (hCtSpec z hCt).2
    refine ⟨z, ?_, hNot⟩
    exact (Dsg.pk_one h1 rfl).trans (Dsg.pk_one h1 hz.symm).symm
  have hHd (γ : D.G) : D.hd γ := fun ⟨_, c, _⟩ => c.elim
  have hSideUnit (γ : D.G) (σ : Bool) : (D.sd kP γ σ).1 = (D.ho γ).1 := by
    rw [Dsg.sd_h (hHd γ)]
    rfl
  have ga : Gads D.ctr (D.sd kP) :=
    P.ok.gads (fun x _ _ => x.1.elim) kP_ok.flt
  have ga' : Gads ctr sd :=
    ⟨fun _ _ h => Subtype.ext (ga.inj h), fun γ σ γ' σ' h => by
        obtain ⟨h1, h2⟩ := ga.sinj γ.1 σ γ'.1 σ' h
        exact ⟨Subtype.ext h1, h2⟩,
      fun γ γ' σ => ga.cs γ.1 γ'.1 σ⟩
  have hCtrs (v : F.P) (hv : sh v.1) (ht : ¬ Lt v.1) : ∃ γ : Γ, ctr γ = v := by
    let z : Short := ⟨v, hv⟩
    have hl : live (.inl z) := Classical.byContradiction fun h => ht ⟨z, rfl, h⟩
    exact ⟨⟨.inl z, hl⟩, rfl⟩
  have hLtc (γ : Γ) : ¬ Lt (ctr γ).1 := by
    intro h
    obtain ⟨z, hz, hl⟩ := hLtSpec h
    have he : (.inl z : D.G) = γ.1 := ga.inj hz
    exact hl (he ▸ γ.2)
  have hStr (v : F.P) (hv : Str v) : D.lg v.1 ∧ D.base v.1 = none := by
    rcases hv with ⟨r, hr, _⟩ | ⟨z, σ, hz, rfl⟩
    · rw [hr]
      exact ⟨(P.ok.pu1 r).1, (P.ok.pu1 r).2.1⟩
    · exact ⟨P.ok.side_lg _ _, (hSideUnit (.inl z) σ).symm ▸
        P.ok.hn z (hCtBase _ hz) (hHd _)⟩
  have hLate0 (v : F.P) (hv : Lt v.1) : 0 < q v := by
    obtain ⟨z, rfl, hz⟩ := hLtSpec hv
    obtain ⟨y, hy, _, hpos, _⟩ := dropped (.inl z) hz
    obtain rfl := Sum.inl.inj hy
    exact hpos
  have hLate (v w : F.P) (hv : Lt v.1)
      (hw : q w + q v = rp.H ∨ q w + q v + 1 = rp.H) : ¬ sh w.1 ∧ Str w := by
    obtain ⟨z, rfl, hz⟩ := hLtSpec hv
    obtain ⟨y, hy, _, _, hres⟩ := dropped (.inl z) hz
    obtain rfl := Sum.inl.inj hy
    exact ⟨not_not.2 (hStr w (hres w hw)).1, hres w hw⟩
  let Λ (k : Bool) := (D.Λk k).subtype live
  have hOldWide (k : Bool) : Wide (fun v : F.P => v.1) sh D.ctr (D.sd kP) (D.Λk k) :=
    P.net.wide P.ok P.hσ P.hτ P.hφ P.hp_inj (by decide) P.hnB (by decide) k
  have hDroppedShort (γ : D.G) (h : ¬ live γ) : sh (D.ctr γ).1 := by
    obtain ⟨z, rfl, _⟩ := dropped γ h
    exact z.2
  have hΛ (k : Bool) : ∀ γ ∈ D.Λk k, live γ :=
    late_keeps_wide (hOldWide k) hDroppedShort
  have hWide (k : Bool) : Wide (fun v : F.P => v.1) sh ctr sd (Λ k) :=
    late_wide (hΛ k) (hOldWide k)
  have hDisj : Disjoint (Λ true) (Λ false) := late_disjoint live (Dsg.Λk_disj (D := D))

  -- The spread bounds apply to all reserved sides, including those of placed contacts.
  let pathPackets (i : rp.X) := (univ : Finset F.P).filter fun w =>
    w.1 = i ∧ ∃ r, w.1 = D.pu r ∧ 8*D.Zb+1 ≤ w.2.1 ∧ w.2.1 < 8*D.Zb+4
  let sideKeys (i : rp.X) :=
    ((univ : Finset Short).filter fun z => z.1.1 ∈ Ct ∧ (D.ho (.inl z)).1 = i) ×ˢ
      (univ : Finset Bool)
  let sidePackets (i : rp.X) := (sideKeys i).image fun z => D.sd kP (.inl z.1) z.2
  have hPathCard (i : rp.X) : (pathPackets i).card ≤ 3 := by
    refine (card_le_card_of_injOn (t := Ico (8*D.Zb+1) (8*D.Zb+4))
      (fun w : F.P => w.2.1) ?_ ?_).trans (by rw [Nat.card_Ico]; omega)
    · intro w hw
      obtain ⟨_, r, _, h1, h2⟩ := (mem_filter.1 (mem_coe.1 hw)).2
      exact mem_coe.2 (mem_Ico.2 ⟨h1, h2⟩)
    · intro v hv w hw he
      have h1 := (mem_filter.1 (mem_coe.1 hv)).2.1
      have h2 := (mem_filter.1 (mem_coe.1 hw)).2.1
      exact (UF.pk_self v).symm.trans
        ((congrArg₂ F.pk (h1.trans h2.symm) he).trans (UF.pk_self w))
  have hSideCard (i : rp.X) : (sidePackets i).card ≤ 4 := by
    refine card_image_le.trans ?_
    rw [show sideKeys i = _ from rfl, card_product, card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_right 2 (sp.two i)
  have hSideMem {z : Short} {σ : Bool} {i : rp.X}
      (hz : z.1.1 ∈ Ct) (hi : (D.sd kP (.inl z) σ).1 = i) :
      D.sd kP (.inl z) σ ∈ sidePackets i := by
    have hKey : (z, σ) ∈ sideKeys i := by
      refine mem_product.2 ⟨?_, mem_univ _⟩
      exact mem_filter.2 ⟨mem_univ _, hz, (hSideUnit (.inl z) σ).symm.trans hi⟩
    exact mem_image_of_mem (fun p : Short × Bool => D.sd kP (.inl p.1) p.2) hKey
  let nStr (i : rp.X) := (univ.filter fun w : F.P => w.1 = i ∧ Str w).card
  let lostSide (w : F.P) := ∃ γ σ, ¬ live γ ∧ D.sd kP γ σ = w
  let nLost (i : rp.X) := (univ.filter fun w : F.P => w.1 = i ∧ lostSide w).card
  have hLostSide (w : F.P) (hw : lostSide w) :
      ∃ (z : Short) (σ : Bool), z.1.1 ∈ Ct ∧ D.sd kP (.inl z) σ = w := by
    obtain ⟨γ, σ, hl, rfl⟩ := hw
    obtain ⟨z, rfl, hz, _⟩ := dropped γ hl
    exact ⟨z, σ, hz, rfl⟩
  have hNStr (i : rp.X) : nStr i ≤ 7 := by
    apply (card_le_card (t := pathPackets i ∪ sidePackets i) ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add (hPathCard i) (hSideCard i)))
    intro w hw
    obtain ⟨hi, hr | ⟨z, σ, hz, rfl⟩⟩ := (mem_filter.1 hw).2
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hi, hr⟩)
    · exact mem_union_right _ (hSideMem hz hi)
  have hNLost (i : rp.X) : nLost i ≤ 4 := by
    refine (card_le_card (t := sidePackets i) ?_).trans (hSideCard i)
    intro w hw
    obtain ⟨hi, hlost⟩ := (mem_filter.1 hw).2
    obtain ⟨z, σ, hz, rfl⟩ := hLostSide w hlost
    exact hSideMem hz hi
  let need₀ := need W (fun v : F.P => v.1) (fun i => ((rp.U.C i).length : ℤ)) sh d
    D.ctr (D.sd kP)
  let need₁ := need W (fun v : F.P => v.1) (fun i => ((rp.U.C i).length : ℤ)) sh d ctr sd
  -- Each removed side had zero short-unit shift and contributed W to the old budget.
  have hNeed (i : rp.X) : need₁ i = need₀ i + W*(nLost i : ℤ) := by
    have hE (v : F.P) :
        extra W (fun w : F.P => w.1) sh d D.ctr (D.sd kP) v =
          extra W (fun w : F.P => w.1) sh d ctr sd v + (if lostSide v then (W : ℤ) else 0) :=
      late_extra (keep := live) (W : ℤ) (fun w : F.P => w.1) sh d
      D.ctr (D.sd kP) ga (fun γ hγ => by
        obtain ⟨z, rfl, hz, _⟩ := dropped γ hγ
        exact ⟨z.2, (hCtSpec z hz).1⟩) v
    have hSum : (∑ w ∈ univ.filter (fun w : F.P => w.1 = i),
        if lostSide w then (W:ℤ) else 0) = W*(nLost i : ℤ) := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
      simp only [nLost, filter_filter]
    dsimp only [need₁, need₀, need]
    simp_rw [hE]
    simp only [← add_assoc, sum_add_distrib, hSum, sub_add_eq_sub_sub, sub_add_cancel]
  let fee (i : rp.X) := 2*((W:ℤ)+2*b)*(nStr i : ℤ) + W*(nLost i : ℤ)
  let allowance : ℤ := 18*((W:ℤ)+2*b)
  have hW0 : 0 ≤ (W:ℤ) := le_trans (by norm_num) hs.hW
  have he0 : 0 ≤ e := le_trans (by norm_num) hs.he
  have hb0 := hs.hb
  have hAllowance : 0 ≤ allowance := by dsimp only [allowance]; positivity
  have hFee0 (i : rp.X) : 0 ≤ fee i := by dsimp only [fee]; positivity
  have hFee (i : rp.X) : fee i ≤ allowance := by
    have h1 : (nStr i : ℤ) ≤ 7 := by exact_mod_cast hNStr i
    have h2 : (nLost i : ℤ) ≤ 4 := by exact_mod_cast hNLost i
    have hm := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 2*((W:ℤ)+2*b) by positivity)
    have hm' := mul_le_mul_of_nonneg_left h2 hW0
    dsimp only [fee, allowance]
    linarith only [hm, hm', hb0]
  have hFeeZero (i : rp.X) (hi : ∀ w : F.P, w.1 = i → ¬ Str w) : fee i = 0 := by
    have h1 : nStr i = 0 := card_eq_zero.2 (eq_empty_iff_forall_not_mem.2 fun w hw =>
      let ⟨h, hrs⟩ := (mem_filter.1 hw).2; hi w h hrs)
    have h2 : nLost i = 0 := card_eq_zero.2 (eq_empty_iff_forall_not_mem.2 fun w hw => by
      obtain ⟨h, hl⟩ := (mem_filter.1 hw).2
      obtain ⟨z, σ, hz, he⟩ := hLostSide w hl
      exact hi w h (Or.inr ⟨z, σ, hz, he.symm⟩))
    simp only [fee, h1, h2, Nat.cast_zero, mul_zero, add_zero]
  have hRowBase (c : Fin rp.K_rows) (x : Fin rp.v × Bool) :
      D.base (P.ru (.inl (c, x))) ≠ none := by
    let l : Nk rp.K_rows rp.v lamN aN P.nB P.A_ty := .inl (⟨0, by decide⟩, 0, c, x)
    have hm : D.mn (l, false) := Classical.byContradiction fun hm => by
      rcases P.hmn l false hm with ⟨y, j, he⟩ | ⟨t, c', he⟩ <;> dsimp only [l] at he <;> cases he
    obtain ⟨c', hbase, _⟩ := P.ok.lm (l, false) hm
    have hce := P.net.c l false
    change (D.ce (l, false)).1 = P.ru (.inl (c, x)) at hce
    rw [← hce, hbase]
    exact Option.some_ne_none _
  have hSy (y : P.A_ty) (w : F.P) (hi : w.1 = P.ru (.inr y)) (hw : Str w) :
      P.Sy Ct y := by
    rcases hw with ⟨r, hr, _⟩ | ⟨z, σ, hz, rfl⟩
    · exact Or.inl ⟨r, hr.symm.trans hi⟩
    · exact Or.inr ⟨z, hz, (hSideUnit (.inl z) σ).symm.trans hi⟩
  let attached (c : Fin rp.K_rows) := univ.filter fun y : P.A_ty => (P.φ y).1 = c
  have hRowFee (c : Fin rp.K_rows) : (∑ x : Fin rp.v × Bool, fee (P.ru (.inl (c, x)))) = 0 :=
    sum_eq_zero fun x _ => hFeeZero _ fun w hw h => hRowBase c x (hw ▸ (hStr w h).2)
  have hAttachedFee (c : Fin rp.K_rows) :
      (∑ y ∈ attached c, fee (P.ru (.inr y))) ≤ allowance*P.sq := by
    let S := (attached c).filter (P.Sy Ct)
    have hS : S.card ≤ P.sq := sp.row S c fun y hy => ⟨(mem_filter.1 hy).2, (mem_filter.1 (mem_filter.1 hy).1).2⟩
    have he : (∑ y ∈ S, fee (P.ru (.inr y))) = ∑ y ∈ attached c, fee (P.ru (.inr y)) := by
      refine sum_subset (filter_subset _ _) fun y hy hy' => hFeeZero _ fun w hw h => ?_
      exact hy' (mem_filter.2 ⟨hy, hSy y w hw h⟩)
    rw [← he]
    calc
      _ ≤ ∑ _ ∈ S, allowance := sum_le_sum fun y _ => hFee _
      _ = (S.card : ℤ)*allowance := by rw [sum_const, nsmul_eq_mul]
      _ ≤ allowance*P.sq := (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hS) hAllowance)
  let baseCost (i : rp.X) := 2*e + 8*(P.ln i : ℤ)
  let baseMax : ℤ := 2*e + 8*(3*T_u+7)
  let N_net : ℤ := 7*(2*W+1) + allowance + baseMax
  let Δ_net : ℤ := 3*(2*W+1) + allowance*P.sq + 4*(v₀:ℤ)*baseMax
  have hBase0 (i : rp.X) : 0 ≤ baseCost i := by dsimp only [baseCost]; positivity
  have hBaseMax : 0 ≤ baseMax := by dsimp only [baseMax]; positivity
  have hBase (i : rp.X) (hi : D.lg i) : baseCost i ≤ baseMax := by
    have h : (P.ln i : ℤ) ≤ 3*T_u+7 := by exact_mod_cast (P.hlg_spec i hi).2.2
    dsimp only [baseCost, baseMax]
    linarith
  have hBaseRow (c : Fin rp.K_rows) :
      (∑ x : Fin rp.v × Bool, baseCost (P.ru (.inl (c, x)))) +
        ∑ y ∈ attached c, baseCost (P.ru (.inr y)) ≤ 4*(v₀ : ℤ)*baseMax := by
    have hMax (u' : Ru rp.K_rows rp.v ⊕ P.A_ty) :
        baseCost (P.ru u') ≤ baseMax := hBase _ ((P.net.lg _).2 ⟨u', rfl⟩)
    have hCard : (attached c).card ≤ 2*rp.v := by
      rw [show 2*rp.v = Fintype.card (Fin rp.v × Bool) by simp [mul_comm], ← card_univ]
      exact card_le_card_of_injOn (fun y => (P.φ y).2) (fun _ _ => mem_univ _)
        fun y hy y' hy' he => P.hφ (Prod.ext
          ((mem_filter.1 (mem_coe.1 hy)).2.trans (mem_filter.1 (mem_coe.1 hy')).2.symm) he)
    have h1 : (∑ x : Fin rp.v × Bool, baseCost (P.ru (.inl (c, x)))) ≤
        (2*rp.v : ℤ)*baseMax := by
      refine (sum_le_card_nsmul _ _ _ fun x _ => hMax (.inl (c, x))).trans_eq ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      ring
    have h2 : (∑ y ∈ attached c, baseCost (P.ru (.inr y))) ≤ (2*rp.v : ℤ)*baseMax := by
      refine (sum_le_card_nsmul _ _ _ fun y _ => hMax (.inr y)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hBaseMax
    have hv : (rp.v : ℤ) ≤ v₀ := by exact_mod_cast rp.h_v_lt.le
    have hm := mul_le_mul_of_nonneg_right hv hBaseMax
    linarith only [h1, h2, hm]
  let f (a : ℤ) (i : rp.X) := a*need₀ i + fee i + baseCost i
  have hUnit (a : ℤ) (ha : |a| = 1) (i : rp.X) (hi : D.lg i) : |f a i| ≤ N_net := by
    have hn : |need₀ i| ≤ 7*(2*W+1) := (P.hneed_j ⟨i, hi⟩).le
    have h1 := abs_add_le (a*need₀ i) (fee i)
    have h2 := abs_add_le (a*need₀ i+fee i) (baseCost i)
    rw [abs_mul, ha, one_mul, abs_of_nonneg (hFee0 i)] at h1
    rw [abs_of_nonneg (hBase0 i)] at h2
    dsimp only [f, N_net]
    linarith only [hn, h1, h2, hFee i, hBase i hi]
  have hRow (a : ℤ) (ha : |a| = 1) (c : Fin rp.K_rows) :
      (∑ x : Fin rp.v × Bool, f a (P.ru (.inl (c, x)))) +
        ∑ y ∈ attached c, f a (P.ru (.inr y)) ≤ Δ_net := by
    let total := (∑ x : Fin rp.v × Bool, need₀ (P.ru (.inl (c, x)))) +
        ∑ y ∈ attached c, need₀ (P.ru (.inr y))
    have hn : |total| ≤ 3*(2*W+1) := by
      simpa only [total, need₀, sh, d, attached, filter_true_of_mem (fun _ _ => trivial)]
        using (P.hneed_c c).le
    have hA : a*total ≤ 3*(2*W+1) := (le_abs_self _).trans (by rw [abs_mul, ha, one_mul]; exact hn)
    dsimp only [total] at hA
    have hEq (S : Finset (Fin rp.v × Bool)) :
        (∑ x ∈ S, a*need₀ (P.ru (.inl (c, x)))) = a*∑ x ∈ S, need₀ (P.ru (.inl (c, x))) :=
      (mul_sum _ _ _).symm
    simp only [f, sum_add_distrib, hEq, ← mul_sum, hRowFee, add_zero, Δ_net]
    rw [mul_add] at hA
    linarith only [hA, hAttachedFee c, hBaseRow c]
  refine rp.U.graceful_late hG rp.S_st hs rp.hx₀ rp.hct_u (sh := sh) (Lt := Lt)
    (Str := Str) (d := d) hLt P.hsh_spec
    (fun x hx => ⟨(P.hlg_spec x (not_not.1 hx)).1, (P.hlg_spec x (not_not.1 hx)).2.1⟩)
    ga' hCtrs hLtc (fun γ _ σ => not_not.2 (P.ok.side_lg γ.1 σ))
    (fun γ _ => (hSideUnit γ.1 true).trans (hSideUnit γ.1 false).symm)
    (hWide true) (hWide false) hDisj (cap := W/200)
    ?_ P.h_e_W.2 P.hln_sum rp.h_q_ok.1 rp.h_q_ok.2.1 full (fun γ => γ.2) tip hLate0 hLate

  intro T hT
  have h0 : (0:ℤ) ≤ 2*(W/200 : ℕ) := by positivity
  have hn0 : 0 ≤ N_net := by dsimp only [N_net]; positivity
  have hΔ0 : 0 ≤ Δ_net := by dsimp only [Δ_net]; positivity
  have hCut := P.net.cut P.ok P.hσ P.hτ P.hφ P.hp_inj (f 1) (f (-1))
    (cap := (2*(W/200 : ℕ) : ℤ)) h0 hn0
    (hUnit 1 (by decide)) (hUnit (-1) (by decide)) (hRow 1 (by decide)) (hRow (-1) (by decide))
    P.h_net_cap.1 P.h_net_cap.2.1 P.h_net_cap.2.2 true T hT
  have hCr : crG (fun w : F.P => w.1) D.ctr (D.sd kP) (D.Λk true) T =
      crG (fun w : F.P => w.1) ctr sd (Λ true) T :=
    (late_crG (fun w : F.P => w.1) D.ctr (D.sd kP) (D.Λk true) (hΛ true) T).symm
  have hComp : (univ.filter fun i => ¬ ¬ P.D.lg i ∧ i ∉ T) =
      (univ.filter fun i => ¬ sh i ∧ i ∉ T) := by
    ext i
    simp only [mem_filter, sh, D]
  rw [hCr, hComp] at hCut
  have hPos (i : rp.X) :
      need₁ i + 2*((W:ℤ)+2*b)*(nStr i : ℤ) + baseCost i ≤ f 1 i := by
    rw [hNeed]
    dsimp only [f, fee]
    omega
  have hNeg (i : rp.X) :
      -need₁ i + 2*((W:ℤ)+2*b)*(nStr i : ℤ) + baseCost i ≤ f (-1) i := by
    rw [hNeed]
    have hLost0 := mul_nonneg hW0 (Int.ofNat_nonneg (nLost i))
    dsimp only [f, fee]
    linarith only [hLost0]
  rcases hCut with h | h
  · exact Or.inl ((sum_le_sum (s := T) fun i _ => hPos i).trans h)
  · right
    refine (sum_le_sum (g := fun i => f (-1) i) ?_).trans ?_
    · intro i _
      change -need₁ i + 2*((W:ℤ)+2*b)*(nStr i : ℤ) + baseCost i ≤ f (-1) i
      exact hNeg i
    · refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) h
      ext i
      simp only [mem_filter, mem_univ, true_and]

end LargeTrees.LongChains
