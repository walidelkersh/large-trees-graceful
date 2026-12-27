import LargeTrees.LongChains.Layout.Design

/-!
# Class 4: renaming the bundles of a layout without forks

`unit_lay` numbers the bundles by `Fin K_bun`, `lay4` by pairs. `D.reB e`: the same layout with bundles renamed along `e`, for a pattern without gadget centres (`IsEmpty C`), where every fork condition is empty.
**`reB_wk`**: the conditions stay. **`reB_st`**: the states are the same up to the names of the bundles. (`LongChains/Class3/Finish` does this by hand for the fork pattern.)
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Rename the bundles in a state. -/
def Sts.mapB {R Γ Ix 𝔹 𝔹' J : Type} (f : 𝔹' → 𝔹) : Sts R Γ Ix 𝔹' J → Sts R Γ Ix 𝔹 J
  | .g => .g
  | .z => .z
  | .i => .i
  | .r k => .r k
  | .m c => .m c
  | .s γ σ c => .s γ σ c
  | .t c h e w => .t c h e w
  | .b x j σ => .b (f x) j σ

namespace Dsg
variable {X R Λ Ix 𝔹 𝔹' C E : Type} {F : UF X} [IsEmpty C]

/-- The layout with renamed bundles. -/
@[reducible] def reB (D : Dsg F R Λ Ix 𝔹 C) (e : 𝔹' ≃ 𝔹) : Dsg F R Λ Ix 𝔹' C where
  Zb := D.Zb
  n₁ := D.n₁
  lg := D.lg
  base := D.base
  hf := D.hf
  fz := D.fz
  su := D.su
  cu := fun _ c => isEmptyElim c
  pu := fun r => D.pu (e r)
  mn := D.mn
  ho := D.ho
  ce := D.ce
  rp := D.rp
  zk := D.zk
  tl := D.tl
  tq := D.tq
  dp := D.dp

variable {D : Dsg F R Λ Ix 𝔹 C} {e : 𝔹' ≃ 𝔹} {K : Fk C E} {s c₀ m' : ℕ}

theorem no_cu' (D : Dsg F R Λ Ix 𝔹 C) (x : X) : ¬ ∃ r c, x = D.cu r c := fun ⟨_, c, _⟩ => isEmptyElim c
theorem hd_all (γ : D.G) : D.hd γ := no_cu' D _

theorem reB_ctr (γ : D.G) : (D.reB e).ctr γ = D.ctr γ := by cases γ <;> rfl
theorem reB_mg (γ : D.G) : (D.reB e).mg γ = D.mg γ := by cases γ <;> rfl
theorem reB_ep (γ : D.G) : (D.reB e).ep γ = D.ep γ := by cases γ <;> rfl
theorem reB_sd (γ : D.G) (σ : Bool) : (D.reB e).sd K γ σ = D.sd K γ σ := by
  rw [sd_h (hd_all γ), sd_h (D := D.reB e) (hd_all (D := D.reB e) γ), reB_ep]

theorem reB_gk {x : X} : (D.reB e).gk s c₀ x ↔ D.gk s c₀ x :=
  and_congr_right fun _ => or_congr_right (and_congr_right fun _ => and_congr_right fun _ => ⟨fun _ _ c => isEmptyElim c, fun _ _ c => isEmptyElim c⟩)

theorem reB_wk {ct : ℕ → ℤ} {kB : ℕ} (ok : D.Wk K s c₀ m' ct kB) : (D.reB e).Wk K s c₀ m' ct kB where
  z4 := ok.z4
  ll := ok.ll
  ls := ok.ls
  x0 := ok.x0
  lnk := ok.lnk
  con := fun x c h => ⟨fun _ c => isEmptyElim c, (ok.con x c h).2⟩
  fz1 := fun x h => ⟨(ok.fz1 x h).1, (ok.fz1 x h).2.1, fun _ c => isEmptyElim c, (ok.fz1 x h).2.2.2⟩
  su1 := fun i h => ⟨(ok.su1 i h).1, (ok.su1 i h).2.1, (ok.su1 i h).2.2.1, (ok.su1 i h).2.2.2.1, fun _ c => isEmptyElim c⟩
  su2 := ok.su2
  cu1 := fun _ c => isEmptyElim c
  cu2 := fun _ _ c => isEmptyElim c
  pu1 := fun r => ok.pu1 (e r)
  pu2 := fun r r' h => e.injective (ok.pu2 (e r) (e r') h)
  be := fun _ x => isEmptyElim (K.e1 x)
  bu := fun _ _ c => isEmptyElim c
  bg := fun _ _ _ _ c => isEmptyElim c
  sm := ok.sm
  tight := ok.tight
  kid := fun y hy T hT => ok.kid y (reB_gk.1 hy) T fun x hx => ⟨(hT x hx).1, fun h => (hT x hx).2 (reB_gk.2 h)⟩
  ho1 := fun γ _ => ok.ho1 γ (hd_all (D := D) γ)
  ho2 := fun γ γ' _ _ => ok.ho2 γ γ' (hd_all (D := D) γ) (hd_all (D := D) γ')
  ce1 := ok.ce1
  ce2 := ok.ce2
  hc := fun γ l _ => ok.hc γ l (hd_all (D := D) γ)
  rp1 := ok.rp1
  rp2 := ok.rp2
  rh := fun k hk => ⟨fun γ _ => (ok.rh k hk).1 γ (hd_all (D := D) γ), (ok.rh k hk).2⟩
  hm := ok.hm
  hn := fun v h _ => ok.hn v h (hd_all (D := D) _)
  hx := ok.hx
  lm := ok.lm
  tl1 := ok.tl1
  tq1 := ok.tq1
  dp1 := ok.dp1
  zk1 := ok.zk1
  zk2 := ok.zk2

theorem reB_Zp (v : F.P) : (D.reB e).Zp K s c₀ v ↔ D.Zp K s c₀ v := by
  unfold Zp Zs; simp only [reB_ctr, reB_sd]; exact Iff.rfl

theorem reB_bk (x : X) (z : ℕ) : (D.reB e).bk m' x z = D.bk m' x z := by
  unfold bk
  have h1 : ∀ γ : D.G, (D.reB e).hd γ = D.hd γ := fun γ => propext ⟨fun _ => hd_all γ, fun _ => hd_all (D := D.reB e) γ⟩
  simp only [reB_mg, h1]

theorem reB_sp (ok : D.Wk K s c₀ m' ct kB) (x : X) (k : ℕ) : ((D.reB e).sp K s c₀ x k).mapB e = D.sp K s c₀ x k := by
  unfold sp
  rw [dif_neg (no_cu' (D.reB e) x), dif_neg (no_cu' D x)]
  by_cases h : ∃ r, x = D.pu r ∧ 8*D.Zb+1 ≤ k ∧ k < 8*D.Zb+1+K.n
  · have h' : ∃ r, x = D.pu (e r) ∧ 8*D.Zb+1 ≤ k ∧ k < 8*D.Zb+1+K.n := let ⟨r, a, b⟩ := h; ⟨e.symm r, by rw [e.apply_symm_apply]; exact a, b⟩
    rw [dif_pos h, dif_pos h']
    have h1 : e h'.choose = h.choose := ok.pu2 _ _ (h'.choose_spec.1.symm.trans h.choose_spec.1)
    exact congrArg (fun x => Sts.b x _ _) h1
  · have h' : ¬ ∃ r, x = D.pu (e r) ∧ 8*D.Zb+1 ≤ k ∧ k < 8*D.Zb+1+K.n := fun ⟨r, a⟩ => h ⟨e r, a⟩
    rw [dif_neg h, dif_neg h']
    by_cases h2 : D.Zp K s c₀ (F.pk x k)
    · rw [if_pos h2, if_pos ((reB_Zp _).2 h2)]; rfl
    · rw [if_neg h2, if_neg fun h => h2 ((reB_Zp _).1 h)]; rfl

/-- **The states are the same.** -/
theorem reB_st (ok : D.Wk K s c₀ m' ct kB) (v : F.P) : (((D.reB e).lay K s c₀ m').st v).mapB e = (D.lay K s c₀ m').st v := by
  unfold Lay.st Lay.sa
  show Sts.mapB e (match D.base v.1 with | none => _ | some c => _) = match D.base v.1 with | none => _ | some c => _
  rcases D.base v.1 with _ | c
  · exact reB_sp ok _ _
  · dsimp only [lay]
    split_ifs with h1
    · rw [reB_bk]
      rcases D.bk m' v.1 (v.2.1/8) with γ | _ | _ | k
      all_goals
        unfold Lay.bs; dsimp only
        try rw [reB_ep]
        repeat' split_ifs
        all_goals rfl
    · unfold Lay.zs
      rcases D.zk v.1 with _ | i
      · rfl
      · dsimp only; split_ifs <;> rfl

theorem reB_g (ok : D.Wk K s c₀ m' ct kB) (v : F.P) : ((D.reB e).lay K s c₀ m').st v = .g ↔ (D.lay K s c₀ m').st v = .g := by
  rw [← reB_st (e := e) ok v]; cases ((D.reB e).lay K s c₀ m').st v <;> simp [Sts.mapB]
theorem reB_z (ok : D.Wk K s c₀ m' ct kB) (v : F.P) : ((D.reB e).lay K s c₀ m').st v = .z ↔ (D.lay K s c₀ m').st v = .z := by
  rw [← reB_st (e := e) ok v]; cases ((D.reB e).lay K s c₀ m').st v <;> simp [Sts.mapB]
theorem reB_b (ok : D.Wk K s c₀ m' ct kB) (v : F.P) : (∃ r i σ, ((D.reB e).lay K s c₀ m').st v = .b r i σ) ↔ ∃ r i σ, (D.lay K s c₀ m').st v = .b r i σ := by
  rw [← reB_st (e := e) ok v]; cases ((D.reB e).lay K s c₀ m').st v <;> simp [Sts.mapB]
end Dsg

end LargeTrees.LongChains
