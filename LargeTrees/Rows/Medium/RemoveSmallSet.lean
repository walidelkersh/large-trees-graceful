import LargeTrees.Rows.Medium.FractionalTiling
import LargeTrees.Rows.Medium.ThreeSubsets

/-!
# Removing a small set

`Fit.frac`: the data of a typical draw (`Fit`) survive the removal of a set of small charge, and give a perfect fractional tiling of the rest.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

variable {C : Type} [Fintype C] {m J : ℕ} {u : C → Fin (m+1)} {E Z : Finset (Md C m)} {σ : ℝ}

/-- Loads, floors and lists of `E`. -/
structure Fit (u : C → Fin (m+1)) (w₀ : Nm m × Nm m × Nm m → ℝ) (E : Finset (Md C m)) (J : ℕ) (γ B₁ Bw r₀ ε₁ e₃ : ℝ) : Prop where
  w0 : ∀ e, 0 ≤ w₀ e
  wB : ∀ e, w₀ e ≤ Bw / m
  row : ∀ e, w₀ e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2
  floor : ∀ e ∈ rowsM u (Eo E), r₀ / m ≤ wM w₀ u e
  top : ∀ d : Fin (m+1), ln d ∈ E → d.val + J ≤ m
  le1 : ∀ s ∈ E, load tri (cut (wM w₀ u) E) s ≤ 1
  lo : ∀ d, ln d ∈ E → 1 - load tri (cut (wM w₀ u) E) (ln d) ≤ ε₁
  edge : ∀ d : Fin (m+1), ∑ c : C, ∑ y, (if dst y (u c) = d then (if lb y ∈ Eo E then 1 - load tri (cut (wM w₀ u) E) (lb y) else 0) else 0) ≤ e₃ * m
  mass : ∀ k : ℕ, J ≤ 3 * k → ((univ.filter fun c : C => (u c).val ≤ 2 * k).card : ℝ) ≤ B₁ * k
  lst : ∀ s ∈ Eo E, 2 * γ * m ≤ ((Ls u (Eo E) s).card : ℝ)
  lstl : ∀ d, ln d ∈ E → ln d ∉ Eo E → 2 * γ * ((m - d.val : ℕ) : ℝ) ≤ ((Ls u (Eo E) (ln d)).card : ℝ)
  len : ∀ d d' : Fin (m+1), ln d ∈ Eo E → ln d' ∈ Eo E → d.val % 2 = d'.val % 2 → 2 * γ * m ≤ ((univ.filter fun c : C => pc c ∈ Eo E ∧
    ((u c).val + d.val ≤ m ∧ lb (pl (u c) d) ∈ Eo E) ∧ (u c).val + d'.val ≤ m ∧ lb (pl (u c) d') ∈ Eo E).card : ℝ)
  cop : ∀ c : C, ∀ b : ℕ, b < 2 → 2 * γ * m ≤ ((univ.filter fun y : Fin (m+1) => lb y ∈ Eo E ∧ ln (dst y (u c)) ∈ Eo E ∧ y.val % 2 = b).card : ℝ)
  cls : ∀ j, 2 * γ * m ≤ (((med u).grp (Eo E) j).card : ℝ)
  bal : Balanced ((med u).cnt E.val)

/-- Losses in lists given by distinct rows through `s`. -/
theorem inj_loss {A : Type} {X : Finset A} {ρ : A → Md C m × Md C m × Md C m} {s : Md C m} (hi : Set.InjOn ρ X)
    (hr : ∀ a ∈ X, (med u).IsRow (ρ a).1 (ρ a).2.1 (ρ a).2.2 ∧ s ∈ tri (ρ a)) (Z : Finset (Md C m)) :
    (X.card : ℝ) - cg u Z s ≤ ((X.filter fun a => ∀ v ∈ tri (ρ a), v ≠ s → v ∉ Z).card : ℝ) := by
  have h1 := list_loss (u:=u) (F:=X.image ρ) (s:=s) (fun e he => by obtain ⟨a, ha, rfl⟩ := mem_image.1 he; exact hr a ha) Z
  rw [card_image_of_injOn hi] at h1
  refine h1.trans ?_
  have h2 : (X.image ρ).filter (fun e => ∀ v ∈ tri e, v ≠ s → v ∉ Z) ⊆ (X.filter fun a => ∀ v ∈ tri (ρ a), v ≠ s → v ∉ Z).image ρ := fun e he => by
    obtain ⟨h3, h4⟩ := mem_filter.1 he
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h3
    exact mem_image_of_mem _ (mem_filter.2 ⟨ha, h4⟩)
  exact_mod_cast (card_le_card h2).trans card_image_le

/-- Copies lost at a length. -/
theorem copy_loss (X : Finset C) {d : Fin (m+1)} (hX : ∀ c ∈ X, (u c).val + d.val ≤ m) (Z : Finset (Md C m)) :
    (X.card : ℝ) - cg u Z (ln d) ≤ ((X.filter fun c => pc c ∉ Z ∧ lb (pl (u c) d) ∉ Z).card : ℝ) := by
  have h1 := inj_loss (u:=u) (X:=X) (ρ:=fun c => rw' u (pl (u c) d) c) (s:=ln d) (fun c _ c' _ h => pc_inj (congrArg Prod.fst h))
    (fun c hc => ⟨rw'_row _ _, mem_rw_ln.2 (dst_pl (hX c hc))⟩) Z
  refine h1.trans (Nat.cast_le.2 (card_le_card fun c hc => ?_))
  obtain ⟨h2, h3⟩ := mem_filter.1 hc
  exact mem_filter.2 ⟨h2, h3 _ (mem_rw_pc.2 rfl) pc_ne_ln, h3 _ (mem_rw_lb.2 rfl) lb_ne_ln⟩

/-- Labels lost at a copy. -/
theorem lab_loss (X : Finset (Fin (m+1))) (c : C) (Z : Finset (Md C m)) :
    (X.card : ℝ) - cg u Z (pc c) ≤ ((X.filter fun y => lb y ∉ Z ∧ ln (dst y (u c)) ∉ Z).card : ℝ) := by
  have h1 := inj_loss (u:=u) (X:=X) (ρ:=fun y => rw' u y c) (s:=pc c) (fun y _ y' _ h => lb_inj (congrArg (fun e => e.2.1) h))
    (fun y _ => ⟨rw'_row _ _, mem_rw_pc.2 rfl⟩) Z
  refine h1.trans (Nat.cast_le.2 (card_le_card fun y hy => ?_))
  obtain ⟨h2, h3⟩ := mem_filter.1 hy
  exact mem_filter.2 ⟨h2, h3 _ (mem_rw_lb.2 rfl) pc_ne_lb.symm, h3 _ (mem_rw_ln.2 rfl) pc_ne_ln.symm⟩

/-- Completion lists after a removal. -/
theorem Ls_loss {I : Finset (Md C m)} {s : Md C m} (hs : s ∉ Z) : ((Ls u I s).card : ℝ) - cg u Z s ≤ ((Ls u (I \ Z) s).card : ℝ) := by
  refine (list_loss (u:=u) (F:=Ls u I s) (s:=s) (fun e he => ⟨(mem_Ls.1 he).1, (mem_Ls.1 he).2.1⟩) Z).trans (Nat.cast_le.2 (card_le_card fun e he => ?_))
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  obtain ⟨a1, a2, a3, a4⟩ := mem_Ls.1 h1
  exact mem_Ls.2 ⟨a1, a2, fun z hz hne => mem_sdiff.2 ⟨a3 z hz hne, h2 z hz hne⟩, fun d c hsI => a4 d c fun h => hsI (mem_sdiff.2 ⟨h, hs⟩)⟩

omit [Fintype C] in
/-- Equal parts from balance. -/
theorem size_of (h : Balanced ((med u).cnt E.val)) (i : Fin 3) :
    (E.filter fun s => (med u).part s = i).card = (E.filter fun s => (med u).part s = 0).card := by
  have key (i : Fin 3) : (E.filter fun s => (med u).part s = i).card = (med u).cnt E.val (i, false) + (med u).cnt E.val (i, true) := by
    rw [cnt_finset, cnt_finset, ← card_union_of_disjoint (disjoint_filter.2 fun s _ h1 h2 => by rw [h1] at h2; simp at h2)]
    congr 1
    ext s
    simp only [mem_filter, mem_union, Obj.cls, Prod.mk.injEq]
    cases decide ((med u).val s % 2 = 1) <;> simp
  obtain ⟨h1, h2, _⟩ := h
  rw [key, key]
  fin_cases i
  · rfl
  · exact h1.symm
  · exact h2.symm

/-- Smallness of a removed set. -/
structure Small (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (l : ℕ) (Z : Finset (Md C m)) (σ : ℝ) : Prop where
  row : ∀ s, cg u Z s ≤ σ * m
  cnt : (Z.card : ℝ) ≤ σ * m
  stp : ∀ x, StepTest u θ G (2*l+1) (nv Z) (fun c => pc c ∈ Z) σ x

section
variable {θ : C → ℝ} {G : ℕ → Finset C} {p l r : ℕ} {ε c₀ c₁ t₀ γ B B₁ Bw r₀ ε₁ e₃ O ξ T₀ : ℝ} {lo hi Δ : ℤ} {w₀ : Nm m × Nm m × Nm m → ℝ}

/-- The ordinary objects stay well connected. -/
theorem Fit.full (hF : Fit u w₀ E J γ B₁ Bw r₀ ε₁ e₃) (hZ : Small u θ G l Z σ) (hc : Centres u θ G (2*l+1) p l r ε c₀) (hS : Size m l r lo hi Δ)
    (hp : 2*p ≤ l) (hm : 1 ≤ m) (hk : Keeps u θ (fun j => G (0+j)) l r lo hi Δ c₁ (nv (Eo E)) (nv (Eo E))) (hEc : ∀ c, pc c ∈ E) (hc1 : 0 < c₁)
    (hσ : 0 ≤ σ) (hσ1 : 12 * l * σ ≤ c₁) (hσ2 : 2 * σ ≤ γ) (hT₀ : 0 ≤ T₀) (hθ : ∀ c, θ c ≤ T₀ / m) (hC : (Fintype.card C : ℝ) ≤ B * m) :
    MFull u (Eo E \ Z) (B * m) (γ * m) (8 * l * T₀ / c₁) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hσm := mul_le_mul_of_nonneg_right hσ2 hm0.le
  have hpcE (c : C) : pc c ∈ Eo E := mem_filter.2 ⟨hEc c, fun d hd => absurd hd pc_ne_ln⟩
  have hgav : gav (nv (Eo E)) (nv Z) (fun c => pc c ∈ Z) = Eo E \ Z := by
    ext w
    rcases w with c | y | d
    · exact gav_pc.trans ⟨fun h => mem_sdiff.2 ⟨hpcE c, h⟩, fun h => (mem_sdiff.1 h).2⟩
    · refine gav_lb.trans ?_
      rw [nv_sdiff]; exact mem_nv1
    · refine gav_ln.trans ?_
      rw [nv_sdiff]; exact mem_nv2
  refine ⟨?_, fun pot A hA hpar => ?_, fun d d' hd hd' hpar => ?_, fun c hc' b hb => ?_⟩
  · refine le_trans (Nat.cast_le.2 (card_le_card (subset_univ _))) ?_
    rw [card_univ]; exact hC
  · have h1 := hc.label_spread (i:=0) (l:=l) (Y:=nv (Eo E)) (X:=nv Z) (Uc:=fun c => pc c ∈ Z) (τ:=σ) (c₂:=c₁/2) (t₀:=T₀/m) (by omega) hp hS hσ hk Subset.rfl
      (fun x _ => hZ.stp x) (by linarith only [hσ1]) (by positivity) hθ (by positivity) pot (A:=A)
      (fun s hs => by rw [nv_sdiff]; exact mem_nv1.2 (hA s hs)) hpar
    refine h1.trans ?_
    rw [hgav]
    have hSg : 0 ≤ ∑ e ∈ rowsM u (Eo E \ Z), |tot pot e| := sum_nonneg fun _ _ => abs_nonneg _
    have h2 : ((m+1 : ℕ) : ℝ) / (c₁/2) * (l * (T₀/m * (2 * ∑ e ∈ rowsM u (Eo E \ Z), |tot pot e|))) =
        (((m+1 : ℕ) : ℝ) / m) * ((4 * l * T₀ / c₁) * ∑ e ∈ rowsM u (Eo E \ Z), |tot pot e|) := by field_simp; ring
    have h3 : ((m+1 : ℕ) : ℝ) / m ≤ 2 := by rw [div_le_iff₀ hm0]; push_cast; linarith only [hm1]
    rw [h2]
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    unfold Sg; ring
  · obtain ⟨hd1, hd2⟩ := mem_sdiff.1 hd
    obtain ⟨hd1', hd2'⟩ := mem_sdiff.1 hd'
    have h1 := hF.len d d' hd1 hd1' hpar
    have h2 := copy_loss (u:=u) (univ.filter fun c : C => pc c ∈ Eo E ∧ ((u c).val + d.val ≤ m ∧ lb (pl (u c) d) ∈ Eo E) ∧ (u c).val + d'.val ≤ m ∧
      lb (pl (u c) d') ∈ Eo E) (d:=d) (fun c hc => (mem_filter.1 hc).2.2.1.1) Z
    have h3 := copy_loss (u:=u) ((univ.filter fun c : C => pc c ∈ Eo E ∧ ((u c).val + d.val ≤ m ∧ lb (pl (u c) d) ∈ Eo E) ∧ (u c).val + d'.val ≤ m ∧
      lb (pl (u c) d') ∈ Eo E).filter fun c => pc c ∉ Z ∧ lb (pl (u c) d) ∉ Z) (d:=d') (fun c hc => (mem_filter.1 (mem_filter.1 hc).1).2.2.2.1) Z
    have h4 := hZ.row (ln d)
    have h5 := hZ.row (ln d')
    refine le_trans (by linarith only [h1, h2, h3, h4, h5, hσm]) (h3.trans (Nat.cast_le.2 (card_le_card fun c hc => ?_)))
    obtain ⟨a1, a2, a3⟩ := mem_filter.1 hc
    obtain ⟨b1, b2, b3⟩ := mem_filter.1 a1
    obtain ⟨_, e1, ⟨e2, e3⟩, e4, e5⟩ := mem_filter.1 b1
    exact mem_filter.2 ⟨mem_univ _, mem_sdiff.2 ⟨e1, b2⟩, ⟨e2, mem_sdiff.2 ⟨e3, b3⟩⟩, e4, mem_sdiff.2 ⟨e5, a3⟩⟩
  · have h1 := hF.cop c b hb
    have h2 := lab_loss (u:=u) (univ.filter fun y : Fin (m+1) => lb y ∈ Eo E ∧ ln (dst y (u c)) ∈ Eo E ∧ y.val % 2 = b) c Z
    have h4 := hZ.row (pc c)
    have h5 : 0 ≤ σ * m := by positivity
    refine le_trans (by linarith only [h1, h2, h4, h5, hσm]) (h2.trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)))
    obtain ⟨a1, a2, a3⟩ := mem_filter.1 hy
    obtain ⟨_, e1, e2, e3⟩ := mem_filter.1 a1
    exact mem_filter.2 ⟨mem_univ _, mem_sdiff.2 ⟨e1, a2⟩, mem_sdiff.2 ⟨e2, a3⟩, e3⟩

set_option maxHeartbeats 1000000 in
/-- **Fractional tiling of the rest.** -/
theorem Fit.frac (hF : Fit u w₀ E J γ B₁ Bw r₀ ε₁ e₃) (hZ : Small u θ G l Z σ) (hc : Centres u θ G (2*l+1) p l r ε c₀) (hS : Size m l r lo hi Δ)
    (hp : 2*p ≤ l) (hm : 1 ≤ m) (hk : Keeps u θ (fun j => G (0+j)) l r lo hi Δ c₁ (nv (Eo E)) (nv (Eo E))) (hEc : ∀ c, pc c ∈ E) (hc1 : 0 < c₁)
    (hσ : 0 ≤ σ) (hσ1 : 12 * l * σ ≤ c₁) (hσ2 : 2 * σ ≤ γ) (hT₀ : 0 ≤ T₀) (hθ : ∀ c, θ c ≤ T₀ / m) (hC : (Fintype.card C : ℝ) ≤ B * m)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hBw : 0 ≤ Bw) (hW : 8 * l * T₀ / c₁ ≤ B) (hr : 0 ≤ r₀) (hJ1 : 1 ≤ J) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hJ : ξ * m ≤ J) (hσ3 : σ ≤ γ * ξ) (hσ4 : Bw * σ ≤ ε₁) (hσ5 : 2 * B * (Bw * σ) ≤ e₃) (hε : 0 ≤ ε₁) (he₃ : 0 ≤ e₃) (hZE : Z ⊆ E)
    (hZb : Balanced ((med u).cnt Z.val)) (hO : 1 ≤ O) (hocc : ∀ a : Fin (m+1), ((univ.filter fun c => u c = a).card : ℝ) ≤ O)
    (hK : ((10 + B + B₁) * (2*ε₁) + 2*e₃) / γ * stab (γ^2) (solC γ B) ≤ r₀) :
    ∃ w', (med u).Frac (E \ Z) w' (O / m * (2 * Bw + 2 * r₀ + 6 / (γ * ξ))) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hσm0 : 0 ≤ σ * m := by positivity
  have hσm := mul_le_mul_of_nonneg_right hσ2 hm0.le
  have hb₀ : 0 ≤ Bw / m := by positivity
  have hsd : E \ Z ⊆ E := sdiff_subset
  have hld {s} (hs : s ∉ Z) := load_loss (u:=u) (E:=E) (Z:=Z) hF.w0 hb₀ hF.wB hF.row hs
  have hch (s) : Bw / m * cg u Z s ≤ Bw * σ := by
    refine (mul_le_mul_of_nonneg_left (hZ.row s) hb₀).trans (le_of_eq ?_)
    field_simp; ring
  have hbal : Balanced ((med u).cnt (E \ Z).val) := by
    refine Balanced.cancel (v:=(med u).cnt Z.val) ?_ hZb
    have h1 : E.val = Z.val + (E \ Z).val := by
      rw [← val_union disjoint_sdiff, union_sdiff_of_subset hZE]
    have h2 := hF.bal
    rw [h1] at h2
    simpa only [Balanced, cnt_add] using h2
  have hgap (d : Fin (m+1)) (hd : ln d ∈ E) : ξ * m ≤ ((m - d.val : ℕ) : ℝ) := by
    refine hJ.trans (Nat.cast_le.2 ?_)
    have := hF.top d hd
    omega
  refine med_frac (E:=E \ Z) (I:=Eo E \ Z) (J:=J) (γ:=γ) (B:=B) (B₁:=B₁) (ε:=2*ε₁) (e₃:=2*e₃)
    (hF.full hZ hc hS hp hm hk hEc hc1 hσ hσ1 hσ2 hT₀ hθ hC) hγ hγ1 hB hB₁ hm le_rfl le_rfl hW (by positivity) (fun j => ?_)
    (sdiff_subset_sdiff (Eo_sub E) (Finset.Subset.refl Z)) hC hF.w0 hF.wB hF.row hr (fun e he => ?_) hJ1 hξ hξ1 hJ (fun s hs hsI => ?_) (fun s hs => ?_) (by positivity) (by positivity)
    (fun d hd => ?_) (size_of hbal) (fun s hs => ?_) (fun d hd hdI => ?_) hF.mass hO hocc (fun d => ?_) hK
  · have h1 : (med u).grp (Eo E) j \ Z ⊆ (med u).grp (Eo E \ Z) j := fun s hs => by
      obtain ⟨h2, h3⟩ := mem_sdiff.1 hs
      obtain ⟨h4, h5⟩ := mem_filter.1 h2
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨h4, h3⟩, h5⟩
    have h2 : (((med u).grp (Eo E) j).card : ℝ) ≤ (((med u).grp (Eo E) j \ Z).card : ℝ) + Z.card := by
      exact_mod_cast card_le_card_sdiff_add_card
    have h3 : (((med u).grp (Eo E) j \ Z).card : ℝ) ≤ (((med u).grp (Eo E \ Z) j).card : ℝ) := Nat.cast_le.2 (card_le_card h1)
    linarith only [h2, h3, hF.cls j, hZ.cnt, hσm, hσm0]
  · have h1 := mem_rowsM.1 he
    exact hF.floor e (mem_rowsM.2 ⟨h1.1, h1.2.trans sdiff_subset⟩)
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
    have h3 : s ∉ Eo E := fun h => hsI (mem_sdiff.2 ⟨h, h2⟩)
    have h4 : ¬ ∀ d, s = ln d → 10 * d.val ≤ 9 * m := fun h => h3 (mem_filter.2 ⟨h1, h⟩)
    push_neg at h4
    obtain ⟨d, rfl, h5⟩ := h4
    exact ⟨d, rfl, hF.top d h1, h5⟩
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
    exact (hld h2).2.trans (hF.le1 s h1)
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hd
    linarith only [(hld h2).1, hF.lo d h1, hch (ln d), hσ4]
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
    linarith only [Ls_loss (u:=u) (I:=Eo E) h2, hF.lst s h1, hZ.row s, hσm, hσm0]
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hd
    have h3 := hF.lstl d h1 fun h => hdI (mem_sdiff.2 ⟨h, h2⟩)
    have h4 := mul_le_mul_of_nonneg_left (hgap d h1) hγ.le
    have h5 := mul_le_mul_of_nonneg_right hσ3 hm0.le
    linarith only [Ls_loss (u:=u) (I:=Eo E) h2, h3, h4, h5, hZ.row (ln d)]
  · have hBσ : 0 ≤ Bw * σ := by positivity
    have h1 : ∑ c : C, ∑ y, (if dst y (u c) = d then (if lb y ∈ Eo E \ Z then 1 - load tri (cut (wM w₀ u) (E \ Z)) (lb y) else 0) else 0) ≤
        ∑ c : C, ∑ y, (if dst y (u c) = d then (if lb y ∈ Eo E then 1 - load tri (cut (wM w₀ u) E) (lb y) else 0) else 0) +
          ∑ _c : C, 2 * (Bw * σ) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun c _ => ?_
      refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right (two_lab (u c) d) hBσ) _)
      rw [sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      by_cases h2 : dst y (u c) = d
      · rw [if_pos h2, if_pos h2, if_pos h2, one_mul]
        by_cases h3 : (lb y : Md C m) ∈ Eo E \ Z
        · obtain ⟨h4, h5⟩ := mem_sdiff.1 h3
          rw [if_pos h3, if_pos h4]
          linarith only [(hld h5).1, hch (lb y)]
        · rw [if_neg h3]
          split
          · next h4 => linarith only [hF.le1 _ (Eo_sub E h4), hBσ]
          · linarith only [hBσ]
      · rw [if_neg h2, if_neg h2, if_neg h2]; norm_num
    refine h1.trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 2 * (Bw * σ))
    have h3 := mul_le_mul_of_nonneg_right hσ5 hm0.le
    linarith only [hF.edge d, h2, h3]

end

end LargeTrees.Rows
