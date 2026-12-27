import LargeTrees.LongChains.Lengths.Balance

/-!
# Classes 3/4: the length balance, short lengths and total

**`len_short`**: `-K ≤ hl ≤ K` for the lengths up to `16ub`. **`len_total`**: the sum condition of `strings_fit`, from the count of the edges.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]
variable {H u b T m q L g : ℕ} {θ B ω X₀ X₁ A C τ e₃ α G κ e : ℝ} {Z : Bulk R J₀ E₀ St} {nd : ℕ → ℝ} {P₀ P₁ : Law (Fin (20*(u*b)))}

theorem itp_sub {b : ℕ} (g g' : ℕ → ℝ) (d : ℕ) : itp b (fun D => g D - g' D) d = itp b g d - itp b g' d := by unfold itp; ring

theorem cnl_ch (P : Law (Fin (20*(u*b)))) (hM : 0 < 20*(u*b)) (d : ℕ) : 0 ≤ cnl (20*(u*b)) (fun y => mean P fun a => ch ((a:ℕ) = y)) d ∧ cnl (20*(u*b)) (fun y => mean P fun a => ch ((a:ℕ) = y)) d ≤ 2/(20*(u*b) : ℕ) := by
  have M0 : (0:ℝ) < (20*(u*b) : ℕ) := by exact_mod_cast hM
  have n (y : ℕ) : 0 ≤ mean P fun a => ch ((a:ℕ) = y) := mean_nn _ fun _ => ch_nn _
  have t : ∑ y ∈ range (20*(u*b)), mean P (fun a => ch ((a:ℕ) = y)) = 1 := by
    rw [← mean_sum]
    have : ∀ a : Fin (20*(u*b)), ∑ x ∈ range (20*(u*b)), ch ((a:ℕ) = x) = 1 := fun a => sum_ch a.2
    simp only [this, constant]
  unfold cnl
  refine ⟨div_nonneg (add_nonneg (sum_nonneg fun y _ => n y) (sum_nonneg fun y _ => n y)) M0.le, div_le_div_of_nonneg_right ?_ M0.le⟩
  have h1 : ∑ y ∈ range (20*(u*b)-d), mean P (fun a => ch ((a:ℕ) = y)) ≤ 1 := t ▸ sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) fun y _ _ => n y
  have h2 : ∑ y ∈ Ico d (20*(u*b)), mean P (fun a => ch ((a:ℕ) = y)) ≤ 1 := t ▸ sum_le_sum_of_subset_of_nonneg (fun y hy => mem_range.2 (mem_Ico.1 hy).2) fun y _ _ => n y
  linarith

/-- The lengths of a reference string: linear part and rest. -/
theorem slen_split (hu : 0 < u) (hb : 0 < b) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 20*(u*b)) :
    slen hu hb q L P₀ P₁ d = lenOf (zref hu hb q P₀ P₁) d + cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (28*L-2) * (1 - (d:ℝ)/(20*(u*b) : ℕ))/(20*(u*b) : ℕ) := by
  have M0 : ((20*(u*b) : ℕ):ℝ) ≠ 0 := by have := Nat.mul_pos hu hb; positivity
  unfold slen
  rw [win_len hu hb hd hd']
  generalize ((20*(u*b) : ℕ):ℝ) = M at *
  have e : 1 - (d:ℝ)/M = (M-d)*M⁻¹ := by rw [sub_mul, mul_inv_cancel₀ M0]; rfl
  rw [e]; ring

omit [DecidableEq St] in
/-- **Short lengths.** -/
theorem len_short (hu : 0 < u) (hb : 0 < b) (fit : Z.Fit nd u b m T H θ X₀ X₁ A C τ e₃ κ e) (h0 : 0 ≤ θ)
    (hX₀ : 0 < X₀) (hX : X₀ < X₁) (nu : LenNum Z u b q L g θ X₀ X₁ A C τ e₃ α G) {v₁ K : ℝ} (hK : 0 ≤ K) {vd : ℕ → ℝ} (hv : ∀ d, 1 ≤ d → d ≤ 16*(u*b) → 1 - v₁ ≤ vd d ∧ vd d ≤ 1)
    (hE : A + C + τ + e₃ + 2*α + 2*Fintype.card Z.Ed/b^2 + Fintype.card Z.An * (2*(q+15)/((40*u-1)*b) + 2/(20*(u*b) : ℕ)) + v₁ ≤ 1 + K)
    (hF : 1 + τ + (e₃ + C*(2*X₁+3)/(20*u : ℕ) + 2*Fintype.card Z.An/((20*u : ℕ)*b)) ≤ A + C + K) {d : ℕ} (hd : d ≤ 16*(u*b)) :
    -K ≤ hl Z nd hu hb q L m θ (baseW (20*u) X₀ X₁) P₀ P₁ vd K d ∧ hl Z nd hu hb q L m θ (baseW (20*u) X₀ X₁) P₀ P₁ vd K d ≤ K := by
  unfold hl
  by_cases d0 : d = 0
  · rw [if_pos d0]; exact ⟨by linarith, le_rfl⟩
  rw [if_neg d0]
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hM := Nat.mul_pos hu hb
  have n0 : (0:ℝ) < (20*u : ℕ) := by exact_mod_cast (by omega : 0 < 20*u)
  have Me : ((20*(u*b) : ℕ):ℝ) = (20*u : ℕ)*b := by push_cast; ring
  obtain ⟨A0, C0, τ0, e0, α0, nf⟩ := node_facts hu hb fit h0 hX₀ hX nu
  obtain ⟨hv1, hv2⟩ := hv d (by omega) hd
  -- nodes
  have dD : d/b ≤ 16*u := by rw [Nat.div_le_iff_le_mul_add_pred hb]; rw [← mul_assoc] at hd; calc d ≤ 16*u*b := hd
                                                                                                 _ = b*(16*u) := by ring
                                                                                                 _ ≤ _ := Nat.le_add_right _ _
  have up (D : ℕ) (hD : D ≤ 16*u+1) : nd D ≤ (A - C + τ + e₃) + 2*C/(20*u : ℕ)*D ∧ (A - C - τ - e₃) + 2*C/(20*u : ℕ)*D ≤ nd D ∧
      0 ≤ Z.anod m θ (baseW (20*u) X₀ X₁) u b D ∧ Z.anod m θ (baseW (20*u) X₀ X₁) u b D ≤ 2*α := by
    obtain ⟨π, y, hπ, hy, p0, p1, y0, y1, py, m1, m2, a1, a2⟩ := nf D (by omega)
    have π0 : π = 0 := by
      rw [hπ]
      refine uw_zero hX₀ hX (by omega) (nu.X4.trans ?_)
      have h3 : 4*u ≤ dep (20*u) (20*u-1-D) + 1 + 1 := by unfold dep; omega
      have h4 : ((4*u : ℕ):ℝ) ≤ ((dep (20*u) (20*u-1-D) + 1 + 1 : ℕ):ℝ) := by exact_mod_cast h3
      push_cast at h4; linarith
    have e : 2*C/(20*u : ℕ)*D = 2*C*y := by rw [hy]; ring
    rw [π0] at m1 m2
    rw [e]
    exact ⟨by linarith, by linarith, a1, a2.trans (by nlinarith)⟩
  have L1 := itp_lin hb (A - C + τ + e₃) (2*C/(20*u : ℕ)) d
  have L2 := itp_lin hb (A - C - τ - e₃) (2*C/(20*u : ℕ)) d
  have ed : 2*C/(20*u : ℕ)*((d:ℝ)/b) = 2*C*((d:ℝ)/(20*(u*b) : ℕ)) := by rw [Me, div_mul_eq_div_div]; ring
  rw [ed] at L1 L2
  have m1 := (itp_le_at (d := d) hb (up _ (by omega)).1 (up _ (by omega)).1).trans_eq L1
  have m2 := L2.symm.le.trans (itp_le_at (d := d) hb (up _ (by omega)).2.1 (up _ (by omega)).2.1)
  have a1 := (itp_const hb 0 d).symm.le.trans (itp_le_at (d := d) hb (up _ (by omega)).2.2.1 (up _ (by omega)).2.2.1)
  have a2 := (itp_le_at (d := d) hb (up _ (by omega)).2.2.2 (up _ (by omega)).2.2.2).trans_eq (itp_const hb (2*α) d)
  -- strings
  have y0 : 0 ≤ (d:ℝ)/(20*(u*b) : ℕ) := by positivity
  have y1 : (d:ℝ)/(20*(u*b) : ℕ) ≤ 1 := by rw [Me, div_le_one (mul_pos n0 b0), ← Me]; exact_mod_cast (by omega : d ≤ 20*(u*b))
  obtain ⟨s1, s2⟩ := str_tilt hu hb hX₀ hX nu C0 y0 y1
  obtain ⟨c1, c2⟩ := cnl_ch P₁ (by omega) d
  have r1 := ref_len hu hb (q := q) (P₀ := P₀) (P₁ := P₁) d
  have r2 : 0 ≤ lenOf (zref hu hb q P₀ P₁) d := mean_nn _ fun _ => sum_nonneg fun _ _ => ch_nn _
  have S0 : (0:ℝ) ≤ Fintype.card Z.An := Nat.cast_nonneg _
  have se : (Fintype.card Z.An : ℝ) * slen hu hb q L P₀ P₁ d = Fintype.card Z.An * (lenOf (zref hu hb q P₀ P₁) d + cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d) +
      Fintype.card Z.An * ((28*L-2) * (1 - (d:ℝ)/(20*(u*b) : ℕ))/((20*u : ℕ)*b)) := by rw [slen_split hu hb (by omega) (by omega), mul_add, Me]
  have k1 := mul_le_mul_of_nonneg_left (add_le_add r1 c2) S0
  have k2 := mul_nonneg S0 (add_nonneg r2 c1)
  have E0 : 0 ≤ 2*(Fintype.card Z.Ed : ℝ)/b^2 := by positivity
  rw [se]
  constructor <;> linarith

/-- Total of the lengths of a reference string. -/
theorem slen_sum (hu : 0 < u) (hb : 0 < b) (hL : 1 ≤ L) : ∑ d ∈ Ico 1 (20*(u*b)), slen hu hb q L P₀ P₁ d ≤ q + 14*L + 13 := by
  have hM := Nat.mul_pos hu hb
  have M0 : (0:ℝ) < (20*(u*b) : ℕ) := by exact_mod_cast (by omega : 0 < 20*(u*b))
  have sub : Ico 1 (20*(u*b)) ⊆ range (20*(u*b)) := fun d hd => mem_range.2 (mem_Ico.1 hd).2
  have nn {r : ℕ} (p : Law (Fin (r+1) → Fin (20*(u*b)))) (d : ℕ) : 0 ≤ lenOf p d := mean_nn _ fun _ => sum_nonneg fun _ _ => ch_nn _
  have a1 := (sum_le_sum_of_subset_of_nonneg sub fun d _ _ => nn (zref hu hb q P₀ P₁) d).trans_eq (sum_lenOf _)
  have a2 := (sum_le_sum_of_subset_of_nonneg sub fun d _ _ => nn (win14 hu hb) d).trans_eq (sum_lenOf _)
  have a3 : ∑ d ∈ Ico 1 (20*(u*b)), cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d ≤ 1 := by
    refine (cnl_sum fun y => mean_nn _ fun _ => ch_nn _).trans_eq ?_
    rw [← mean_sum]
    have : ∀ a : Fin (20*(u*b)), ∑ x ∈ range (20*(u*b)), ch ((a:ℕ) = x) = 1 := fun a => sum_ch a.2
    simp only [this, constant]
  have a4 : ∑ d ∈ Ico 1 (20*(u*b)), 2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2 ≤ 1 := by
    rw [sum_congr rfl fun d hd => (cnl_un (M := 20*(u*b)) (mem_Ico.1 hd).2.le).symm]
    refine (cnl_sum fun y => by positivity).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_one_div_cancel M0.ne']
  unfold slen
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have L0 : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have L1 : (0:ℝ) ≤ L-1 := by rw [sub_nonneg]; exact_mod_cast hL
  have b1 := mul_le_mul_of_nonneg_left a2 L0
  have b2 := mul_le_mul_of_nonneg_left a4 L1
  push_cast at a1 b1
  linarith

omit [DecidableEq St] in
/-- **Total of the lengths.** -/
theorem len_total (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) B ω) (fit : Z.Fit nd u b m T H θ X₀ X₁ A C τ e₃ κ e)
    (hX₀ : 0 < X₀) (hX : X₀ < X₁) (hL : 1 ≤ L) (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) {K s₁ ε ζ : ℝ} {vd : ℕ → ℝ} (hK : 0 ≤ K) (ε0 : 0 ≤ ε) (ζ1 : ζ ≤ 1)
    (hh : ∀ d ≤ 16*(u*b), hl Z nd hu hb q L m θ (baseW (20*u) X₀ X₁) P₀ P₁ vd K d ≤ K) (hvs : (16*(u*b) : ℕ) - s₁ ≤ ∑ d ∈ Ico 1 (16*(u*b)+1), vd d)
    (hG : Fintype.card Z.Ed + Fintype.card Z.An * (q+14*L+14) + 32*u*Fintype.card Z.Ed/b + s₁ + ε*(20*(u*b) : ℕ) + b*(3*X₁+4) + 1 ≤ (20*(u*b) : ℕ)) :
    0 ≤ ∑ d ∈ range (16*(u*b)+1), min (hl Z nd hu hb q L m θ (baseW (20*u) X₀ X₁) P₀ P₁ vd K d) K + ∑ d ∈ Ico (16*(u*b)+1) (20*(u*b)), itp b (gl Z nd u b q L m θ (baseW (20*u) X₀ X₁) (tgn (20*u) X₀ X₁ ε ζ)) d := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have hM := Nat.mul_pos hu hb
  have hN : 0 < 20*u := by omega
  have S0 : (0:ℝ) ≤ Fintype.card Z.An := Nat.cast_nonneg _
  -- short lengths
  have a1 : ∑ d ∈ range (16*(u*b)+1), min (hl Z nd hu hb q L m θ (baseW (20*u) X₀ X₁) P₀ P₁ vd K d) K = K + ∑ d ∈ Ico 1 (16*(u*b)+1), (vd d - (itp b nd d + 2*Fintype.card Z.Ed/b^2) -
      itp b (Z.anod m θ (baseW (20*u) X₀ X₁) u b) d - Fintype.card Z.An * slen hu hb q L P₀ P₁ d) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
    refine congrArg₂ (· + ·) (by unfold hl; rw [if_pos rfl, min_self]) (sum_congr rfl fun d hd => ?_)
    have hd' := mem_Ico.1 hd
    rw [min_eq_left (hh d (by omega))]; unfold hl; rw [if_neg (by omega)]
  -- long lengths
  have a2 : ∀ d ∈ Ico (16*(u*b)+1) (20*(u*b)), itp b (gl Z nd u b q L m θ (baseW (20*u) X₀ X₁) (tgn (20*u) X₀ X₁ ε ζ)) d = itp b (tgn (20*u) X₀ X₁ ε ζ) d - itp b nd d -
      itp b (Z.anod m θ (baseW (20*u) X₀ X₁) u b) d - Fintype.card Z.An * slen hu hb q L P₀ P₁ d := fun d hd => by
    have hd' := mem_Ico.1 hd
    rw [show slen hu hb q L P₀ P₁ d = itp b (snod u b q L) d from str_long hu hb hP₀ hP₁ (by omega) hd'.2]
    unfold itp gl; ring
  have a3 : ∀ d, 1 - ε - itp b (fun D => if D < 20*u then uw (20*u) X₀ X₁ (20*u-1-D) else 1) d ≤ itp b (tgn (20*u) X₀ X₁ ε ζ) d := fun d => by
    have h2 : itp b (fun D => (1-ε) - (if D < 20*u then uw (20*u) X₀ X₁ (20*u-1-D) else 1)) d ≤ itp b (tgn (20*u) X₀ X₁ ε ζ) d := itp_mono hb (fun D => by
      unfold tgn; split_ifs
      · have := mul_le_mul_of_nonneg_right ζ1 (uw_nn (N := 20*u) (X₀ := X₀) (X₁ := X₁) (20*u-1-D)); linarith
      · linarith) d
    have h3 : itp b (fun D => (1-ε) - (if D < 20*u then uw (20*u) X₀ X₁ (20*u-1-D) else 1)) d = 1 - ε - itp b (fun D => if D < 20*u then uw (20*u) X₀ X₁ (20*u-1-D) else 1) d := by
      rw [itp_sub, itp_const hb (1-ε) d]
    exact h3 ▸ h2
  have vn : ∀ D, 0 ≤ (if D < 20*u then uw (20*u) X₀ X₁ (20*u-1-D) else 1) := fun D => by split_ifs; exacts [uw_nn _, zero_le_one]
  have a4 : ∑ d ∈ Ico (16*(u*b)+1) (20*(u*b)), itp b (fun D => if D < 20*u then uw (20*u) X₀ X₁ (20*u-1-D) else 1) d ≤ b*(2*X₁+4) := by
    refine (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (by omega : 1 ≤ 16*(u*b)+1)) fun d _ _ => ?_).trans ?_
    · refine (itp_const hb 0 d).symm.le.trans (itp_mono hb vn d)
    rw [← mul_assoc]
    refine (itp_sum hb hN vn).trans (mul_le_mul_of_nonneg_left ?_ b0.le)
    beta_reduce
    rw [if_neg (lt_irrefl _), if_pos hN]
    have h3 : ∑ D ∈ Ico 1 (20*u), (if D < 20*u then uw (20*u) X₀ X₁ (20*u-1-D) else 1) + uw (20*u) X₀ X₁ (20*u-1-0) = ∑ k ∈ range (20*u), uw (20*u) X₀ X₁ k := by
      rw [← sum_range_reflect, range_eq_Ico, sum_eq_sum_Ico_succ_bot hN, add_comm]
      exact congrArg _ (sum_congr rfl fun D hD => if_pos (mem_Ico.1 hD).2)
    have h4 : ∑ k ∈ range (20*u), uw (20*u) X₀ X₁ k ≤ ∑ k ∈ range (2*(20*u)), uw (20*u) X₀ X₁ k := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => uw_nn k
    have h5 := uw_sum (N := 20*u) hX₀ hX hN
    have h6 := uw_nn (N := 20*u) (X₀ := X₀) (X₁ := X₁) (20*u-1-0)
    linarith
  have a5 : ((20*(u*b) - (16*(u*b)+1) : ℕ):ℝ) * (1-ε) - b*(2*X₁+4) ≤ ∑ d ∈ Ico (16*(u*b)+1) (20*(u*b)), itp b (tgn (20*u) X₀ X₁ ε ζ) d := by
    refine le_trans ?_ (sum_le_sum fun d _ => a3 d)
    rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]; linarith
  -- totals
  have t1 := fit.tot
  have t2 := anod_sum hu hb hH hw ok h0 h1 hs
  have t3 := mul_le_mul_of_nonneg_left (slen_sum (q := q) (P₀ := P₀) (P₁ := P₁) hu hb hL) S0
  have cons (f : ℕ → ℝ) : ∑ d ∈ Ico 1 (20*(u*b)), f d = ∑ d ∈ Ico 1 (16*(u*b)+1), f d + ∑ d ∈ Ico (16*(u*b)+1) (20*(u*b)), f d := (sum_Ico_consecutive f (by omega) (by omega)).symm
  rw [cons] at t1 t2 t3
  rw [a1, sum_congr rfl a2]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum]
  have c1 : ((20*(u*b) - (16*(u*b)+1) : ℕ):ℝ) = 4*(u*b) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c1] at a5
  have c2 : ((16*(u*b)+1-1 : ℕ):ℝ) * (2*Fintype.card Z.Ed/b^2) = 32*u*Fintype.card Z.Ed/b := by rw [Nat.add_sub_cancel]; push_cast; field_simp; ring
  rw [c2]
  push_cast at hG hvs
  have ub : (0:ℝ) ≤ u*b := by positivity
  have e1 := mul_nonneg ε0 ub
  have s2 : (Fintype.card Z.An : ℝ) * (q+14*L+14) = Fintype.card Z.An * (q+14*L+13) + Fintype.card Z.An := by ring
  rw [s2] at hG
  linarith
end LargeTrees.LongChains
