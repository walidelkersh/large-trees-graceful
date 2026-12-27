import LargeTrees.LongChains.Tilts.Loads

/-! Marginals of tilted vertices of the main rows. -/

noncomputable section

namespace LargeTrees.LongChains
open Finset

/-- Depth block of a tilted vertex with base block `q` and noise `e`. -/
def tpos (c : Bool) (N : ℕ) (θ s : ℝ) (q : ℕ) (e : ℤ) : ℤ := q + ⌊s*θ*dsk c N q⌋ + e

/-- Weight of the bases that send a tilted vertex to depth block `j` (`h ∈ {0,1}` is its side). -/
def tcnt (c : Bool) (N m : ℕ) (θ s : ℝ) (h : ℕ) (w : ℕ → ℝ) (j : ℤ) : ℝ :=
  (∑ k ∈ range (2*N-1), w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h)/2) e = j).card : ℝ)) / (2*m+1)

/-- Weight of the bases that give an edge at a tilted vertex the deficit index `K`. -/
def tdef (c : Bool) (N m : ℕ) (θ s : ℝ) (h : ℕ) (w : ℕ → ℝ) (K : ℤ) : ℝ :=
  (∑ k ∈ range (2*N-1), w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h)/2) e + ((k+1-h)/2 : ℕ) = K).card : ℝ)) / (2*m+1)

/-- Slowly varying base weights that vanish near both ends. -/
structure Slow (N m : ℕ) (θ : ℝ) (w : ℕ → ℝ) (B ω : ℝ) : Prop where
  nn : ∀ k, 0 ≤ w k
  le : ∀ k, w k ≤ B
  supp : ∀ k, w k ≠ 0 → 16*(m+1) ≤ k ∧ k + 16*(m+1) ≤ 2*N-2
  slow : ∀ k k' : ℕ, k ≤ 2*N-2 → k' ≤ 2*N-2 → |(k:ℝ) - k'| ≤ 2*m + 4 + θ*min (k:ℝ) (2*N-k) → |w k - w k'| ≤ ω

variable {c : Bool} {N m : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ}

private lemma slow_B_nonneg (h : Slow N m θ w B ω) : 0 ≤ B :=
  (h.nn 0).trans (h.le 0)

private lemma slow_omega_nonneg (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h : Slow N m θ w B ω) : 0 ≤ ω := by
  have h00 := h.slow 0 0 (by omega) (by omega) (by
    rw [Nat.cast_zero, sub_self, abs_zero, sub_zero, min_eq_left (by positivity)]
    positivity)
  exact (abs_nonneg _).trans h00

private lemma w_two_j_succ_diff (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h : Slow N m θ w B ω)
    {j : ℕ} (hj : j < N) : |w (2 * j) - w (2 * j + 1)| ≤ ω := by
  have hω0 : 0 ≤ ω := slow_omega_nonneg hN h0 h
  by_cases hj' : 2 * j + 1 ≤ 2 * N - 2
  · refine h.slow (2 * j) (2 * j + 1) (by omega) hj' ?_
    have hdiff : |((2 * j : ℕ) : ℝ) - ((2 * j + 1 : ℕ) : ℝ)| = 1 := by
      push_cast
      rw [show (2 * (j : ℝ) - (2 * (j : ℝ) + 1)) = -1 by ring, abs_neg, abs_one]
    have hmin : 0 ≤ min ((2 * j : ℕ) : ℝ) (2 * N - ((2 * j : ℕ) : ℝ)) := by
      refine le_min (Nat.cast_nonneg _) ?_
      have h2jN : ((2 * j : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      push_cast at h2jN ⊢
      linarith
    rw [hdiff]
    have hθmin : 0 ≤ θ * min ((2 * j : ℕ) : ℝ) (2 * N - ((2 * j : ℕ) : ℝ)) := mul_nonneg h0 hmin
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · have hw0 : w (2 * j) = 0 := by
      by_contra hne
      have hs := h.supp (2 * j) hne
      omega
    have hw1 : w (2 * j + 1) = 0 := by
      by_contra hne
      have hs := h.supp (2 * j + 1) hne
      omega
    rw [hw0, hw1, sub_self, abs_zero]
    exact hω0

private lemma abs_dsp_le_left (hN : 1 ≤ N) (q : ℕ) : |dsk c N q| ≤ q := by
  have hd := dsk_disp (c := c) (show (0 : ℝ) < N by exact_mod_cast hN)
  have h := hd.lip q 0
  rw [hd.zlo, sub_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)] at h
  exact h

private lemma abs_dsp_le_right (hN : 1 ≤ N) {q : ℕ} (hq : q ≤ N) : |dsk c N q| ≤ (N : ℝ) - q := by
  have hd := dsk_disp (c := c) (show (0 : ℝ) < N by exact_mod_cast hN)
  have h := hd.lip q N
  rw [hd.zhi, sub_zero] at h
  have hqN : (q : ℝ) ≤ N := Nat.cast_le.2 hq
  rw [abs_sub_comm (q : ℝ) N, abs_of_nonneg (sub_nonneg.2 hqN)] at h
  exact h

private lemma win_bounds_of_tpos (s : ℝ) {q j : ℕ} {e : ℤ}
    (he : e ∈ Icc (-(m : ℤ)) m) (ht : tpos c N θ s q e = (j : ℤ)) :
    (j : ℝ) - m ≤ q + s * θ * dsk c N q ∧ (q : ℝ) + s * θ * dsk c N q < j + m + 1 := by
  rw [mem_Icc] at he
  rw [tpos] at ht
  have hwin := win_iff (c := c) (N := N) (θ := θ) s (j : ℤ) (m : ℤ) (q : ℤ)
  simp only [Int.cast_natCast] at hwin
  exact hwin.1 ⟨by omega, by omega⟩

private lemma filter_tpos_card (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) {s : ℝ} (hs : |s| = 1)
    {j : ℕ} (hjm : m ≤ j) (hjN : j + m + 1 ≤ N) (q : ℕ) :
    (((Icc (-(m : ℤ)) m).filter fun e => tpos c N θ s q e = (j : ℤ)).card : ℝ) =
      if (q : ℤ) ∈ win c N θ s ((j : ℝ) - m) ((j : ℝ) + m + 1) then 1 else 0 := by
  have ha : (0 : ℝ) ≤ (j : ℝ) - m := sub_nonneg.2 (Nat.cast_le.2 hjm)
  have hb : (j : ℝ) + m + 1 ≤ N := by
    have h'' : ((j + m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hjN
    push_cast at h''
    exact h''
  have hmem := mem_win (c := c) hN h0 h1 hs ha hb (q : ℤ)
  have hwin := win_iff (c := c) (N := N) (θ := θ) s (j : ℤ) (m : ℤ) (q : ℤ)
  simp only [Int.cast_natCast] at hmem hwin
  by_cases hq : (q : ℤ) ∈ win c N θ s ((j : ℝ) - m) ((j : ℝ) + m + 1)
  · rw [if_pos hq]
    have hbounds := hwin.2 (hmem.1 hq)
    let e₀ : ℤ := (j : ℤ) - ((q : ℤ) + ⌊s * θ * dsk c N q⌋)
    have he₀ : e₀ ∈ Icc (-(m : ℤ)) m := mem_Icc.2 ⟨by omega, by omega⟩
    have hfilt : (Icc (-(m : ℤ)) m).filter (fun e => tpos c N θ s q e = (j : ℤ)) = {e₀} := by
      ext e
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, ht⟩
        unfold tpos at ht
        omega
      · rintro rfl
        exact ⟨he₀, by unfold tpos; dsimp [e₀]; omega⟩
    rw [hfilt, card_singleton, Nat.cast_one]
  · rw [if_neg hq]
    have hfilt : (Icc (-(m : ℤ)) m).filter (fun e => tpos c N θ s q e = (j : ℤ)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro e he ht
      exact hq (hmem.2 (win_bounds_of_tpos s he ht))
    rw [hfilt, card_empty, Nat.cast_zero]

private lemma tcnt_eq_zero_of_out (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2)
    (h : Slow N m θ w B ω) {s : ℝ} (hs : |s| = 1) {h' : ℕ} (hh' : h' ≤ 1)
    {j : ℕ} (hj_out : j < m ∨ N < j + m + 1) :
    tcnt c N m θ s h' w j = 0 := by
  unfold tcnt
  rw [sum_eq_zero, zero_div]
  intro k hk
  by_cases hw : w k = 0
  · rw [hw, zero_mul]
  · obtain ⟨hlo, hhi⟩ := h.supp k hw
    have hk' : k ≤ 2 * N - 2 := by rw [mem_range] at hk; omega
    set q : ℕ := (k + h') / 2
    have hqN : q ≤ N := by dsimp [q]; omega
    have hfilt : (Icc (-(m : ℤ)) m).filter (fun e => tpos c N θ s q e = (j : ℤ)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro e he ht
      have hbounds := win_bounds_of_tpos (c := c) s he ht
      have hdsp_abs : |s * θ * dsk c N q| = θ * |dsk c N q| := by
        rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg h0]
      have hleft : |s * θ * dsk c N q| ≤ 1 / 2 * (q : ℝ) := by
        rw [hdsp_abs]
        exact mul_le_mul h1 (abs_dsp_le_left hN q) (abs_nonneg _) (by norm_num)
      have hright : |s * θ * dsk c N q| ≤ 1 / 2 * ((N : ℝ) - q) := by
        rw [hdsp_abs]
        exact mul_le_mul h1 (abs_dsp_le_right hN hqN) (abs_nonneg _) (by norm_num)
      have hleft' := abs_le.1 hleft
      have hright' := abs_le.1 hright
      rcases hj_out with hjm | hjN
      · have hjm' : (j : ℝ) + m + 1 ≤ 2 * m := by
          have : j + m + 1 ≤ 2 * m := by omega
          have h'' : ((j + m + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_le.2 this
          push_cast at h''
          exact h''
        have hq_lt : (q : ℝ) < 4 * m := by linarith [hbounds.2, hleft'.1, hjm']
        have hq_nat : q < 4 * m := by
          by_contra hge
          have h'' : ((4 * m : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 (not_lt.1 hge)
          push_cast at h''
          linarith
        dsimp [q] at hq_nat
        omega
      · have hjN' : (N : ℝ) ≤ j + m := by
          have : N ≤ j + m := by omega
          have h'' : (N : ℝ) ≤ ((j + m : ℕ) : ℝ) := Nat.cast_le.2 this
          push_cast at h''
          exact h''
        have hNq_le : (N : ℝ) - q ≤ 4 * m := by linarith [hbounds.1, hright'.2, hjN']
        have hNq_nat : N - q ≤ 4 * m := by
          by_contra hgt
          have h'' : ((4 * m : ℕ) : ℝ) < ((N - q : ℕ) : ℝ) := Nat.cast_lt.2 (not_le.1 hgt)
          rw [Nat.cast_sub hqN] at h''
          push_cast at h''
          linarith
        dsimp [q] at hNq_nat
        omega
    rw [hfilt, card_empty, Nat.cast_zero, mul_zero]

private lemma w_eq_zero_of_out (h : Slow N m θ w B ω) {j : ℕ} (hj_out : j < m ∨ N < j + m + 1) :
    w (2 * j) = 0 ∧ w (2 * j + 1) = 0 := by
  constructor
  · by_contra hw
    have hs := h.supp (2 * j) hw
    omega
  · by_contra hw
    have hs := h.supp (2 * j + 1) hw
    omega

private lemma slow_diff_of_win (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2)
    (h : Slow N m θ w B ω) {s : ℝ} (hs : |s| = 1) {h' : ℕ} (hh' : h' ≤ 1)
    {j : ℕ} (hjm : m ≤ j) (hjN : j + m + 1 ≤ N)
    {k : ℕ} (hk : k ∈ range (2 * N - 1))
    (hq : (((k + h') / 2 : ℕ) : ℤ) ∈ win c N θ s ((j : ℝ) - m) ((j : ℝ) + m + 1)) :
    |w k - w (2 * j)| ≤ ω := by
  have hk' : k ≤ 2 * N - 2 := by rw [mem_range] at hk; omega
  have hj' : 2 * j ≤ 2 * N - 2 := by omega
  set q : ℕ := (k + h') / 2
  have hqN : q ≤ N := by dsimp [q]; omega
  have ha : (0 : ℝ) ≤ (j : ℝ) - m := sub_nonneg.2 (Nat.cast_le.2 hjm)
  have hb : (j : ℝ) + m + 1 ≤ N := by
    have h'' : ((j + m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hjN
    push_cast at h''
    exact h''
  have hbounds := (mem_win hN h0 h1 hs ha hb (q : ℤ)).1 hq
  simp only [Int.cast_natCast] at hbounds
  have hdsp_abs : |s * θ * dsk c N q| = θ * |dsk c N q| := by
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg h0]
  have hk_q1 : 2 * (q : ℝ) ≤ (k : ℝ) + 1 := by
    have h'' : ((2 * q : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.2 (by dsimp [q]; omega)
    push_cast at h''
    exact h''
  have hk_q2 : (k : ℝ) ≤ 2 * (q : ℝ) + 1 := by
    have h'' : (k : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := Nat.cast_le.2 (by dsimp [q]; omega)
    push_cast at h''
    exact h''
  have hdsp_le : 2 * |dsk c N q| ≤ min (k : ℝ) (2 * N - k) + 1 := by
    have hL : 2 * |dsk c N q| - 1 ≤ (k : ℝ) := by linarith [abs_dsp_le_left (c := c) hN q]
    have hR : 2 * |dsk c N q| - 1 ≤ 2 * N - (k : ℝ) := by
      linarith [abs_dsp_le_right (c := c) hN hqN]
    linarith [le_min hL hR]
  have hqj : |(q : ℝ) - j| ≤ (m : ℝ) + 1 + θ * |dsk c N q| := by
    have hs_le : -(θ * |dsk c N q|) ≤ s * θ * dsk c N q ∧ s * θ * dsk c N q ≤ θ * |dsk c N q| := by
      rw [← hdsp_abs]
      exact abs_le.1 le_rfl
    exact abs_le.2 ⟨by linarith [hbounds.1, hs_le.2], by linarith [hbounds.2, hs_le.1]⟩
  have hkq : |(k : ℝ) - 2 * q| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  refine h.slow k (2 * j) hk' hj' ?_
  have htri : |(k : ℝ) - 2 * (j : ℝ)| ≤ |(k : ℝ) - 2 * q| + 2 * |(q : ℝ) - j| := by
    have heq : (k : ℝ) - 2 * (j : ℝ) = ((k : ℝ) - 2 * q) + 2 * ((q : ℝ) - j) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hθmin : θ * (2 * |dsk c N q|) ≤ θ * (min (k : ℝ) (2 * N - k) + 1) :=
    mul_le_mul_of_nonneg_left hdsp_le h0
  have hcast : ((2 * j : ℕ) : ℝ) = 2 * (j : ℝ) := by push_cast; ring
  rw [hcast]
  linarith [htri, hkq, hqj, hθmin, h1]

private lemma sum_div_two (f : ℕ → ℝ) : ∀ n, ∑ k ∈ range (2 * n), f (k / 2) = 2 * ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_div_two f n, sum_range_succ, show 2 * n / 2 = n by omega,
      show (2 * n + 1) / 2 = n by omega]
    ring

private lemma sum_shift_div_two (hN : 1 ≤ N) (f : ℕ → ℝ) {h' : ℕ} (hh' : h' ≤ 1) :
    ∑ k ∈ range (2 * N - 1), f ((k + h') / 2) =
      2 * ∑ q ∈ range N, f q - (if h' = 0 then f (N - 1) else f 0) := by
  have hdiv := sum_div_two f N
  have hlen : 2 * N = (2 * N - 1) + 1 := by omega
  rcases Nat.eq_zero_or_pos h' with rfl | hpos
  · rw [if_pos rfl]
    have h1 : ∑ k ∈ range (2 * N), f (k / 2) =
        (∑ k ∈ range (2 * N - 1), f (k / 2)) + f ((2 * N - 1) / 2) := by
      conv_lhs => rw [hlen, sum_range_succ]
    have h2 : (2 * N - 1) / 2 = N - 1 := by omega
    rw [hdiv, h2] at h1
    simp only [add_zero]
    linarith
  · have h'1 : h' = 1 := by omega
    subst h'1
    rw [if_neg (by omega)]
    have h1 : ∑ k ∈ range (2 * N), f (k / 2) =
        (∑ k ∈ range (2 * N - 1), f ((k + 1) / 2)) + f (0 / 2) := by
      conv_lhs => rw [hlen, sum_range_succ']
    have h02 : 0 / 2 = 0 := rfl
    rw [hdiv, h02] at h1
    linarith

private lemma sum_win_indicator (W : Finset ℤ) (hW : W ⊆ Ico (0 : ℤ) N) :
    ∑ q ∈ range N, (if (q : ℤ) ∈ W then (1 : ℝ) else 0) = (W.card : ℝ) := by
  have himg : ((range N).filter fun q : ℕ => (q : ℤ) ∈ W).image (fun q : ℕ => (q : ℤ)) = W := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (mem_filter.1 hq).2
    · intro hxW
      have hxIco := mem_Ico.1 (hW hxW)
      have hxcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hxIco.1
      refine ⟨x.toNat, mem_filter.2 ⟨mem_range.2 ?_, ?_⟩, hxcast⟩
      · exact_mod_cast (show (x.toNat : ℤ) < N by rw [hxcast]; exact hxIco.2)
      · rwa [hxcast]
  have hcard : ((range N).filter fun q : ℕ => (q : ℤ) ∈ W).card = W.card := by
    conv_rhs => rw [← himg]
    exact (card_image_of_injective _ (Nat.cast_injective (R := ℤ))).symm
  rw [← hcard, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : (q : ℤ) ∈ W <;> simp [hq]

private lemma ends_not_mem_win (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2)
    (h : Slow N m θ w B ω) {s : ℝ} (hs : |s| = 1)
    {j : ℕ} (hjm : m ≤ j) (hjN : j + m + 1 ≤ N) (hw : w (2 * j) ≠ 0) :
    (0 : ℤ) ∉ win c N θ s ((j : ℝ) - m) ((j : ℝ) + m + 1) ∧
      ((N - 1 : ℕ) : ℤ) ∉ win c N θ s ((j : ℝ) - m) ((j : ℝ) + m + 1) := by
  obtain ⟨hlo, hhi⟩ := h.supp (2 * j) hw
  have ha : (0 : ℝ) ≤ (j : ℝ) - m := sub_nonneg.2 (Nat.cast_le.2 hjm)
  have hb : (j : ℝ) + m + 1 ≤ N := by
    have h'' : ((j + m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hjN
    push_cast at h''
    exact h''
  constructor
  · intro hmem0
    have hwin0 := (mem_win hN h0 h1 hs ha hb 0).1 hmem0
    have hdsp0 : dsk c N (0 : ℝ) = 0 := (dsk_disp (show (0 : ℝ) < N by exact_mod_cast hN)).zlo
    rw [Int.cast_zero, hdsp0, mul_zero, add_zero] at hwin0
    have hjle : j ≤ m := by
      by_contra hlt
      have h'' : (m : ℝ) < (j : ℝ) := Nat.cast_lt.2 (not_le.1 hlt)
      linarith [hwin0.1]
    omega
  · intro hmemN
    have hwinN := (mem_win hN h0 h1 hs ha hb ((N - 1 : ℕ) : ℤ)).1 hmemN
    simp only [Int.cast_natCast] at hwinN
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    have hdspN : |dsk c N ((N - 1 : ℕ) : ℝ)| ≤ 1 := by
      have hle := abs_dsp_le_right (c := c) hN (Nat.sub_le N 1)
      linarith
    have hterm : |s * θ * dsk c N ((N - 1 : ℕ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg h0]
      exact (mul_le_mul h1 hdspN (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hterm' := (abs_le.1 hterm).1
    have hlow : (j : ℝ) + m + 8 ≤ N := by
      have : j + m + 8 ≤ N := by omega
      have h'' : ((j + m + 8 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 this
      push_cast at h''
      exact h''
    linarith [hwinN.2, hterm', hcast, hlow]

private lemma tcnt_approx (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2)
    (h : Slow N m θ w B ω) {s : ℝ} (hs : |s| = 1) {h' : ℕ} (hh' : h' ≤ 1)
    {j : ℕ} (hjm : m ≤ j) (hjN : j + m + 1 ≤ N) :
    |tcnt c N m θ s h' w j -
        2 * w (2 * j) * ((win c N θ s ((j : ℝ) - m) ((j : ℝ) + m + 1)).card : ℝ) / (2 * m + 1)| ≤
      ω * (2 * ((win c N θ s ((j : ℝ) - m) ((j : ℝ) + m + 1)).card : ℝ)) / (2 * m + 1) := by
  set W := win c N θ s ((j : ℝ) - m) ((j : ℝ) + m + 1)
  let ind : ℕ → ℝ := fun q => if (q : ℤ) ∈ W then 1 else 0
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  have hω0 : 0 ≤ ω := slow_omega_nonneg hN h0 h
  have hsum_cnt :
      ∑ k ∈ range (2 * N - 1),
          w k * (((Icc (-(m : ℤ)) m).filter fun e => tpos c N θ s ((k + h') / 2) e = (j : ℤ)).card : ℝ) =
        ∑ k ∈ range (2 * N - 1), w k * ind ((k + h') / 2) := by
    refine sum_congr rfl fun k _ => ?_
    dsimp only [ind, W]
    rw [filter_tpos_card hN h0 h1 hs hjm hjN ((k + h') / 2)]
  have hsplit :
      ∑ k ∈ range (2 * N - 1), w k * ind ((k + h') / 2) =
        (∑ k ∈ range (2 * N - 1), (w k - w (2 * j)) * ind ((k + h') / 2)) +
          w (2 * j) * ∑ k ∈ range (2 * N - 1), ind ((k + h') / 2) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hW_sub : W ⊆ Ico (0 : ℤ) N := by
    dsimp [W]
    unfold win
    exact filter_subset _ _
  have hind_sum :
      ∑ k ∈ range (2 * N - 1), ind ((k + h') / 2) =
        2 * (W.card : ℝ) - (if h' = 0 then ind (N - 1) else ind 0) := by
    rw [sum_shift_div_two hN ind hh', sum_win_indicator W hW_sub]
  have hind_nn : ∀ x : ℕ, 0 ≤ ind x := fun x => by
    dsimp only [ind]
    split_ifs <;> norm_num
  have hind_le : ∑ k ∈ range (2 * N - 1), ind ((k + h') / 2) ≤ 2 * (W.card : ℝ) := by
    rw [hind_sum]
    have hnn : 0 ≤ if h' = 0 then ind (N - 1) else ind 0 := by
      split_ifs <;> apply hind_nn
    linarith
  have herr :
      |∑ k ∈ range (2 * N - 1), (w k - w (2 * j)) * ind ((k + h') / 2)| ≤ ω * (2 * (W.card : ℝ)) := by
    have h1' :
        |∑ k ∈ range (2 * N - 1), (w k - w (2 * j)) * ind ((k + h') / 2)| ≤
          ∑ k ∈ range (2 * N - 1), |(w k - w (2 * j)) * ind ((k + h') / 2)| :=
      abs_sum_le_sum_abs _ _
    have h2' :
        ∑ k ∈ range (2 * N - 1), |(w k - w (2 * j)) * ind ((k + h') / 2)| ≤
          ∑ k ∈ range (2 * N - 1), ω * ind ((k + h') / 2) := by
      refine sum_le_sum fun k hk => ?_
      dsimp only [ind]
      by_cases hq : (((k + h') / 2 : ℕ) : ℤ) ∈ W
      · rw [if_pos hq, mul_one, mul_one]
        exact slow_diff_of_win hN h0 h1 h hs hh' hjm hjN hk hq
      · rw [if_neg hq, mul_zero, mul_zero, abs_zero]
    have h3' : ∑ k ∈ range (2 * N - 1), ω * ind ((k + h') / 2) ≤ ω * (2 * (W.card : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hind_le hω0
    exact h1'.trans (h2'.trans h3')
  have hmain : w (2 * j) * ∑ k ∈ range (2 * N - 1), ind ((k + h') / 2) = 2 * w (2 * j) * (W.card : ℝ) := by
    by_cases hw0 : w (2 * j) = 0
    · rw [hw0, zero_mul, mul_zero, zero_mul]
    · have hends := ends_not_mem_win (c := c) hN h0 h1 h hs hjm hjN hw0
      have hind0 : ind 0 = 0 := by dsimp only [ind]; rw [Nat.cast_zero, if_neg hends.1]
      have hindN : ind (N - 1) = 0 := by dsimp only [ind]; rw [if_neg hends.2]
      have hsub0 : (if h' = 0 then ind (N - 1) else ind 0) = 0 := by
        by_cases hh0 : h' = 0 <;> simp [hh0, hind0, hindN]
      rw [hind_sum, hsub0, sub_zero]
      ring
  have hnum :
      |tcnt c N m θ s h' w j - 2 * w (2 * j) * (W.card : ℝ) / (2 * m + 1)| =
        |∑ k ∈ range (2 * N - 1), (w k - w (2 * j)) * ind ((k + h') / 2)| / (2 * m + 1) := by
    unfold tcnt
    rw [hsum_cnt, hsplit, hmain, ← sub_div, add_sub_cancel_right, abs_div, abs_of_pos hM]
  rw [hnum]
  exact (div_le_div_iff_of_pos_right hM).2 herr

theorem tcnt_sum (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (h : Slow N m θ w B ω) {i i' : ℕ} (hi : i ≤ 1) (hi' : i' ≤ 1) {j : ℕ} (hj : j < N) :
    |tcnt c N m θ 1 i w j + tcnt c N m θ (-1) i' w j - 2*(w (2*j) + w (2*j+1))| ≤ B*(12*θ^2 + 4/(2*m+1)) + 16*ω := by
  have hB0 : 0 ≤ B := slow_B_nonneg h
  have hω0 : 0 ≤ ω := slow_omega_nonneg hN h0 h
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  by_cases hj_out : j < m ∨ N < j + m + 1
  · rw [tcnt_eq_zero_of_out hN h0 h1 h (s := 1) (by norm_num) hi hj_out,
      tcnt_eq_zero_of_out hN h0 h1 h (s := -1) (by norm_num) hi' hj_out]
    obtain ⟨hw0, hw1⟩ := w_eq_zero_of_out h hj_out
    rw [hw0, hw1]
    simp only [add_zero, mul_zero, sub_zero, abs_zero]
    positivity
  · push_neg at hj_out
    obtain ⟨hjm, hjN⟩ := hj_out
    let a : ℝ := (j : ℝ) - m
    let b : ℝ := (j : ℝ) + m + 1
    let W₁ := win c N θ 1 a b
    let W₂ := win c N θ (-1) a b
    have ht1 : |tcnt c N m θ 1 i w j - 2 * w (2 * j) * (W₁.card : ℝ) / (2 * m + 1)| ≤
        ω * (2 * (W₁.card : ℝ)) / (2 * m + 1) :=
      tcnt_approx hN h0 h1 h (s := 1) (by norm_num) hi hjm hjN
    have ht2 : |tcnt c N m θ (-1) i' w j - 2 * w (2 * j) * (W₂.card : ℝ) / (2 * m + 1)| ≤
        ω * (2 * (W₂.card : ℝ)) / (2 * m + 1) :=
      tcnt_approx hN h0 h1 h (s := -1) (by norm_num) hi' hjm hjN
    have hwl : |((W₁.card : ℝ) + (W₂.card : ℝ)) - 2 * (b - a)| ≤ 6 * θ ^ 2 * (b - a) + 2 :=
      win_labels hN h0 h1 (by dsimp [a, b]; linarith) (sub_nonneg.2 (Nat.cast_le.2 hjm)) (by
        dsimp [b]
        have h'' : ((j + m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hjN
        push_cast at h''
        exact h'')
    have hba : b - a = 2 * m + 1 := by dsimp [a, b]; ring
    rw [hba] at hwl
    have hM1 : (1 : ℝ) ≤ 2 * m + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hc_sum_le : (W₁.card : ℝ) + (W₂.card : ℝ) ≤ (11 / 2 : ℝ) * (2 * m + 1) := by
      have hθ2 : θ ^ 2 ≤ 1 / 4 := by
        calc θ ^ 2 = θ * θ := sq θ
          _ ≤ (1 / 2) * (1 / 2) := mul_le_mul h1 h1 h0 (by norm_num)
          _ = 1 / 4 := by norm_num
      have h6 : 6 * θ ^ 2 * (2 * m + 1) ≤ (3 / 2 : ℝ) * (2 * m + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hM.le
      have hw1 : (W₁.card : ℝ) + (W₂.card : ℝ) - 2 * (2 * m + 1) ≤ 6 * θ ^ 2 * (2 * m + 1) + 2 :=
        (abs_le.1 hwl).2
      linarith
    have hω_sum : ω * (2 * (W₁.card : ℝ)) / (2 * m + 1) + ω * (2 * (W₂.card : ℝ)) / (2 * m + 1) ≤ 11 * ω := by
      have hdiv_le : 2 * ((W₁.card : ℝ) + (W₂.card : ℝ)) / (2 * m + 1) ≤ 11 := by
        rw [div_le_iff₀ hM]
        linarith
      have heq :
          ω * (2 * (W₁.card : ℝ)) / (2 * m + 1) + ω * (2 * (W₂.card : ℝ)) / (2 * m + 1) =
            ω * (2 * ((W₁.card : ℝ) + (W₂.card : ℝ)) / (2 * m + 1)) := by ring
      rw [heq]
      calc ω * (2 * ((W₁.card : ℝ) + (W₂.card : ℝ)) / (2 * m + 1)) ≤ ω * 11 :=
            mul_le_mul_of_nonneg_left hdiv_le hω0
        _ = 11 * ω := by ring
    have hB_term :
        |2 * w (2 * j) * (W₁.card : ℝ) / (2 * m + 1) + 2 * w (2 * j) * (W₂.card : ℝ) / (2 * m + 1) -
            4 * w (2 * j)| ≤
          B * (12 * θ ^ 2 + 4 / (2 * m + 1)) := by
      have heq :
          2 * w (2 * j) * (W₁.card : ℝ) / (2 * m + 1) + 2 * w (2 * j) * (W₂.card : ℝ) / (2 * m + 1) -
              4 * w (2 * j) =
            (2 * w (2 * j) / (2 * m + 1)) * ((W₁.card : ℝ) + (W₂.card : ℝ) - 2 * (2 * m + 1)) := by
        field_simp [hM.ne']
        ring
      have hpos_w : 0 ≤ 2 * w (2 * j) / (2 * m + 1) := by
        have := h.nn (2 * j)
        positivity
      rw [heq, abs_mul, abs_of_nonneg hpos_w]
      have h1' : 2 * w (2 * j) / (2 * m + 1) ≤ 2 * B / (2 * m + 1) :=
        (div_le_div_iff_of_pos_right hM).2 (by linarith [h.le (2 * j)])
      have h2' : (2 * B / (2 * m + 1)) * (6 * θ ^ 2 * (2 * m + 1) + 2) = B * (12 * θ ^ 2 + 4 / (2 * m + 1)) := by
        field_simp [hM.ne']
        ring
      calc (2 * w (2 * j) / (2 * m + 1)) * |(W₁.card : ℝ) + (W₂.card : ℝ) - 2 * (2 * m + 1)|
          ≤ (2 * B / (2 * m + 1)) * (6 * θ ^ 2 * (2 * m + 1) + 2) :=
            mul_le_mul h1' hwl (abs_nonneg _) (by positivity)
        _ = B * (12 * θ ^ 2 + 4 / (2 * m + 1)) := h2'
    have hdiff := w_two_j_succ_diff hN h0 h hj
    rw [abs_le] at ht1 ht2 hB_term hdiff ⊢
    constructor <;> linarith only [ht1.1, ht1.2, ht2.1, ht2.2, hB_term.1, hB_term.2, hdiff.1, hdiff.2, hω_sum, hω0]

/-- **One tilt alone**: the block `j` has the density `1 ∓ θ slk`. -/
theorem tcnt_one (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (h : Slow N m θ w B ω) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : ℕ} (hi : i ≤ 1) {j : ℕ} :
    |tcnt c N m θ s i w j - 2*w (2*j)*(1 - s*(θ*slk c N j))| ≤ w (2*j)*(18*θ^2 + 36*(θ*(2*m+1)/N) + 6/(2*m+1)) + 11*ω := by
  have hω0 : 0 ≤ ω := slow_omega_nonneg hN h0 h
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  by_cases hj_out : j < m ∨ N < j + m + 1
  · rw [tcnt_eq_zero_of_out hN h0 h1 h hs1 hi hj_out, (w_eq_zero_of_out h hj_out).1]
    simp only [mul_zero, zero_mul, sub_zero, abs_zero, zero_add]; positivity
  push_neg at hj_out
  obtain ⟨hjm, hjN⟩ := hj_out
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2*m+1 := ⟨_, rfl⟩
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  have a0 : (0:ℝ) ≤ (j:ℝ) - m := sub_nonneg.2 (Nat.cast_le.2 hjm)
  have b1 : (j:ℝ) + m + 1 ≤ N := by exact_mod_cast hjN
  have ab : (j:ℝ) - m ≤ j + m + 1 := by linarith
  have w0 := h.nn (2*j)
  have t1 := tcnt_approx (c := c) hN h0 h1 h hs1 hi hjm hjN
  have k1 := win_labels (c := c) hN h0 h1 ab a0 b1
  have k2 := tilt_one (c := c) N0 h0 h1 ab a0 b1 (S := win c N θ (-1) ((j:ℝ) - m) (j + m + 1)) fun q => by
    rw [mem_win hN h0 h1 (by norm_num) a0 b1, show (q:ℝ) + -1*θ*dsk c N q = q - θ*dsk c N q by ring]
  have k3 := slk_lip (c := c) N0 ((j:ℝ) - m) j
  rw [show (j:ℝ) + m + 1 - (j - m) = x by rw [hx]; ring] at k1 k2
  rw [show (j:ℝ) - m - j = -m by ring, abs_neg, abs_of_nonneg m0] at k3
  rw [← hx] at t1 ⊢
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = slk c N ((j:ℝ) - m) := ⟨_, rfl⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = slk c N j := ⟨_, rfl⟩
  rw [← hσ] at k2; rw [← hσ, ← hσ'] at k3; rw [← hσ']
  obtain ⟨y, hy⟩ : ∃ y, y = θ*x/N := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have k4 : |θ*(σ - σ')| ≤ 2*y := by
    rw [abs_mul, abs_of_nonneg h0]
    refine (mul_le_mul_of_nonneg_left k3 h0).trans ?_
    rw [hy, show θ*(4/N*(m:ℝ)) = θ*(4*m)/N by ring, show 2*(θ*x/N) = θ*(2*x)/N by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [hx]; linarith) h0) N0.le
  rw [show 16*θ*x/N = 16*y by rw [hy]; ring] at k2
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (win c N θ s ((j:ℝ) - m) (j + m + 1)).card := ⟨_, rfl⟩
  have W0 : 0 ≤ W := hW ▸ Nat.cast_nonneg _
  have key : |W - x*(1 - s*(θ*σ))| ≤ (9*θ^2 + 16*y)*x + 3 ∧ W ≤ 11/2*x := by
    have θ2 : 6*θ^2*x ≤ 3/2*x := mul_le_mul_of_nonneg_right (by nlinarith) x0.le
    have q0 : 0 ≤ 6*θ^2*x := by positivity
    rw [abs_le] at k1 k2
    rcases hs with rfl | rfl
    · rw [← hW] at k1
      refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
      · linarith only [k1.1, k2.2]
      · linarith only [k1.2, k2.1]
      · linarith only [k1.2, θ2, x1, (Nat.cast_nonneg _ : (0:ℝ) ≤ (win c N θ (-1) ((j:ℝ) - m) (j + m + 1)).card)]
    · rw [← hW] at k1 k2
      refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
      · linarith only [k2.1, q0]
      · linarith only [k2.2, q0]
      · linarith only [k1.2, θ2, x1, (Nat.cast_nonneg _ : (0:ℝ) ≤ (win c N θ 1 ((j:ℝ) - m) (j + m + 1)).card)]
  rw [← hW] at t1
  have t2 : ω*(2*W)/x ≤ 11*ω := by rw [div_le_iff₀ x0]; nlinarith [mul_le_mul_of_nonneg_left key.2 hω0]
  have t3 : |W/x - (1 - s*(θ*σ'))| ≤ 9*θ^2 + 18*y + 3/x := by
    have e : W/x - (1 - s*(θ*σ')) = (W - x*(1 - s*(θ*σ)))/x - s*(θ*(σ - σ')) := by field_simp; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos x0, abs_mul s, hs1, one_mul]
    have := div_le_div_of_nonneg_right key.1 x0.le
    rw [add_div, mul_div_cancel_right₀ _ x0.ne'] at this
    linarith only [this, k4]
  have e : tcnt c N m θ s i w j - 2*w (2*j)*(1 - s*(θ*σ')) = (tcnt c N m θ s i w j - 2*w (2*j)*W/x) + 2*w (2*j)*(W/x - (1 - s*(θ*σ'))) := by ring
  rw [e]
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*w (2*j))]
  have t4 := mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ 2*w (2*j))
  rw [← hy, show 6/x = 2*(3/x) by ring]
  linarith only [t1, t2, t4]

end LargeTrees.LongChains
