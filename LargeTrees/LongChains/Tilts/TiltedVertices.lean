import LargeTrees.LongChains.Tilts.Marginals

/-! Marginals of tilted vertices of the main rows. -/

noncomputable section

namespace LargeTrees.LongChains
open Finset

variable {c : Bool} {N m : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ}

private lemma win_iff_gen (K k m : ℤ) (x : ℝ) :
    (K - m ≤ k + ⌊x⌋ ∧ k + ⌊x⌋ ≤ K + m) ↔ ((K:ℝ) - m ≤ k + x ∧ k + x < K + m + 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : K - m - k ≤ ⌊x⌋ := by omega
    have h4 : ⌊x⌋ < K + m + 1 - k := by omega
    rw [Int.le_floor] at h3; rw [Int.floor_lt] at h4
    push_cast at h3 h4; constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h3 : K - m - k ≤ ⌊x⌋ := by rw [Int.le_floor]; push_cast; linarith
    have h4 : ⌊x⌋ < K + m + 1 - k := by rw [Int.floor_lt]; push_cast; linarith
    omega

private lemma tdef_card_eq_one {N m K k h₀ : ℕ} (hh : h₀ ≤ 1) {θ s : ℝ}
    (hP : (K:ℝ) - m ≤ (k:ℝ) + s*θ*dsk c N (((k+h₀)/2 : ℕ) : ℝ) ∧
          (k:ℝ) + s*θ*dsk c N (((k+h₀)/2 : ℕ) : ℝ) < (K:ℝ) + m + 1) :
    (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K).card : ℝ) = 1 := by
  have hsum : (((k+h₀)/2 : ℕ) : ℤ) + (((k+1-h₀)/2 : ℕ) : ℤ) = (k : ℤ) := by
    exact_mod_cast (by omega : (k+h₀)/2 + (k+1-h₀)/2 = k)
  let f : ℤ := ⌊s*θ*dsk c N (((k+h₀)/2 : ℕ) : ℝ)⌋
  let e₀ : ℤ := (K : ℤ) - (k : ℤ) - f
  have hP' : (((K:ℤ):ℝ) - ((m:ℤ):ℝ) ≤ ((k:ℤ):ℝ) + s*θ*dsk c N (((k+h₀)/2 : ℕ) : ℝ) ∧
      ((k:ℤ):ℝ) + s*θ*dsk c N (((k+h₀)/2 : ℕ) : ℝ) < ((K:ℤ):ℝ) + ((m:ℤ):ℝ) + 1) := by
    simpa only [Int.cast_natCast] using hP
  have hiff : (K:ℤ) - m ≤ (k:ℤ) + f ∧ (k:ℤ) + f ≤ (K:ℤ) + m :=
    (win_iff_gen K k m _).2 hP'
  have he₀ : e₀ ∈ Icc (-(m:ℤ)) m := by
    rw [mem_Icc]; dsimp only [e₀]; omega
  have hfilt : ((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K) = {e₀} := by
    ext e
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨_, he⟩
      unfold tpos at he
      change (((k+h₀)/2 : ℕ) : ℤ) + f + e + (((k+1-h₀)/2 : ℕ) : ℤ) = (K : ℤ) at he
      dsimp only [e₀]
      omega
    · rintro rfl
      refine ⟨he₀, ?_⟩
      unfold tpos
      change (((k+h₀)/2 : ℕ) : ℤ) + f + e₀ + (((k+1-h₀)/2 : ℕ) : ℤ) = (K : ℤ)
      dsimp only [e₀]
      omega
  rw [hfilt, card_singleton, Nat.cast_one]

private lemma tdef_card_eq_zero {N m K k h₀ : ℕ} (hh : h₀ ≤ 1) {θ s : ℝ}
    (hnP : ¬ ((K:ℝ) - m ≤ (k:ℝ) + s*θ*dsk c N (((k+h₀)/2 : ℕ) : ℝ) ∧
              (k:ℝ) + s*θ*dsk c N (((k+h₀)/2 : ℕ) : ℝ) < (K:ℝ) + m + 1)) :
    (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K).card : ℝ) = 0 := by
  have hsum : (((k+h₀)/2 : ℕ) : ℤ) + (((k+1-h₀)/2 : ℕ) : ℤ) = (k : ℤ) := by
    exact_mod_cast (by omega : (k+h₀)/2 + (k+1-h₀)/2 = k)
  let f : ℤ := ⌊s*θ*dsk c N (((k+h₀)/2 : ℕ) : ℝ)⌋
  have hnP' : ¬ (((K:ℤ):ℝ) - ((m:ℤ):ℝ) ≤ ((k:ℤ):ℝ) + s*θ*dsk c N (((k+h₀)/2 : ℕ) : ℝ) ∧
      ((k:ℤ):ℝ) + s*θ*dsk c N (((k+h₀)/2 : ℕ) : ℝ) < ((K:ℤ):ℝ) + ((m:ℤ):ℝ) + 1) := by
    simpa only [Int.cast_natCast] using hnP
  have hniff : ¬ ((K:ℤ) - m ≤ (k:ℤ) + f ∧ (k:ℤ) + f ≤ (K:ℤ) + m) :=
    mt (win_iff_gen K k m _).1 hnP'
  have hfilt : ((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K) = ∅ := by
    ext e
    simp only [mem_filter, mem_Icc, not_mem_empty, iff_false, not_and]
    rintro ⟨hm1, hm2⟩ he
    unfold tpos at he
    change (((k+h₀)/2 : ℕ) : ℤ) + f + e + (((k+1-h₀)/2 : ℕ) : ℤ) = (K : ℤ) at he
    apply hniff
    omega
  rw [hfilt, card_empty, Nat.cast_zero]

private lemma win_short_card_le_one {M : ℕ} (hM : 1 ≤ M) {θ s a : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2)
    (hs : |s| = 1) (S : Finset ℕ)
    (hS : ∀ k ∈ S, a ≤ (k:ℝ) + s*θ*dsk c M k ∧ (k:ℝ) + s*θ*dsk c M k < a + 1/2) :
    S.card ≤ 1 := by
  rw [card_le_one]
  have aux : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ < k₂ → False := fun k₁ hk₁ k₂ hk₂ hlt => by
    have hlt' : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast (by omega : k₁ + 1 ≤ k₂)
    have hm := ((dsk_disp (c := c) (show (0 : ℝ) < M by exact_mod_cast hM)).mono h0 (by linarith : (k₁ : ℝ) ≤ k₂) s hs).1
    have h1' := hS k₁ hk₁
    have h2' := hS k₂ hk₂
    have hnn : 0 ≤ (1 / 2 - θ) * ((k₂ : ℝ) - k₁) := mul_nonneg (by linarith) (by linarith)
    have hsplit : (1 - θ) * ((k₂ : ℝ) - k₁) = (1 / 2) * ((k₂ : ℝ) - k₁) + (1 / 2 - θ) * ((k₂ : ℝ) - k₁) := by ring
    linarith
  intro k₁ hk₁ k₂ hk₂
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hlt
  · exact False.elim (aux k₁ hk₁ k₂ hk₂ hlt)
  · rfl
  · exact False.elim (aux k₂ hk₂ k₁ hk₁ hlt)

lemma tdef_eq_zero_of_end (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (h : Slow N m θ w B ω)
    {s : ℝ} (hs : |s| = 1) {h₀ : ℕ} (hh : h₀ ≤ 1) {K : ℕ}
    (hK_end : K < 11*(m+1) ∨ 2*N - 2 < K + 11*(m+1)) :
    w K = 0 ∧ tdef c N m θ s h₀ w K = 0 := by
  refine ⟨?_, ?_⟩
  · by_contra hwK
    obtain ⟨hk1, hk2⟩ := h.supp K hwK
    omega
  · unfold tdef
    suffices hsum : ∑ k ∈ range (2*N-1), w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K).card : ℝ) = 0 by
      rw [hsum, zero_div]
    refine sum_eq_zero fun k _ => ?_
    by_cases hwk : w k = 0
    · rw [hwk, zero_mul]
    · obtain ⟨hk1, hk2⟩ := h.supp k hwk
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hd := dsk_disp (c := c) hN'
      let q : ℕ := (k + h₀) / 2
      have hq_le_N : (q : ℝ) ≤ N := by
        have : q ≤ N := by omega
        exact_mod_cast this
      have hdl : |dsk c N q| ≤ (q : ℝ) := by
        have hlip := hd.lip q 0
        rw [hd.zlo, sub_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)] at hlip
        exact hlip
      have hdr : |dsk c N q| ≤ (N : ℝ) - (q : ℝ) := by
        have hlip := hd.lip N q
        rw [hd.zhi, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.2 hq_le_N)] at hlip
        exact hlip
      have h2q1 : 2 * (q : ℝ) ≤ (k : ℝ) + 1 := by
        have : 2 * q ≤ k + 1 := by omega
        exact_mod_cast this
      have h2q2 : (k : ℝ) ≤ 2 * (q : ℝ) + 1 := by
        have : k ≤ 2 * q + 1 := by omega
        exact_mod_cast this
      have hst : |s * θ * dsk c N q| = θ * |dsk c N q| := by
        rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg h0]
      have hleft : -(((k : ℝ) + 1) / 4) ≤ s * θ * dsk c N q := by
        have hb : θ * |dsk c N q| ≤ ((k : ℝ) + 1) / 4 := by
          have : |dsk c N q| ≤ ((k : ℝ) + 1) / 2 := by linarith
          calc θ * |dsk c N q| ≤ (1 / 2) * (((k : ℝ) + 1) / 2) :=
              mul_le_mul h1 this (abs_nonneg _) (by norm_num)
            _ = ((k : ℝ) + 1) / 4 := by ring
        exact (abs_le.1 (hst.trans_le hb)).1
      have hright : s * θ * dsk c N q ≤ (2 * (N : ℝ) - (k : ℝ) + 1) / 4 := by
        have hb : θ * |dsk c N q| ≤ (2 * (N : ℝ) - (k : ℝ) + 1) / 4 := by
          have : |dsk c N q| ≤ (2 * (N : ℝ) - (k : ℝ) + 1) / 2 := by linarith
          calc θ * |dsk c N q| ≤ (1 / 2) * ((2 * (N : ℝ) - (k : ℝ) + 1) / 2) :=
              mul_le_mul h1 this (abs_nonneg _) (by norm_num)
            _ = (2 * (N : ℝ) - (k : ℝ) + 1) / 4 := by ring
        exact (abs_le.1 (hst.trans_le hb)).2
      have hcard0 : (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K).card : ℝ) = 0 := by
        apply tdef_card_eq_zero hh
        change ¬ ((K:ℝ) - m ≤ (k:ℝ) + s*θ*dsk c N q ∧ (k:ℝ) + s*θ*dsk c N q < (K:ℝ) + m + 1)
        rcases hK_end with hKl | hKr
        · have hKm : (K : ℝ) + 1 ≤ 11 * ((m : ℝ) + 1) := by
            have : K + 1 ≤ 11 * (m + 1) := by omega
            exact_mod_cast this
          have hkm : 16 * ((m : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk1
          intro ⟨_, hlt⟩
          linarith
        · have hKN : 2 * (N : ℝ) ≤ (K : ℝ) + 11 * ((m : ℝ) + 1) + 1 := by
            have : 2 * N ≤ K + 11 * (m + 1) + 1 := by omega
            exact_mod_cast this
          have hkN : (k : ℝ) + 16 * ((m : ℝ) + 1) + 2 ≤ 2 * (N : ℝ) := by
            have : k + 16 * (m + 1) + 2 ≤ 2 * N := by omega
            exact_mod_cast this
          intro ⟨hle, _⟩
          linarith
      rw [hcard0, mul_zero]

set_option maxHeartbeats 1000000 in
lemma tdef_approx_win (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (h : Slow N m θ w B ω)
    {s : ℝ} (hs : |s| = 1) {h₀ : ℕ} (hh : h₀ ≤ 1) {K : ℕ}
    (hK1 : 11*(m+1) ≤ K) (hK2 : K + 11*(m+1) ≤ 2*N - 2) :
    let W := win c (2*N) (θ/2) s ((K:ℝ) - m) ((K:ℝ) + m + 1)
    |(2*(m:ℝ) + 1) * tdef c N m θ s h₀ w K - (W.card : ℝ) * w K| ≤ 2*B + (W.card : ℝ) * ω := by
  classical
  intro W
  have hB0 : 0 ≤ B := (h.nn 0).trans (h.le 0)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd := dsk_disp (c := c) hN'
  have hN2 : 1 ≤ 2 * N := by omega
  have h02 : 0 ≤ θ / 2 := by linarith
  have h12 : θ / 2 ≤ 1 / 2 := by linarith
  have ha0 : 0 ≤ (K : ℝ) - m := by
    have : (11 : ℝ) * ((m : ℝ) + 1) ≤ K := by exact_mod_cast hK1
    linarith
  have hb2N : (K : ℝ) + m + 1 ≤ ((2 * N : ℕ) : ℝ) := by
    have : K + m + 1 ≤ 2 * N := by omega
    exact_mod_cast this
  let F : Finset ℕ := (range (2 * N - 1)).filter fun k => (k : ℤ) ∈ W
  have hFW : F.card = W.card := by
    refine card_bij (fun k _ => (k : ℤ)) (fun k hk => (mem_filter.1 hk).2)
      (fun k₁ _ k₂ _ he => by have he' : (k₁ : ℤ) = k₂ := he; omega) (fun q hq => ?_)
    have hq_ico : q ∈ Ico (0 : ℤ) ((2 * N : ℕ) : ℤ) := by
      dsimp only [W] at hq
      unfold win at hq
      exact (mem_filter.1 hq).1
    rw [mem_Ico] at hq_ico
    have hq_2N : q < 2 * (N : ℤ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hq_ico.2
    have hq_lt : q < 2 * (N : ℤ) - 1 := by
      refine Classical.byContradiction fun hge => ?_
      have hq_eq : q + 1 = 2 * (N : ℤ) := by omega
      have hqN : (q : ℝ) = ((2 * N : ℕ) : ℝ) - 1 := by
        have : (q : ℝ) + 1 = 2 * (N : ℝ) := by exact_mod_cast hq_eq
        push_cast
        linarith
      have hq_mem := (mem_win hN2 h02 h12 hs ha0 hb2N q).1 hq
      have hd2 := dsk_disp (c := c) (show (0 : ℝ) < ((2 * N : ℕ) : ℝ) by positivity)
      have hlip := hd2.lip q ((2 * N : ℕ) : ℝ)
      rw [hd2.zhi, sub_zero, hqN, show ((2 * N : ℕ) : ℝ) - 1 - ((2 * N : ℕ) : ℝ) = -1 by ring,
        abs_neg, abs_one] at hlip
      have hst : |s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) q| ≤ 1 / 4 := by
        rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg h02, hqN]
        exact (mul_le_mul (show θ/2 ≤ 1/4 by linarith) hlip (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      have hKm : (K : ℝ) + m + 1 + 11 ≤ ((2 * N : ℕ) : ℝ) := by
        have : K + m + 1 + 11 ≤ 2 * N := by omega
        exact_mod_cast this
      have := (abs_le.1 hst).1
      linarith [hq_mem.2]
    refine ⟨q.toNat, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, Int.toNat_of_nonneg hq_ico.1⟩
    have hq_nat : (q.toNat : ℤ) = q := by omega
    rwa [hq_nat]
  have htdef : (2 * (m : ℝ) + 1) * tdef c N m θ s h₀ w K =
      ∑ k ∈ range (2 * N - 1), w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K).card : ℝ) := by
    have ht : tdef c N m θ s h₀ w K =
        (∑ k ∈ range (2 * N - 1), w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K).card : ℝ)) / (2 * (m : ℝ) + 1) := by
      rfl
    rw [ht, mul_div_cancel₀ _ (by positivity)]
  let D₁ : Finset ℕ := (range (2 * N - 1)).filter fun k =>
    (K : ℝ) - m - 1 / 4 ≤ (k : ℝ) + s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) k ∧
      (k : ℝ) + s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) k < (K : ℝ) - m + 1 / 4
  let D₂ : Finset ℕ := (range (2 * N - 1)).filter fun k =>
    (K : ℝ) + m + 3 / 4 ≤ (k : ℝ) + s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) k ∧
      (k : ℝ) + s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) k < (K : ℝ) + m + 5 / 4
  have hD₁ : D₁.card ≤ 1 := win_short_card_le_one (c := c) hN2 h02 h12 hs D₁ fun k hk =>
    ⟨(mem_filter.1 hk).2.1, by linarith [(mem_filter.1 hk).2.2]⟩
  have hD₂ : D₂.card ≤ 1 := win_short_card_le_one (c := c) hN2 h02 h12 hs D₂ fun k hk =>
    ⟨(mem_filter.1 hk).2.1, by linarith [(mem_filter.1 hk).2.2]⟩
  let g : ℕ → ℝ := fun k => if (k : ℤ) ∈ W then w k else 0
  have hsumF : ∑ k ∈ F, w k = ∑ k ∈ range (2 * N - 1), g k :=
    sum_filter (fun k : ℕ => (k : ℤ) ∈ W) w
  have hterm : ∀ k ∈ range (2 * N - 1),
      |w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K).card : ℝ) -
        g k| ≤ if k ∈ D₁ ∪ D₂ then B else 0 := by
    intro k hk
    have hk_le : k ≤ 2 * N - 2 := by rw [mem_range] at hk; omega
    have hk2N : (k : ℝ) / 2 ≤ N := by
      have : k ≤ 2 * N := by omega
      have : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast this
      linarith
    have hdsp_two : dsk c ((2 * N : ℕ) : ℝ) k = 2 * dsk c N ((k : ℝ) / 2) := by
      have h2 := dsk_two (c := c) hN' (by positivity) hk2N
      have he1 : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      have he2 : 2 * ((k : ℝ) / 2) = (k : ℝ) := by ring
      rw [he2] at h2
      rw [he1, h2]
    have hq_diff : |(((k + h₀) / 2 : ℕ) : ℝ) - (k : ℝ) / 2| ≤ 1 / 2 := by
      have ha : 2 * ((k + h₀) / 2) ≤ k + 1 := by omega
      have hb : k ≤ 2 * ((k + h₀) / 2) + 1 := by omega
      have ha' : 2 * (((k + h₀) / 2 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast ha
      have hb' : (k : ℝ) ≤ 2 * (((k + h₀) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hb
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hxy : |((k : ℝ) + s * θ * dsk c N (((k + h₀) / 2 : ℕ) : ℝ)) -
        ((k : ℝ) + s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) k)| ≤ 1 / 4 := by
      have heq : ((k : ℝ) + s * θ * dsk c N (((k + h₀) / 2 : ℕ) : ℝ)) -
          ((k : ℝ) + s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) k) =
          s * θ * (dsk c N (((k + h₀) / 2 : ℕ) : ℝ) - dsk c N ((k : ℝ) / 2)) := by
        rw [hdsp_two]; ring
      rw [heq, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg h0]
      exact (mul_le_mul h1 ((hd.lip _ _).trans hq_diff) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hkW_iff : (k : ℤ) ∈ W ↔ (K : ℝ) - m ≤ (k : ℝ) + s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) k ∧
        (k : ℝ) + s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) k < (K : ℝ) + m + 1 := by
      simpa only [Int.cast_natCast] using mem_win hN2 h02 h12 hs ha0 hb2N (k : ℤ)
    have hxy' := abs_le.1 hxy
    dsimp only [g]
    by_cases hP : (K : ℝ) - m ≤ (k : ℝ) + s * θ * dsk c N (((k + h₀) / 2 : ℕ) : ℝ) ∧
        (k : ℝ) + s * θ * dsk c N (((k + h₀) / 2 : ℕ) : ℝ) < (K : ℝ) + m + 1
    · rw [tdef_card_eq_one hh hP, mul_one]
      by_cases hkW : (k : ℤ) ∈ W
      · rw [if_pos hkW, sub_self, abs_zero]
        split_ifs <;> linarith [hB0]
      · rw [if_neg hkW, sub_zero, abs_of_nonneg (h.nn k)]
        have hkD : k ∈ D₁ ∪ D₂ := by
          rw [mem_union]
          have hny := hkW_iff.not.1 hkW
          rcases not_and_or.1 hny with hy | hy
          · left; exact mem_filter.2 ⟨hk, by linarith, by linarith⟩
          · right; exact mem_filter.2 ⟨hk, by linarith, by linarith⟩
        rw [if_pos hkD]
        exact h.le k
    · rw [tdef_card_eq_zero hh hP, mul_zero, zero_sub, abs_neg]
      by_cases hkW : (k : ℤ) ∈ W
      · rw [if_pos hkW, abs_of_nonneg (h.nn k)]
        have hy := hkW_iff.1 hkW
        have hkD : k ∈ D₁ ∪ D₂ := by
          rw [mem_union]
          rcases not_and_or.1 hP with hx | hx
          · left; exact mem_filter.2 ⟨hk, by linarith, by linarith⟩
          · right; exact mem_filter.2 ⟨hk, by linarith, by linarith⟩
        rw [if_pos hkD]
        exact h.le k
      · rw [if_neg hkW, abs_zero]
        split_ifs <;> linarith [hB0]
  have hdiff1 : |∑ k ∈ range (2 * N - 1), w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K).card : ℝ) -
      ∑ k ∈ F, w k| ≤ 2 * B := by
    rw [hsumF, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun k hk => hterm k hk).trans ?_
    rw [← sum_filter]
    have hsub_D : (range (2 * N - 1)).filter (· ∈ D₁ ∪ D₂) = D₁ ∪ D₂ := by
      ext k
      simp only [mem_filter, mem_union, and_iff_right_iff_imp]
      rintro (hk1 | hk2)
      · exact (mem_filter.1 hk1).1
      · exact (mem_filter.1 hk2).1
    rw [hsub_D, sum_const, nsmul_eq_mul]
    have hcard_le : ((D₁ ∪ D₂).card : ℝ) ≤ 2 := by
      have hcu : (D₁ ∪ D₂).card ≤ D₁.card + D₂.card := card_union_le D₁ D₂
      have h2 : (D₁ ∪ D₂).card ≤ 2 := by omega
      exact_mod_cast h2
    exact mul_le_mul_of_nonneg_right hcard_le hB0
  have hdiff2 : |∑ k ∈ F, w k - (W.card : ℝ) * w K| ≤ (W.card : ℝ) * ω := by
    rw [← hFW, show (F.card : ℝ) * w K = ∑ _k ∈ F, w K by rw [sum_const, nsmul_eq_mul], ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hconst : (F.card : ℝ) * ω = ∑ _k ∈ F, ω := by rw [sum_const, nsmul_eq_mul]
    rw [hconst]
    refine sum_le_sum fun k hk => ?_
    have hk_mem := mem_filter.1 hk
    have hk_le : k ≤ 2 * N - 2 := by have := mem_range.1 hk_mem.1; omega
    have hK_le : K ≤ 2 * N - 2 := by omega
    have hkW : (K : ℝ) - m ≤ (k : ℝ) + s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) k ∧
        (k : ℝ) + s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) k < (K : ℝ) + m + 1 := by
      simpa only [Int.cast_natCast] using (mem_win hN2 h02 h12 hs ha0 hb2N k).1 hk_mem.2
    have hd2 := dsk_disp (c := c) (show (0 : ℝ) < ((2 * N : ℕ) : ℝ) by positivity)
    have hdl : |dsk c ((2 * N : ℕ) : ℝ) k| ≤ (k : ℝ) := by
      have hlip := hd2.lip k 0
      rw [hd2.zlo, sub_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] at hlip
      exact hlip
    have hk2N : (k : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
      have : k ≤ 2 * N := by omega
      exact_mod_cast this
    have h2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    have hdr : |dsk c ((2 * N : ℕ) : ℝ) k| ≤ 2 * (N : ℝ) - (k : ℝ) := by
      have hlip := hd2.lip ((2 * N : ℕ) : ℝ) k
      rw [hd2.zhi, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.2 hk2N), h2N] at hlip
      rw [h2N]; exact hlip
    have hd_min : |dsk c ((2 * N : ℕ) : ℝ) k| ≤ min (k : ℝ) (2 * (N : ℝ) - (k : ℝ)) := le_min hdl hdr
    have hmin_nn : 0 ≤ min (k : ℝ) (2 * (N : ℝ) - (k : ℝ)) :=
      le_min (Nat.cast_nonneg k) (by rw [← h2N]; exact sub_nonneg.2 hk2N)
    have hst : |s * (θ / 2) * dsk c ((2 * N : ℕ) : ℝ) k| ≤ θ * min (k : ℝ) (2 * (N : ℝ) - (k : ℝ)) := by
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg h02]
      exact (mul_le_mul_of_nonneg_left hd_min h02).trans (mul_le_mul_of_nonneg_right (half_le_self h0) hmin_nn)
    have hkK : |(k : ℝ) - K| ≤ 2 * (m : ℝ) + 4 + θ * min (k : ℝ) (2 * (N : ℝ) - (k : ℝ)) := by
      have hst' := abs_le.1 hst
      have hm_nn : (0 : ℝ) ≤ m := by positivity
      exact abs_le.2 ⟨by linarith [hkW.1, hkW.2, hst'.1, hst'.2],
        by linarith [hkW.1, hkW.2, hst'.1, hst'.2]⟩
    refine h.slow k K hk_le hK_le ?_
    exact hkK
  rw [htdef]
  have heq : (∑ k ∈ range (2 * N - 1), w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K).card : ℝ)) - (W.card : ℝ) * w K =
      ((∑ k ∈ range (2 * N - 1), w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h₀)/2) e + ((k+1-h₀)/2 : ℕ) = K).card : ℝ)) - ∑ k ∈ F, w k) +
      (∑ k ∈ F, w k - (W.card : ℝ) * w K) := by ring
  rw [heq]
  exact (abs_add _ _).trans (add_le_add hdiff1 hdiff2)

set_option maxHeartbeats 2000000 in
theorem tdef_sum (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (h : Slow N m θ w B ω) {i i' : ℕ} (hi : i ≤ 1) (hi' : i' ≤ 1) {K : ℕ} :
    |tdef c N m θ 1 i w K + 2*tdef c N m θ (-1) i' w K - w K*(3 + θ/2*slk c (2*N) K)| ≤ B*(9*θ^2 + 16*θ*(2*m+1)/N + 40/(2*m+1)) + 16*ω := by
  have hB0 : 0 ≤ B := (h.nn 0).trans (h.le 0)
  have hω0 : 0 ≤ ω := by
    have hs := h.slow 0 0 (Nat.zero_le _) (Nat.zero_le _) (by
      rw [Nat.cast_zero, sub_self, abs_zero]
      have hmin : 0 ≤ min (0 : ℝ) (2 * (N : ℝ) - 0) := le_min le_rfl (by rw [sub_zero]; positivity)
      have hθmin : 0 ≤ θ * min (0 : ℝ) (2 * (N : ℝ) - 0) := mul_nonneg h0 hmin
      have hm_nn : (0 : ℝ) ≤ m := by positivity
      linarith)
    simpa only [sub_self, abs_zero] using hs
  let M : ℝ := 2 * (m : ℝ) + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_ge1 : 1 ≤ M := by dsimp only [M]; linarith [show (0 : ℝ) ≤ m by positivity]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1' : slk c (2 * N) K = slk c (2 * (N : ℝ)) (K : ℝ) :=
    congrArg (fun z => slk c z (K : ℝ)) (by ring)
  have h2' : B * (9 * θ ^ 2 + 16 * θ * (2 * m + 1) / N + 40 / (2 * m + 1)) + 16 * ω =
      B * (9 * θ ^ 2 + 16 * θ * M / (N : ℝ) + 40 / M) + 16 * ω := by
    rfl
  rw [h1', h2']
  by_cases h_end : K < 11 * (m + 1) ∨ 2 * N - 2 < K + 11 * (m + 1)
  · obtain ⟨hwK, ht1⟩ := tdef_eq_zero_of_end (c := c) hN h0 h1 h (by norm_num : |(1 : ℝ)| = 1) hi h_end
    obtain ⟨_, ht2⟩ := tdef_eq_zero_of_end (c := c) hN h0 h1 h (by norm_num : |(-1 : ℝ)| = 1) hi' h_end
    rw [ht1, ht2, hwK]
    simp only [mul_zero, zero_mul, add_zero, sub_zero, abs_zero]
    positivity
  · have hK1 : 11 * (m + 1) ≤ K := by omega
    have hK2 : K + 11 * (m + 1) ≤ 2 * N - 2 := by omega
    have hN2 : 1 ≤ 2 * N := by omega
    have h02 : 0 ≤ θ / 2 := by linarith
    have h12 : θ / 2 ≤ 1 / 2 := by linarith
    have ha0 : 0 ≤ (K : ℝ) - m := by
      have : (11 : ℝ) * ((m : ℝ) + 1) ≤ K := by exact_mod_cast hK1
      linarith
    have hb2N : (K : ℝ) + m + 1 ≤ ((2 * N : ℕ) : ℝ) := by
      have : K + m + 1 ≤ 2 * N := by omega
      exact_mod_cast this
    have hba : ((K : ℝ) + m + 1) - ((K : ℝ) - m) = M := by dsimp only [M]; ring
    have hab : (K : ℝ) - m ≤ (K : ℝ) + m + 1 := by linarith
    have ha1 := tdef_approx_win (c := c) hN h0 h1 h (by norm_num : |(1 : ℝ)| = 1) hi hK1 hK2
    have ha2 := tdef_approx_win (c := c) hN h0 h1 h (by norm_num : |(-1 : ℝ)| = 1) hi' hK1 hK2
    dsimp only at ha1 ha2
    have hwl := win_lengths (c := c) (N := 2 * N) (θ := θ / 2) hN2 h02 h12 hab ha0 hb2N
    have h2N_cast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [hba, h2N_cast] at hwl
    let W₁ := win c (2 * N) (θ / 2) 1 ((K : ℝ) - m) ((K : ℝ) + m + 1)
    let W₂ := win c (2 * N) (θ / 2) (-1) ((K : ℝ) - m) ((K : ℝ) + m + 1)
    change |M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K| ≤ 2 * B + (W₁.card : ℝ) * ω at ha1
    change |M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K| ≤ 2 * B + (W₂.card : ℝ) * ω at ha2
    change |(W₁.card : ℝ) + 2 * (W₂.card : ℝ) - M * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m))| ≤
      (9 * (θ / 2) ^ 2 + 16 * (θ / 2) * M / (2 * (N : ℝ))) * M + 3 at hwl
    have hM_le_N : M ≤ (N : ℝ) := by
      have : 2 * m + 1 ≤ N := by omega
      show 2 * (m : ℝ) + 1 ≤ N
      exact_mod_cast this
    have hMN_le : M / (N : ℝ) ≤ 1 := (div_le_one hN_pos).2 hM_le_N
    have hW_card_le : (W₁.card : ℝ) + 2 * (W₂.card : ℝ) ≤ 16 * M := by
      have hwl_u := (abs_le.1 hwl).2
      have hsl : slk c (2 * (N : ℝ)) ((K : ℝ) - m) ≤ 1 := (abs_le.1 (abs_slk _ _ _)).2
      have h1_sl : 3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m) ≤ 13 / 4 := by nlinarith
      have h2_sq : 9 * (θ / 2) ^ 2 ≤ 9 / 16 := by nlinarith
      have h3_mn : 16 * (θ / 2) * M / (2 * (N : ℝ)) ≤ 2 := by
        have he : 16 * (θ / 2) * M / (2 * (N : ℝ)) = 4 * θ * (M / (N : ℝ)) := by ring
        rw [he]
        nlinarith [div_nonneg hM_pos.le hN_pos.le]
      have hm1 : M * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m)) ≤ M * (13 / 4) :=
        mul_le_mul_of_nonneg_left h1_sl hM_pos.le
      have hm2 : (9 * (θ / 2) ^ 2 + 16 * (θ / 2) * M / (2 * (N : ℝ))) * M ≤ (9 / 16 + 2) * M :=
        mul_le_mul_of_nonneg_right (add_le_add h2_sq h3_mn) hM_pos.le
      linarith
    have hE_nn : 0 ≤ (9 * (θ / 2) ^ 2 + 16 * (θ / 2) * M / (2 * (N : ℝ))) * M + 3 := by positivity
    have hstep1 : |M * (tdef c N m θ 1 i w K + 2 * tdef c N m θ (-1) i' w K) -
        M * w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m))| ≤
        6 * B + 16 * M * ω + ((9 * (θ / 2) ^ 2 + 16 * (θ / 2) * M / (2 * (N : ℝ))) * M + 3) * B := by
      have heq : M * (tdef c N m θ 1 i w K + 2 * tdef c N m θ (-1) i' w K) -
          M * w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m)) =
          (M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K) +
          2 * (M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K) +
          ((W₁.card : ℝ) + 2 * (W₂.card : ℝ) - M * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m))) * w K := by
        ring
      rw [heq]
      have htri : |(M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K) +
          2 * (M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K) +
          ((W₁.card : ℝ) + 2 * (W₂.card : ℝ) - M * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m))) * w K| ≤
          |M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K| +
          2 * |M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K| +
          |(W₁.card : ℝ) + 2 * (W₂.card : ℝ) - M * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m))| * w K := by
        have h_a1 := abs_add
          ((M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K) +
            2 * (M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K))
          (((W₁.card : ℝ) + 2 * (W₂.card : ℝ) - M * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m))) * w K)
        have h_a2 := abs_add
          (M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K)
          (2 * (M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K))
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h_a2
        rw [abs_mul, abs_of_nonneg (h.nn K)] at h_a1
        linarith
      have hwl_w : |(W₁.card : ℝ) + 2 * (W₂.card : ℝ) - M * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m))| * w K ≤
          ((9 * (θ / 2) ^ 2 + 16 * (θ / 2) * M / (2 * (N : ℝ))) * M + 3) * B :=
        mul_le_mul hwl (h.le K) (h.nn K) hE_nn
      have hω_le : (W₁.card : ℝ) * ω + 2 * ((W₂.card : ℝ) * ω) ≤ 16 * M * ω := by
        rw [show (W₁.card : ℝ) * ω + 2 * ((W₂.card : ℝ) * ω) =
          ((W₁.card : ℝ) + 2 * (W₂.card : ℝ)) * ω by ring]
        exact mul_le_mul_of_nonneg_right hW_card_le hω0
      refine htri.trans ((add_le_add (add_le_add ha1 (mul_le_mul_of_nonneg_left ha2 zero_le_two)) hwl_w).trans ?_)
      generalize ((9 * (θ / 2) ^ 2 + 16 * (θ / 2) * M / (2 * (N : ℝ))) * M + 3) * B = Q
      generalize (W₁.card : ℝ) * ω = a at hω_le ⊢
      generalize (W₂.card : ℝ) * ω = b at hω_le ⊢
      generalize 16 * M * ω = d at hω_le ⊢
      clear * - hω_le
      linarith
    have hstep2 : |M * w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m)) -
        M * w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) (K : ℝ))| ≤ M * B * (θ * M / (N : ℝ)) := by
      have heq : M * w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m)) -
          M * w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) (K : ℝ)) =
          M * w K * (θ / 2) * (slk c (2 * (N : ℝ)) ((K : ℝ) - m) - slk c (2 * (N : ℝ)) (K : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hM_pos.le (h.nn K)) h02)]
      have hsl := slk_lip (c := c) (show (0 : ℝ) < 2 * (N : ℝ) by positivity) ((K : ℝ) - m) (K : ℝ)
      rw [show ((K : ℝ) - m) - (K : ℝ) = -(m : ℝ) by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)] at hsl
      have hm_le_M : (m : ℝ) ≤ M := by dsimp only [M]; linarith [show (0 : ℝ) ≤ m by positivity]
      have hmul : M * w K * (θ / 2) * |slk c (2 * (N : ℝ)) ((K : ℝ) - m) - slk c (2 * (N : ℝ)) (K : ℝ)| ≤
          M * B * (θ / 2) * (4 / (2 * (N : ℝ)) * (m : ℝ)) := by
        refine mul_le_mul ?_ hsl (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.le K) hM_pos.le) h02
      have hmul2 : M * B * (θ / 2) * (4 / (2 * (N : ℝ)) * (m : ℝ)) ≤ M * B * (θ * M / (N : ℝ)) := by
        have he : M * B * (θ / 2) * (4 / (2 * (N : ℝ)) * (m : ℝ)) = M * B * (θ * (m : ℝ) / (N : ℝ)) := by
          field_simp [hN_pos.ne']; ring
        rw [he]
        have hle_frac : θ * (m : ℝ) / (N : ℝ) ≤ θ * M / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le_M h0) hN_pos.le
        exact mul_le_mul_of_nonneg_left hle_frac (mul_nonneg hM_pos.le hB0)
      exact hmul.trans hmul2
    have hcomb : M * |tdef c N m θ 1 i w K + 2 * tdef c N m θ (-1) i' w K -
        w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) (K : ℝ))| ≤
        M * (B * (9 * θ ^ 2 + 16 * θ * M / (N : ℝ) + 40 / M) + 16 * ω) := by
      have heq : M * (tdef c N m θ 1 i w K + 2 * tdef c N m θ (-1) i' w K -
          w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) (K : ℝ))) =
          (M * (tdef c N m θ 1 i w K + 2 * tdef c N m θ (-1) i' w K) -
            M * w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m))) +
          (M * w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) ((K : ℝ) - m)) -
            M * w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) (K : ℝ))) := by ring
      have habs : M * |tdef c N m θ 1 i w K + 2 * tdef c N m θ (-1) i' w K -
          w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) (K : ℝ))| =
          |M * (tdef c N m θ 1 i w K + 2 * tdef c N m θ (-1) i' w K -
            w K * (3 + (θ / 2) * slk c (2 * (N : ℝ)) (K : ℝ)))| := by
        rw [abs_mul, abs_of_pos hM_pos]
      rw [habs, heq]
      refine (abs_add _ _).trans ?_
      have ha_sq : 9 * (θ / 2) ^ 2 * M * B ≤ M * B * (9 * θ ^ 2) := by
        have hsq : 9 * (θ / 2) ^ 2 ≤ 9 * θ ^ 2 := by nlinarith [sq_nonneg θ]
        calc 9 * (θ / 2) ^ 2 * M * B = M * B * (9 * (θ / 2) ^ 2) := by ring
          _ ≤ M * B * (9 * θ ^ 2) := mul_le_mul_of_nonneg_left hsq (mul_nonneg hM_pos.le hB0)
      have ha_MN : 16 * (θ / 2) * M / (2 * (N : ℝ)) * M * B + M * B * (θ * M / (N : ℝ)) ≤
          M * B * (16 * θ * M / (N : ℝ)) := by
        have he1 : 16 * (θ / 2) * M / (2 * (N : ℝ)) * M * B + M * B * (θ * M / (N : ℝ)) =
            M * B * (5 * θ * M / (N : ℝ)) := by field_simp [hN_pos.ne']; ring
        rw [he1]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM_pos.le hB0)
        exact div_le_div_of_nonneg_right (by linarith [mul_nonneg h0 hM_pos.le]) hN_pos.le
      have ha_c : 6 * B + 3 * B ≤ M * B * (40 / M) := by
        have he2 : M * B * (40 / M) = 40 * B := by field_simp [hM_pos.ne']; ring
        rw [he2]
        linarith
      have hrhs : 6 * B + 16 * M * ω +
          ((9 * (θ / 2) ^ 2 + 16 * (θ / 2) * M / (2 * (N : ℝ))) * M + 3) * B +
          M * B * (θ * M / (N : ℝ)) =
          (9 * (θ / 2) ^ 2 * M * B) +
          (16 * (θ / 2) * M / (2 * (N : ℝ)) * M * B + M * B * (θ * M / (N : ℝ))) +
          (6 * B + 3 * B) + 16 * M * ω := by ring
      have hrhs2 : M * (B * (9 * θ ^ 2 + 16 * θ * M / (N : ℝ) + 40 / M) + 16 * ω) =
          M * B * (9 * θ ^ 2) + M * B * (16 * θ * M / (N : ℝ)) + M * B * (40 / M) + 16 * M * ω := by
        ring
      linarith [hstep1, hstep2, ha_sq, ha_MN, ha_c, hrhs, hrhs2]
    exact (mul_le_mul_left hM_pos).1 hcomb

end LargeTrees.LongChains
