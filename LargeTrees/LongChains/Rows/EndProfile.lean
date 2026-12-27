import LargeTrees.LongChains.Rows.MainPatterns

/-! Slowly varying profile near the ends and the base weights of the main rows. -/

noncomputable section

namespace LargeTrees.LongChains
open Finset

/-- `1` below `X₀`, `0` above `X₁`, linear in the logarithm between. -/
def prof (X₀ X₁ x : ℝ) : ℝ := max 0 (min 1 (Real.log (X₁/x) / Real.log (X₁/X₀)))

/-- Distance of a base from the nearer end. -/
def dep (N k : ℕ) : ℕ := min k (2*N-2-k)

/-- Base weights of the main rows before normalization. -/
def rawW (N : ℕ) (X₀ X₁ : ℝ) (k : ℕ) : ℝ := if k ≤ 2*N-2 then 1 - prof X₀ X₁ ((dep N k : ℝ)+1) else 0

/-- Base weights of the main rows. -/
def baseW (N : ℕ) (X₀ X₁ : ℝ) (k : ℕ) : ℝ := rawW N X₀ X₁ k / ∑ i ∈ range (2*N-1), rawW N X₀ X₁ i

variable {X₀ X₁ x y : ℝ} {N m : ℕ} {θ : ℝ}

private lemma log_ratio_pos (h0 : 0 < X₀) (h1 : X₀ < X₁) : 0 < Real.log (X₁ / X₀) :=
  Real.log_pos ((one_lt_div h0).2 h1)

private lemma prof_quot_le (h0 : 0 < X₀) (h1 : X₀ < X₁) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (X₁ / b) / Real.log (X₁ / X₀) ≤ Real.log (X₁ / a) / Real.log (X₁ / X₀) := by
  have hb : 0 < b := ha.trans_le hab
  have hX1 : 0 < X₁ := h0.trans h1
  have hdiv : X₁ / b ≤ X₁ / a := (div_le_div_iff_of_pos_left hX1 hb ha).2 hab
  have hlog : Real.log (X₁ / b) ≤ Real.log (X₁ / a) := Real.log_le_log (div_pos hX1 hb) hdiv
  exact (div_le_div_iff_of_pos_right (log_ratio_pos h0 h1)).2 hlog

private lemma clamp_sub_le {a b : ℝ} (hab : b ≤ a) :
    max (0:ℝ) (min 1 a) - max 0 (min 1 b) ≤ a - b := by
  have h1 : min (1:ℝ) a ≤ max 0 (min 1 b) + (a - b) := by
    rcases le_total 1 b with hb | hb
    · rw [min_eq_left hb]
      linarith [min_le_left (1:ℝ) a, le_max_right (0:ℝ) 1]
    · rw [min_eq_right hb]
      linarith [min_le_right (1:ℝ) a, le_max_right (0:ℝ) b]
  have h2 : (0:ℝ) ≤ max 0 (min 1 b) + (a - b) := by
    linarith [le_max_left (0:ℝ) (min 1 b)]
  linarith [max_le h2 h1]

theorem prof_nn : 0 ≤ prof X₀ X₁ x := by
  unfold prof
  exact le_max_left _ _

theorem prof_le : prof X₀ X₁ x ≤ 1 := by
  unfold prof
  exact max_le zero_le_one (min_le_left _ _)

theorem prof_one (h0 : 0 < X₀) (h1 : X₀ < X₁) (hx : 0 < x) (hx' : x ≤ X₀) : prof X₀ X₁ x = 1 := by
  have hX1 : 0 < X₁ := h0.trans h1
  have hdiv : X₁ / X₀ ≤ X₁ / x := (div_le_div_iff_of_pos_left hX1 h0 hx).2 hx'
  have hlog : Real.log (X₁ / X₀) ≤ Real.log (X₁ / x) := Real.log_le_log (div_pos hX1 h0) hdiv
  have hden : 0 < Real.log (X₁ / X₀) := log_ratio_pos h0 h1
  have hq : 1 ≤ Real.log (X₁ / x) / Real.log (X₁ / X₀) := (one_le_div hden).2 hlog
  unfold prof
  rw [min_eq_left hq, max_eq_right zero_le_one]

theorem prof_zero (h0 : 0 < X₀) (h1 : X₀ < X₁) (hx : X₁ ≤ x) : prof X₀ X₁ x = 0 := by
  have hX1 : 0 < X₁ := h0.trans h1
  have hx_pos : 0 < x := hX1.trans_le hx
  have hdiv : X₁ / x ≤ 1 := (div_le_one hx_pos).2 hx
  have hlog : Real.log (X₁ / x) ≤ 0 := Real.log_nonpos (div_nonneg hX1.le hx_pos.le) hdiv
  have hden : 0 < Real.log (X₁ / X₀) := log_ratio_pos h0 h1
  have hq : Real.log (X₁ / x) / Real.log (X₁ / X₀) ≤ 0 :=
    div_nonpos_iff.2 (Or.inr ⟨hlog, hden.le⟩)
  unfold prof
  exact max_eq_left ((min_le_right 1 _).trans hq)

theorem prof_anti (h0 : 0 < X₀) (h1 : X₀ < X₁) (hx : 0 < x) (hxy : x ≤ y) : prof X₀ X₁ y ≤ prof X₀ X₁ x := by
  unfold prof
  exact max_le_max le_rfl (min_le_min le_rfl (prof_quot_le h0 h1 hx hxy))

theorem prof_slow (h0 : 0 < X₀) (h1 : X₀ < X₁) {C : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ C*x) :
    prof X₀ X₁ x - prof X₀ X₁ y ≤ Real.log C / Real.log (X₁/X₀) := by
  have hy_pos : 0 < y := hx.trans_le hxy
  have hX1 : 0 < X₁ := h0.trans h1
  have hden : 0 < Real.log (X₁ / X₀) := log_ratio_pos h0 h1
  have hclamp : prof X₀ X₁ x - prof X₀ X₁ y ≤
      Real.log (X₁ / x) / Real.log (X₁ / X₀) - Real.log (X₁ / y) / Real.log (X₁ / X₀) := by
    unfold prof
    exact clamp_sub_le (prof_quot_le h0 h1 hx hxy)
  have hdiff_log : Real.log (X₁ / x) - Real.log (X₁ / y) = Real.log (y / x) := by
    rw [Real.log_div hX1.ne' hx.ne', Real.log_div hX1.ne' hy_pos.ne', Real.log_div hy_pos.ne' hx.ne']
    ring
  have hlogC : Real.log (y / x) ≤ Real.log C :=
    Real.log_le_log (div_pos hy_pos hx) ((div_le_iff₀ hx).2 hy)
  calc prof X₀ X₁ x - prof X₀ X₁ y
      ≤ Real.log (X₁ / x) / Real.log (X₁ / X₀) - Real.log (X₁ / y) / Real.log (X₁ / X₀) := hclamp
    _ = (Real.log (X₁ / x) - Real.log (X₁ / y)) / Real.log (X₁ / X₀) := (sub_div _ _ _).symm
    _ = Real.log (y / x) / Real.log (X₁ / X₀) := by rw [hdiff_log]
    _ ≤ Real.log C / Real.log (X₁ / X₀) := (div_le_div_iff_of_pos_right hden).2 hlogC

lemma rawW_nn {N k : ℕ} {X₀ X₁ : ℝ} : 0 ≤ rawW N X₀ X₁ k := by
  unfold rawW
  split_ifs
  · linarith [prof_le (X₀ := X₀) (X₁ := X₁) (x := (dep N k : ℝ) + 1)]
  · exact le_rfl

lemma rawW_le_one {N k : ℕ} {X₀ X₁ : ℝ} : rawW N X₀ X₁ k ≤ 1 := by
  unfold rawW
  split_ifs
  · linarith [prof_nn (X₀ := X₀) (X₁ := X₁) (x := (dep N k : ℝ) + 1)]
  · exact zero_le_one

lemma rawW_of_le {N k : ℕ} {X₀ X₁ : ℝ} (hk : k ≤ 2*N-2) :
    rawW N X₀ X₁ k = 1 - prof X₀ X₁ ((dep N k : ℝ) + 1) := if_pos hk

theorem raw_mass (hN : 1 ≤ N) (h0 : 0 < X₀) (h1 : X₀ < X₁) (h2 : 4*X₁ ≤ N) : (N:ℝ) ≤ ∑ i ∈ range (2*N-1), rawW N X₀ X₁ i := by
  have hsub : Ico (N / 4) (2 * N - 1 - N / 4) ⊆ range (2 * N - 1) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [mem_range]
    omega
  have hval : ∀ k ∈ Ico (N / 4) (2 * N - 1 - N / 4), rawW N X₀ X₁ k = 1 := by
    intro k hk
    rw [mem_Ico] at hk
    have hdep : N / 4 ≤ dep N k := by
      unfold dep
      exact Nat.le_min.2 ⟨hk.1, by omega⟩
    have hnat : N < 4 * (dep N k + 1) := by omega
    have hreal : (N : ℝ) < 4 * ((dep N k : ℝ) + 1) := by
      have hcast : ((N : ℕ) : ℝ) < ((4 * (dep N k + 1) : ℕ) : ℝ) := Nat.cast_lt.2 hnat
      push_cast at hcast
      exact hcast
    have hX1 : X₁ ≤ (dep N k : ℝ) + 1 := by linarith
    unfold rawW
    rw [if_pos (by omega), prof_zero h0 h1 hX1]
    ring
  have hsum : ∑ k ∈ Ico (N / 4) (2 * N - 1 - N / 4), rawW N X₀ X₁ k =
      ((Ico (N / 4) (2 * N - 1 - N / 4)).card : ℝ) := by
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, mul_one]
  have hcard : N ≤ (Ico (N / 4) (2 * N - 1 - N / 4)).card := by
    rw [Nat.card_Ico]
    omega
  have hN_le : (N : ℝ) ≤ ((Ico (N / 4) (2 * N - 1 - N / 4)).card : ℝ) := Nat.cast_le.2 hcard
  exact hN_le.trans (hsum.symm.trans_le (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => rawW_nn))

private lemma dep_sym {N k : ℕ} (hk : k ≤ 2*N-2) : dep N (2*N-2-k) = dep N k := by
  unfold dep
  rw [show 2*N-2-(2*N-2-k) = k by omega]
  exact min_comm _ _

private lemma rawW_sym {N k : ℕ} {X₀ X₁ : ℝ} (hk : k ≤ 2*N-2) :
    rawW N X₀ X₁ (2*N-2-k) = rawW N X₀ X₁ k := by
  unfold rawW
  rw [if_pos (by omega), if_pos hk, dep_sym hk]

theorem baseW_base (hN : 1 ≤ N) (h0 : 0 < X₀) (h1 : X₀ < X₁) (h2 : 4*X₁ ≤ N) : BaseW N (baseW N X₀ X₁) := by
  have hmass : (N : ℝ) ≤ ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i := raw_mass hN h0 h1 h2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hSpos : 0 < ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i := hNpos.trans_le hmass
  refine
    { nn := fun k => ?_
      one := ?_
      sym := fun k hk => ?_
      top := ?_ }
  · unfold baseW
    exact div_nonneg rawW_nn hSpos.le
  · unfold baseW
    rw [← sum_div, div_eq_mul_inv, mul_inv_cancel₀ hSpos.ne']
  · unfold baseW
    rw [rawW_sym hk]
  · unfold baseW
    have htop : rawW N X₀ X₁ (2 * N - 1) = 0 := by
      unfold rawW
      exact if_neg (by omega)
    rw [htop, zero_div]

private lemma dep_sub_le_of_le {N k k' : ℕ} (hkk' : k ≤ k') :
    |(dep N k : ℝ) - (dep N k' : ℝ)| ≤ (k' : ℝ) - k := by
  have hZ : (dep N k : ℤ) - (dep N k' : ℤ) ≤ (k' : ℤ) - k ∧
      (dep N k' : ℤ) - (dep N k : ℤ) ≤ (k' : ℤ) - k := by
    unfold dep
    rcases min_cases k (2*N-2-k) with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
      rcases min_cases k' (2*N-2-k') with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
      rw [e1, e2] <;> constructor <;> omega
  have hR1 : (dep N k : ℝ) - (dep N k' : ℝ) ≤ (k' : ℝ) - k := by exact_mod_cast hZ.1
  have hR2 : (dep N k' : ℝ) - (dep N k : ℝ) ≤ (k' : ℝ) - k := by exact_mod_cast hZ.2
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma dep_lip {N k k' : ℕ} :
    |(dep N k : ℝ) - (dep N k' : ℝ)| ≤ |(k : ℝ) - k'| := by
  rcases le_total k k' with h | h
  · rw [abs_sub_comm (k : ℝ) k', abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
    exact dep_sub_le_of_le h
  · rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h)), abs_sub_comm (dep N k : ℝ) (dep N k' : ℝ)]
    exact dep_sub_le_of_le h

private lemma min_le_dep_add_two {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ 2*N-2) :
    min (k : ℝ) (2*N - k) ≤ (dep N k : ℝ) + 2 := by
  unfold dep
  rcases min_cases k (2*N-2-k) with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e]
    linarith [min_le_left (k : ℝ) (2*N - k)]
  · rw [e]
    have hsub : ((2*N-2-k : ℕ) : ℝ) = 2*(N : ℝ) - 2 - k := by
      rw [Nat.cast_sub hk, Nat.cast_sub (by omega : 2 ≤ 2 * N)]
      push_cast
      ring
    rw [hsub]
    linarith [min_le_right (k : ℝ) (2*N - k)]

private lemma dep_ratio_four (hN : 1 ≤ N) (hθ' : θ ≤ 1/2)
    (h0 : 40*((m:ℝ)+1) ≤ X₀) {k k' : ℕ} (hk : k ≤ 2*N-2)
    (hdiff : |(k:ℝ) - k'| ≤ 2*m + 4 + θ*min (k:ℝ) (2*N-k))
    (hbig : X₀ < (dep N k : ℝ) + 1 ∨ X₀ < (dep N k' : ℝ) + 1) :
    (dep N k : ℝ) + 1 ≤ 4 * ((dep N k' : ℝ) + 1) ∧
      (dep N k' : ℝ) + 1 ≤ 4 * ((dep N k : ℝ) + 1) := by
  have hk_nonneg : (0 : ℝ) ≤ min (k : ℝ) (2 * N - k) := by
    refine le_min (Nat.cast_nonneg _) ?_
    have h2N : (k : ℝ) ≤ ((2 * N : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
    push_cast at h2N
    linarith
  have hmin_le : min (k : ℝ) (2 * N - k) ≤ (dep N k : ℝ) + 2 := min_le_dep_add_two hN hk
  have hθmin : θ * min (k : ℝ) (2 * N - k) ≤ ((dep N k : ℝ) + 2) / 2 := by
    have h1 := mul_le_mul hθ' hmin_le hk_nonneg (by norm_num)
    linarith
  have hlip : |(dep N k : ℝ) - (dep N k' : ℝ)| ≤ |(k : ℝ) - k'| := dep_lip
  have hDD' : |(dep N k : ℝ) - (dep N k' : ℝ)| ≤ 2 * m + 4 + ((dep N k : ℝ) + 2) / 2 :=
    hlip.trans (hdiff.trans (add_le_add_left hθmin _))
  rw [abs_le] at hDD'
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd0 : (0 : ℝ) ≤ dep N k := Nat.cast_nonneg _
  have hd'0 : (0 : ℝ) ≤ dep N k' := Nat.cast_nonneg _
  rcases hbig with hbk | hbk'
  · constructor <;> linarith [hDD'.1, hDD'.2]
  · constructor <;> linarith [hDD'.1, hDD'.2]

private lemma prof_sub_le_of_le (h0 : 0 < X₀) (h1 : X₀ < X₁) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 4 * a) :
    |prof X₀ X₁ a - prof X₀ X₁ b| ≤ Real.log 4 / Real.log (X₁ / X₀) := by
  have hanti : prof X₀ X₁ b ≤ prof X₀ X₁ a := prof_anti h0 h1 ha hab
  rw [abs_of_nonneg (sub_nonneg.2 hanti)]
  exact prof_slow h0 h1 ha hab hb

private lemma baseW_slow_step (hN : 1 ≤ N) (hθ' : θ ≤ 1/2)
    (h0 : 40*((m:ℝ)+1) ≤ X₀) (h1 : X₀ < X₁) (h2 : 4*X₁ ≤ N)
    {k k' : ℕ} (hk : k ≤ 2*N-2) (hk' : k' ≤ 2*N-2)
    (hdiff : |(k:ℝ) - k'| ≤ 2*m + 4 + θ*min (k:ℝ) (2*N-k)) :
    |baseW N X₀ X₁ k - baseW N X₀ X₁ k'| ≤ 1/N * (Real.log 4 / Real.log (X₁/X₀)) := by
  have hX₀ : 0 < X₀ := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmass : (N : ℝ) ≤ ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i := raw_mass hN hX₀ h1 h2
  have hSpos : 0 < ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i := hNpos.trans_le hmass
  have hprof : |prof X₀ X₁ ((dep N k : ℝ) + 1) - prof X₀ X₁ ((dep N k' : ℝ) + 1)| ≤
      Real.log 4 / Real.log (X₁ / X₀) := by
    have hDpos : (0 : ℝ) < (dep N k : ℝ) + 1 := by positivity
    have hD'pos : (0 : ℝ) < (dep N k' : ℝ) + 1 := by positivity
    by_cases hboth : (dep N k : ℝ) + 1 ≤ X₀ ∧ (dep N k' : ℝ) + 1 ≤ X₀
    · rw [prof_one hX₀ h1 hDpos hboth.1, prof_one hX₀ h1 hD'pos hboth.2, sub_self, abs_zero]
      exact div_nonneg (Real.log_nonneg (by norm_num)) (log_ratio_pos hX₀ h1).le
    · have hbig : X₀ < (dep N k : ℝ) + 1 ∨ X₀ < (dep N k' : ℝ) + 1 := by
        rw [not_and_or, not_le, not_le] at hboth
        exact hboth
      obtain ⟨hD4, hD'4⟩ := dep_ratio_four hN hθ' h0 hk hdiff hbig
      rcases le_total ((dep N k : ℝ) + 1) ((dep N k' : ℝ) + 1) with hle | hle
      · exact prof_sub_le_of_le hX₀ h1 hDpos hle hD'4
      · rw [abs_sub_comm]
        exact prof_sub_le_of_le hX₀ h1 hD'pos hle hD4
  have hraw : baseW N X₀ X₁ k - baseW N X₀ X₁ k' =
      (prof X₀ X₁ ((dep N k' : ℝ) + 1) - prof X₀ X₁ ((dep N k : ℝ) + 1)) /
        ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i := by
    unfold baseW
    rw [rawW_of_le hk, rawW_of_le hk', ← sub_div]
    ring
  rw [hraw, abs_div, abs_of_pos hSpos, abs_sub_comm]
  calc |prof X₀ X₁ ((dep N k : ℝ) + 1) - prof X₀ X₁ ((dep N k' : ℝ) + 1)| /
        ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i
      ≤ (Real.log 4 / Real.log (X₁ / X₀)) / ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i :=
        (div_le_div_iff_of_pos_right hSpos).2 hprof
    _ = (1 / ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i) * (Real.log 4 / Real.log (X₁ / X₀)) := by ring
    _ ≤ 1 / (N : ℝ) * (Real.log 4 / Real.log (X₁ / X₀)) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hNpos hmass)
          (div_nonneg (Real.log_nonneg (by norm_num)) (log_ratio_pos hX₀ h1).le)

theorem baseW_slow (hN : 1 ≤ N) (hθ' : θ ≤ 1/2) (h0 : 40*((m:ℝ)+1) ≤ X₀) (h1 : X₀ < X₁) (h2 : 4*X₁ ≤ N) :
    Slow N m θ (baseW N X₀ X₁) (1/N) (1/N * (Real.log 4 / Real.log (X₁/X₀))) := by
  have hX₀ : 0 < X₀ := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmass : (N : ℝ) ≤ ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i := raw_mass hN hX₀ h1 h2
  have hSpos : 0 < ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i := hNpos.trans_le hmass
  refine
    { nn := (baseW_base hN hX₀ h1 h2).nn
      le := fun k => ?_
      supp := fun k hk => ?_
      slow := fun k k' hk hk' hdiff => baseW_slow_step hN hθ' h0 h1 h2 hk hk' hdiff }
  · unfold baseW
    calc rawW N X₀ X₁ k / ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i
        ≤ 1 / ∑ i ∈ range (2 * N - 1), rawW N X₀ X₁ i :=
          (div_le_div_iff_of_pos_right hSpos).2 rawW_le_one
      _ ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNpos hmass
  · have hraw_ne : rawW N X₀ X₁ k ≠ 0 := by
      intro hzero
      apply hk
      unfold baseW
      rw [hzero, zero_div]
    have hk_le : k ≤ 2 * N - 2 := by
      by_contra hgt
      apply hraw_ne
      unfold rawW
      exact if_neg hgt
    have hdep_ge : 16 * (m + 1) ≤ dep N k := by
      by_contra hlt
      have hle_nat : dep N k + 1 ≤ 16 * (m + 1) := by omega
      have hle_real : (dep N k : ℝ) + 1 ≤ 16 * ((m : ℝ) + 1) := by
        have hcast : ((dep N k + 1 : ℕ) : ℝ) ≤ ((16 * (m + 1) : ℕ) : ℝ) := Nat.cast_le.2 hle_nat
        push_cast at hcast
        exact hcast
      have hD_pos : (0 : ℝ) < (dep N k : ℝ) + 1 := by positivity
      have hD_le : (dep N k : ℝ) + 1 ≤ X₀ := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      apply hraw_ne
      unfold rawW
      rw [if_pos hk_le, prof_one hX₀ h1 hD_pos hD_le, sub_self]
    have hdep1 : dep N k ≤ k := by
      unfold dep
      exact min_le_left _ _
    have hdep2 : dep N k ≤ 2 * N - 2 - k := by
      unfold dep
      exact min_le_right _ _
    exact ⟨by omega, by omega⟩

end LargeTrees.LongChains
