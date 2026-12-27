import Mathlib

/-! Loads of a vertex and of an edge whose depths grow linearly with a base `t`. -/

noncomputable section

namespace LargeTrees.LongChains
open Finset

/-- Load of label depth `x` by a vertex of slope `a`: base `t` with weight `W t`, offset uniform below `a*Q`. -/
def labW (a Q : ℕ) (T : Finset ℕ) (W : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ t ∈ T, W t * ((((range (a*Q)).filter fun c => a*t + c = x).card : ℝ) / (a*Q))

/-- Load of deficit `h` by an edge whose ends have slopes `a`, `a'` and independent offsets. -/
def lenW (a a' Q : ℕ) (T : Finset ℕ) (W : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ t ∈ T, W t * ((((range (a*Q) ×ˢ range (a'*Q)).filter fun c => (a+a')*t + (c.1+c.2) = h).card : ℝ) / ((a*Q)*(a'*Q)))

variable {a a' Q : ℕ} {T : Finset ℕ} {W : ℕ → ℝ} {x h : ℕ} {y : ℝ}

private lemma filter_range_mul_add_card (ha : 1 ≤ a) (t : ℕ) :
    ((range (a * Q)).filter fun c => a * t + c = x).card =
      if t ≤ x / a ∧ x / a < t + Q then 1 else 0 := by
  have ha0 : 0 < a := by omega
  by_cases h : t ≤ x / a ∧ x / a < t + Q
  · rw [if_pos h]
    have h1 : a * t ≤ x := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le ha0).1 h.1
    have h2 : x < a * t + a * Q := by
      rw [← Nat.mul_add, Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul ha0).1 h.2
    have hfilt : (range (a * Q)).filter (fun c => a * t + c = x) = {x - a * t} := by
      ext c
      simp only [mem_filter, mem_range, mem_singleton]
      omega
    rw [hfilt, card_singleton]
  · rw [if_neg h, card_eq_zero, filter_eq_empty_iff]
    intro c hc hcx
    rw [mem_range] at hc
    have h1 : t ≤ x / a := (Nat.le_div_iff_mul_le ha0).2 (by rw [Nat.mul_comm]; omega)
    have h2 : x / a < t + Q := (Nat.div_lt_iff_lt_mul ha0).2 (by
      rw [Nat.mul_comm, Nat.mul_add]
      omega)
    exact h ⟨h1, h2⟩

theorem labW_le (ha : 1 ≤ a) (hQ : 1 ≤ Q) (hy : 0 ≤ y) (hW : ∀ t ∈ T, t ≤ x/a → x/a < t+Q → W t ≤ y) : labW a Q T W x ≤ y/a := by
  unfold labW
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
  have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have hterm : ∀ t ∈ T,
      W t * ((((range (a * Q)).filter fun c => a * t + c = x).card : ℝ) / (a * Q)) =
        if t ≤ x / a ∧ x / a < t + Q then W t * (1 / ((a : ℝ) * Q)) else 0 := by
    intro t _
    rw [filter_range_mul_add_card ha t]
    by_cases hcond : t ≤ x / a ∧ x / a < t + Q
    · rw [if_pos hcond, if_pos hcond]
      simp [Nat.cast_mul]
    · rw [if_neg hcond, if_neg hcond]
      simp
  rw [sum_congr rfl hterm,
    ← sum_filter (fun t => t ≤ x / a ∧ x / a < t + Q) (fun t => W t * (1 / ((a : ℝ) * Q)))]
  have hsub :
      ∑ t ∈ T with t ≤ x / a ∧ x / a < t + Q, W t * (1 / ((a : ℝ) * Q)) ≤
        ∑ t ∈ T with t ≤ x / a ∧ x / a < t + Q, y * (1 / ((a : ℝ) * Q)) := by
    refine sum_le_sum fun t ht => ?_
    rw [mem_filter] at ht
    exact mul_le_mul_of_nonneg_right (hW t ht.1 ht.2.1 ht.2.2) (by positivity)
  refine hsub.trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : (T.filter fun t => t ≤ x / a ∧ x / a < t + Q).card ≤ Q := by
    calc (T.filter fun t => t ≤ x / a ∧ x / a < t + Q).card
        ≤ (range Q).card := card_le_card_of_injOn (fun t => x / a - t)
          (fun t ht => by rw [mem_filter] at ht; rw [mem_range]; show x / a - t < Q; omega)
          (fun t₁ ht₁ t₂ ht₂ hteq => by
            rw [mem_coe, mem_filter] at ht₁ ht₂
            dsimp only at hteq
            omega)
      _ = Q := card_range Q
  have hcardR : ((T.filter fun t => t ≤ x / a ∧ x / a < t + Q).card : ℝ) ≤ Q :=
    Nat.cast_le.2 hcard
  calc ((T.filter fun t => t ≤ x / a ∧ x / a < t + Q).card : ℝ) * (y * (1 / ((a : ℝ) * Q)))
      ≤ (Q : ℝ) * (y * (1 / ((a : ℝ) * Q))) :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = y / a := by
        field_simp [ha0.ne', hQ0.ne']; ring

theorem labW_ge (ha : 1 ≤ a) (hQ : 1 ≤ Q) (h0 : ∀ t, 0 ≤ W t) (hT : ∀ t, t ≤ x/a → x/a < t+Q → t ∈ T) (hx : Q ≤ x/a+1)
    (hW : ∀ t, t ≤ x/a → x/a < t+Q → y ≤ W t) : y/a ≤ labW a Q T W x := by
  unfold labW
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
  have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = (range Q).image (fun i => x / a - i) := ⟨_, rfl⟩
  have hS₀_sub : S₀ ⊆ T := by
    intro t ht
    rw [hS₀, mem_image] at ht
    rcases ht with ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    exact hT _ (by omega) (by omega)
  have hS₀_spec : ∀ t ∈ S₀, t ≤ x / a ∧ x / a < t + Q := by
    intro t ht
    rw [hS₀, mem_image] at ht
    rcases ht with ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    omega
  have hS₀_card : S₀.card = Q := by
    rw [hS₀, card_image_of_injOn]
    · exact card_range Q
    · intro i hi j hj hij
      rw [mem_coe, mem_range] at hi hj
      dsimp only at hij
      omega
  have hnn : ∀ t ∈ T, t ∉ S₀ →
      0 ≤ W t * ((((range (a * Q)).filter fun c => a * t + c = x).card : ℝ) / (a * Q)) :=
    fun t _ _ => mul_nonneg (h0 t) (by positivity)
  have hle_sum :
      ∑ t ∈ S₀, W t * ((((range (a * Q)).filter fun c => a * t + c = x).card : ℝ) / (a * Q)) ≤
        ∑ t ∈ T, W t * ((((range (a * Q)).filter fun c => a * t + c = x).card : ℝ) / (a * Q)) :=
    sum_le_sum_of_subset_of_nonneg hS₀_sub hnn
  refine le_trans ?_ hle_sum
  have hterm : ∑ _t ∈ S₀, y * (1 / ((a : ℝ) * Q)) ≤
      ∑ t ∈ S₀, W t * ((((range (a * Q)).filter fun c => a * t + c = x).card : ℝ) / (a * Q)) := by
    refine sum_le_sum fun t ht => ?_
    have hsp := hS₀_spec t ht
    rw [filter_range_mul_add_card ha t, if_pos hsp]
    simp only [Nat.cast_one, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hW t hsp.1 hsp.2) (by positivity)
  refine le_trans ?_ hterm
  rw [sum_const, hS₀_card, nsmul_eq_mul]
  apply le_of_eq
  field_simp [ha0.ne', hQ0.ne']; ring

private lemma filter_prod_card_eq_zero (t : ℕ)
    (ht : ¬ ((a + a') * t ≤ h ∧ h < (a + a') * (t + Q))) :
    ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro c hc hceq
  rw [mem_product, mem_range, mem_range] at hc
  have hQadd : (a + a') * (t + Q) = (a + a') * t + a * Q + a' * Q := by ring
  exact ht ⟨by omega, by omega⟩

private lemma tripleCount_eq :
    ∑ t ∈ T, ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card =
      ∑ c₁ ∈ range (a * Q), ∑ c₂ ∈ range (a' * Q),
        ∑ t ∈ T, if (a + a') * t + (c₁ + c₂) = h then 1 else 0 := by
  have hcard (t : ℕ) :
      ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card =
        ∑ c ∈ range (a * Q) ×ˢ range (a' * Q), if (a + a') * t + (c.1 + c.2) = h then 1 else 0 := by
    rw [card_eq_sum_ones, sum_filter]
  calc ∑ t ∈ T, ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card
      = ∑ t ∈ T, ∑ c ∈ range (a * Q) ×ˢ range (a' * Q),
          if (a + a') * t + (c.1 + c.2) = h then 1 else 0 := sum_congr rfl fun t _ => hcard t
    _ = ∑ c ∈ range (a * Q) ×ˢ range (a' * Q), ∑ t ∈ T,
          if (a + a') * t + (c.1 + c.2) = h then 1 else 0 := sum_comm
    _ = ∑ c₁ ∈ range (a * Q), ∑ c₂ ∈ range (a' * Q), ∑ t ∈ T,
          if (a + a') * t + (c₁ + c₂) = h then 1 else 0 := sum_product _ _ _

private lemma sum_ite_mul_add_le {s : ℕ} (hs : 0 < s) (c₁ c₂ : ℕ) :
    (∑ t ∈ T, if s * t + (c₁ + c₂) = h then 1 else 0) ≤
      if c₂ ≡ h - c₁ [MOD s] then 1 else 0 := by
  by_cases hex : ∃ t ∈ T, s * t + (c₁ + c₂) = h
  · rcases hex with ⟨t₀, ht₀, hteq⟩
    have hmod : c₂ ≡ h - c₁ [MOD s] := by
      rw [Nat.ModEq, show h - c₁ = s * t₀ + c₂ by omega, Nat.mul_add_mod]
    rw [if_pos hmod]
    refine le_of_eq ?_
    calc ∑ t ∈ T, (if s * t + (c₁ + c₂) = h then 1 else 0)
        = if s * t₀ + (c₁ + c₂) = h then 1 else 0 := by
          refine sum_eq_single_of_mem t₀ ht₀ fun t _ htne => if_neg fun heq => ?_
          have hmul : s * t = s * t₀ := by omega
          exact htne ((Nat.mul_right_inj hs.ne').1 hmul)
      _ = 1 := if_pos hteq
  · have hzero : ∑ t ∈ T, (if s * t + (c₁ + c₂) = h then 1 else 0) = 0 :=
      sum_eq_zero fun t ht => if_neg fun heq => hex ⟨t, ht, heq⟩
    rw [hzero]
    exact Nat.zero_le _

private lemma le_sum_ite_mul_add {s : ℕ} (c₁ c₂ : ℕ)
    (hc : c₁ + c₂ ≤ h) (hcQ : c₁ + c₂ < s * Q)
    (hT : ∀ t, s * t ≤ h → h < s * (t + Q) → t ∈ T) :
    (if c₂ ≡ h - c₁ [MOD s] then 1 else 0) ≤
      ∑ t ∈ T, if s * t + (c₁ + c₂) = h then 1 else 0 := by
  by_cases hmod : c₂ ≡ h - c₁ [MOD s]
  · rw [if_pos hmod]
    have hdvd : s ∣ h - (c₁ + c₂) := by
      rw [← Nat.sub_sub]
      exact (Nat.modEq_iff_dvd' (by omega)).1 hmod
    obtain ⟨t, ht⟩ : ∃ t, t = (h - (c₁ + c₂)) / s := ⟨_, rfl⟩
    have hst : s * t = h - (c₁ + c₂) := by
      rw [ht]
      exact Nat.mul_div_cancel_left' hdvd
    have hteq : s * t + (c₁ + c₂) = h := by omega
    have htT : t ∈ T := hT t (by omega) (by rw [Nat.mul_add]; omega)
    calc 1 = if s * t + (c₁ + c₂) = h then 1 else 0 := (if_pos hteq).symm
      _ ≤ ∑ x ∈ T, if s * x + (c₁ + c₂) = h then 1 else 0 :=
        single_le_sum (f := fun x => if s * x + (c₁ + c₂) = h then 1 else 0) (fun _ _ => Nat.zero_le _) htT
  · rw [if_neg hmod]
    exact Nat.zero_le _

private lemma count_modEq_eq (m s v : ℕ) (hs : 0 < s) :
    (∑ c₂ ∈ range m, if c₂ ≡ v [MOD s] then 1 else 0) =
      m / s + if v % s < m % s then 1 else 0 := by
  rw [← sum_filter (· ≡ v [MOD s]) (fun _ => 1), ← card_eq_sum_ones,
    ← Nat.count_eq_card_filter_range]
  exact Nat.count_modEq_card m hs v

private lemma one_div_mul_le_one_div (ha' : 1 ≤ a') (hQ : 1 ≤ Q) :
    1 / ((a' : ℝ) * Q) ≤ 1 / (Q : ℝ) := by
  have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have ha'1 : (1 : ℝ) ≤ a' := by exact_mod_cast ha'
  refine one_div_le_one_div_of_le hQ0 ?_
  calc (Q : ℝ) = 1 * Q := (one_mul _).symm
    _ ≤ a' * Q := mul_le_mul_of_nonneg_right ha'1 hQ0.le

private lemma tripleCount_le (ha : 1 ≤ a) (ha' : 1 ≤ a') (hQ : 1 ≤ Q) :
    ((∑ t ∈ T, ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card : ℕ) : ℝ) /
        (((a : ℝ) * Q) * ((a' : ℝ) * Q)) ≤
      1 / ((a : ℝ) + a') + 1 / Q := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
  have ha'0 : (0 : ℝ) < a' := Nat.cast_pos.2 (by omega)
  have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have haa' : (a : ℝ) + a' ≠ 0 := by positivity
  have hs0 : 0 < a + a' := by omega
  have hcount :
      ∑ t ∈ T, ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card ≤
        (a * Q) * ((a' * Q) / (a + a') + 1) := by
    rw [tripleCount_eq]
    calc ∑ c₁ ∈ range (a * Q), ∑ c₂ ∈ range (a' * Q), ∑ t ∈ T, (if (a + a') * t + (c₁ + c₂) = h then 1 else 0)
        ≤ ∑ c₁ ∈ range (a * Q), ∑ c₂ ∈ range (a' * Q), (if c₂ ≡ h - c₁ [MOD a + a'] then 1 else 0) :=
          sum_le_sum fun c₁ _ => sum_le_sum fun c₂ _ => sum_ite_mul_add_le hs0 c₁ c₂
      _ = ∑ c₁ ∈ range (a * Q), ((a' * Q) / (a + a') + if (h - c₁) % (a + a') < (a' * Q) % (a + a') then 1 else 0) :=
          sum_congr rfl fun c₁ _ => count_modEq_eq (a' * Q) (a + a') (h - c₁) hs0
      _ ≤ ∑ _c₁ ∈ range (a * Q), ((a' * Q) / (a + a') + 1) :=
          sum_le_sum fun c₁ _ => by split_ifs <;> omega
      _ = (a * Q) * ((a' * Q) / (a + a') + 1) := by
          rw [sum_const_nat (fun _ _ => rfl), card_range]
  have hcountR :
      ((∑ t ∈ T, ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card : ℕ) : ℝ) ≤
        ((a : ℝ) * Q) * (((a' : ℝ) * Q) / ((a : ℝ) + a') + 1) := by
    have h1 := Nat.cast_le (α := ℝ).2 hcount
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
    have hdiv : (((a' * Q) / (a + a') : ℕ) : ℝ) ≤ ((a' : ℝ) * Q) / ((a : ℝ) + a') := by
      have hd := Nat.cast_div_le (α := ℝ) (m := a' * Q) (n := a + a')
      rwa [Nat.cast_mul, Nat.cast_add] at hd
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right hdiv 1) (by positivity))
  have hdiv2 :
      ((∑ t ∈ T, ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card : ℕ) : ℝ) /
          (((a : ℝ) * Q) * ((a' : ℝ) * Q)) ≤
        1 / ((a : ℝ) + a') + 1 / ((a' : ℝ) * Q) := by
    have h3 := div_le_div_of_nonneg_right hcountR (by positivity : (0 : ℝ) ≤ ((a : ℝ) * Q) * ((a' : ℝ) * Q))
    refine h3.trans_eq ?_
    field_simp [ha0.ne', ha'0.ne', hQ0.ne', haa']; ring
  exact hdiv2.trans (add_le_add_left (one_div_mul_le_one_div ha' hQ) _)

private lemma le_tripleCount (ha : 1 ≤ a) (ha' : 1 ≤ a') (hQ : 1 ≤ Q)
    (hh : (a + a') * Q ≤ h) (hT : ∀ t, (a + a') * t ≤ h → h < (a + a') * (t + Q) → t ∈ T) :
    1 / ((a : ℝ) + a') - 1 / Q ≤
      ((∑ t ∈ T, ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card : ℕ) : ℝ) /
        (((a : ℝ) * Q) * ((a' : ℝ) * Q)) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
  have ha'0 : (0 : ℝ) < a' := Nat.cast_pos.2 (by omega)
  have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have haa' : (a : ℝ) + a' ≠ 0 := by positivity
  have hs0 : 0 < a + a' := by omega
  have hcount :
      (a * Q) * ((a' * Q) / (a + a')) ≤
        ∑ t ∈ T, ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card := by
    rw [tripleCount_eq]
    have hQmul : (a + a') * Q = a * Q + a' * Q := Nat.add_mul a a' Q
    calc (a * Q) * ((a' * Q) / (a + a'))
        = ∑ _c₁ ∈ range (a * Q), ((a' * Q) / (a + a')) := by
          rw [sum_const_nat (fun _ _ => rfl), card_range]
      _ ≤ ∑ c₁ ∈ range (a * Q), ((a' * Q) / (a + a') + if (h - c₁) % (a + a') < (a' * Q) % (a + a') then 1 else 0) :=
          sum_le_sum fun c₁ _ => Nat.le_add_right _ _
      _ = ∑ c₁ ∈ range (a * Q), ∑ c₂ ∈ range (a' * Q), (if c₂ ≡ h - c₁ [MOD a + a'] then 1 else 0) :=
          sum_congr rfl fun c₁ _ => (count_modEq_eq (a' * Q) (a + a') (h - c₁) hs0).symm
      _ ≤ ∑ c₁ ∈ range (a * Q), ∑ c₂ ∈ range (a' * Q), ∑ t ∈ T, (if (a + a') * t + (c₁ + c₂) = h then 1 else 0) :=
          sum_le_sum fun c₁ hc₁ => sum_le_sum fun c₂ hc₂ => by
            rw [mem_range] at hc₁ hc₂
            exact le_sum_ite_mul_add c₁ c₂ (by omega) (by omega) hT
  have hcountR :
      ((a : ℝ) * Q) * (((a' : ℝ) * Q) / ((a : ℝ) + a') - 1) ≤
        ((∑ t ∈ T, ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card : ℕ) : ℝ) := by
    have h1 := Nat.cast_le (α := ℝ).2 hcount
    rw [Nat.cast_mul, Nat.cast_mul] at h1
    have hdiv : ((a' : ℝ) * Q) / ((a : ℝ) + a') - 1 ≤ (((a' * Q) / (a + a') : ℕ) : ℝ) := by
      have hlt : a' * Q < (a + a') * ((a' * Q) / (a + a') + 1) := Nat.lt_mul_div_succ (a' * Q) hs0
      have hltR : ((a' : ℝ) * Q) < ((a : ℝ) + a') * ((((a' * Q) / (a + a') : ℕ) : ℝ) + 1) := by
        have hlt' := Nat.cast_lt (α := ℝ).2 hlt
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hlt'
      have hltdiv : ((a' : ℝ) * Q) / ((a : ℝ) + a') < (((a' * Q) / (a + a') : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) + a')).2 (by linarith)
      linarith
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans h1
  have hdiv2 :
      1 / ((a : ℝ) + a') - 1 / ((a' : ℝ) * Q) ≤
        ((∑ t ∈ T, ((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card : ℕ) : ℝ) /
          (((a : ℝ) * Q) * ((a' : ℝ) * Q)) := by
    have h3 := div_le_div_of_nonneg_right hcountR (by positivity : (0 : ℝ) ≤ ((a : ℝ) * Q) * ((a' : ℝ) * Q))
    refine le_trans ?_ h3
    apply le_of_eq
    field_simp [ha0.ne', ha'0.ne', hQ0.ne', haa']; ring
  have hdiv3 : 1 / ((a : ℝ) + a') - 1 / (Q : ℝ) ≤ 1 / ((a : ℝ) + a') - 1 / ((a' : ℝ) * Q) := by
    linarith [one_div_mul_le_one_div ha' hQ]
  exact hdiv3.trans hdiv2

theorem lenW_le (ha : 1 ≤ a) (ha' : 1 ≤ a') (hQ : 1 ≤ Q) (hy : 0 ≤ y) (hW : ∀ t ∈ T, (a+a')*t ≤ h → h < (a+a')*(t+Q) → W t ≤ y) :
    lenW a a' Q T W h ≤ y*(1/((a:ℝ)+a') + 1/Q) := by
  unfold lenW
  have hstep1 :
      ∑ t ∈ T, W t * ((((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card : ℝ) / ((a * Q) * (a' * Q))) ≤
        ∑ t ∈ T, y * ((((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card : ℝ) / ((a * Q) * (a' * Q))) := by
    refine sum_le_sum fun t ht => ?_
    by_cases hgood : (a + a') * t ≤ h ∧ h < (a + a') * (t + Q)
    · exact mul_le_mul_of_nonneg_right (hW t ht hgood.1 hgood.2) (by positivity)
    · rw [filter_prod_card_eq_zero t hgood]
      simp only [Nat.cast_zero, zero_div, mul_zero, le_refl]
  refine hstep1.trans ?_
  rw [← mul_sum, ← sum_div, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (tripleCount_le ha ha' hQ) hy

theorem lenW_ge (ha : 1 ≤ a) (ha' : 1 ≤ a') (hQ : 1 ≤ Q) (hy : 0 ≤ y) (hT : ∀ t, (a+a')*t ≤ h → h < (a+a')*(t+Q) → t ∈ T)
    (hh : (a+a')*Q ≤ h) (hW : ∀ t, (a+a')*t ≤ h → h < (a+a')*(t+Q) → y ≤ W t) :
    y*(1/((a:ℝ)+a') - 1/Q) ≤ lenW a a' Q T W h := by
  unfold lenW
  have hstep1 :
      ∑ t ∈ T, y * ((((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card : ℝ) / ((a * Q) * (a' * Q))) ≤
        ∑ t ∈ T, W t * ((((range (a * Q) ×ˢ range (a' * Q)).filter fun c => (a + a') * t + (c.1 + c.2) = h).card : ℝ) / ((a * Q) * (a' * Q))) := by
    refine sum_le_sum fun t _ => ?_
    by_cases hgood : (a + a') * t ≤ h ∧ h < (a + a') * (t + Q)
    · exact mul_le_mul_of_nonneg_right (hW t hgood.1 hgood.2) (by positivity)
    · rw [filter_prod_card_eq_zero t hgood]
      simp only [Nat.cast_zero, zero_div, mul_zero, le_refl]
  refine le_trans ?_ hstep1
  rw [← mul_sum, ← sum_div, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (le_tripleCount ha ha' hQ hh hT) hy

end LargeTrees.LongChains
