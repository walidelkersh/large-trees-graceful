import LargeTrees.LongChains.Class4.LabellingFromTree
import LargeTrees.LongChains.Supply.AllLongLengths

/-!
# Class 4: the scale functions and their inequalities

Two tiers: scales below `j₀` have coarse windows `ϑ₁` and corrections `pe`, the others `ϑ₀`, `p₀`. The load factor changes from `k₁` to `k₂` only at `j₀ + 4`, so no length sees both a coarse scale and the factor `k₂`.
**`s4_ok`** (`S4Num`), **`low_ok`** (`LowNum`), **`sup4_ok`** (`Sup4Num`) reduce the structures to inequalities between the constants.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset

/-- Two tiers. -/
def tier (j₀ : ℕ) (x y : ℝ) (j : ℕ) : ℝ := if j < j₀ then x else y

theorem tier_lt {j₀ j : ℕ} {x y : ℝ} (h : j < j₀) : tier j₀ x y j = x := if_pos h
theorem tier_ge {j₀ j : ℕ} {x y : ℝ} (h : j₀ ≤ j) : tier j₀ x y j = y := if_neg (not_lt.2 h)

/-- Window lengths. -/
def qT (U j₀ : ℕ) (ϑ₁ ϑ₀ : ℝ) (j : ℕ) : ℕ := ⌊tier j₀ ϑ₁ ϑ₀ j * ((2^j*U : ℕ) : ℝ)⌋₊

theorem pathB_len (ι : ℝ) : pathB.bun.len ι = 2/3 + 2*ι := by
  unfold Bun.len
  rw [Fintype.sum_bool]
  simp only [SBun.bun, pathB, reduceCtorEq, if_true, if_false]
  norm_num; ring

section q
variable {U j₀ : ℕ} {ϑ₁ ϑ₀ M₁ M₀ : ℝ}

theorem pwm {i j U : ℕ} (h : i ≤ j) : 2^i*U ≤ 2^j*U := Nat.mul_le_mul_right U (Nat.pow_le_pow_right (by norm_num) h)

theorem qT_le (h1 : 0 ≤ ϑ₁) (h0 : 0 ≤ ϑ₀) (j : ℕ) : (qT U j₀ ϑ₁ ϑ₀ j : ℝ) ≤ tier j₀ ϑ₁ ϑ₀ j * ((2^j*U : ℕ) : ℝ) :=
  Nat.floor_le (mul_nonneg (by unfold tier; split_ifs <;> assumption) (Nat.cast_nonneg _))

theorem qT_le1 (h0 : 0 ≤ ϑ₀) (h : ϑ₀ ≤ ϑ₁) (j : ℕ) : (qT U j₀ ϑ₁ ϑ₀ j : ℝ) ≤ ϑ₁ * ((2^j*U : ℕ) : ℝ) :=
  (qT_le (h0.trans h) h0 j).trans (mul_le_mul_of_nonneg_right (by unfold tier; split_ifs; exacts [le_rfl, h]) (Nat.cast_nonneg _))

theorem qT_U (h0 : 0 ≤ ϑ₀) (h : ϑ₀ ≤ ϑ₁) (h1 : ϑ₁ ≤ 1) (j : ℕ) : qT U j₀ ϑ₁ ϑ₀ j ≤ 2^j*U := by
  have h2 := qT_le1 (U := U) (j₀ := j₀) h0 h j
  have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (2^j*U))
  exact_mod_cast (h2.trans h3).trans_eq (one_mul _)

/-- The windows are long. -/
theorem qT_ge (h1 : 0 ≤ ϑ₁) (h0 : 0 ≤ ϑ₀) (m1 : M₁ + 1 ≤ ϑ₁*U) (m0 : M₀ + 1 ≤ ϑ₀*(2^j₀*U : ℕ)) (j : ℕ) : tier j₀ M₁ M₀ j ≤ qT U j₀ ϑ₁ ϑ₀ j := by
  have h2 := Nat.lt_floor_add_one (tier j₀ ϑ₁ ϑ₀ j * ((2^j*U : ℕ) : ℝ))
  unfold qT
  by_cases h : j < j₀
  · rw [tier_lt h] at h2 ⊢; rw [tier_lt h]
    have h3 : (U:ℝ) ≤ ((2^j*U : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left U (Nat.two_pow_pos j)
    linarith [mul_le_mul_of_nonneg_left h3 h1]
  · rw [tier_ge (not_lt.1 h)] at h2 ⊢; rw [tier_ge (not_lt.1 h)]
    have h3 : ((2^j₀*U : ℕ) : ℝ) ≤ ((2^j*U : ℕ) : ℝ) := by exact_mod_cast pwm (not_lt.1 h)
    linarith [mul_le_mul_of_nonneg_left h3 h0]

theorem one_div_qT {ι₁ ι₀ : ℝ} (h1 : 0 ≤ ϑ₁) (h0 : 0 ≤ ϑ₀) (i1 : 0 < ι₁) (i0 : 0 < ι₀) (m1 : 1/ι₁ + 1 ≤ ϑ₁*U) (m0 : 1/ι₀ + 1 ≤ ϑ₀*(2^j₀*U : ℕ)) (j : ℕ) : 1/(qT U j₀ ϑ₁ ϑ₀ j : ℝ) ≤ tier j₀ ι₁ ι₀ j := by
  have h2 := qT_ge h1 h0 m1 m0 j
  unfold tier at h2 ⊢
  split_ifs at h2 ⊢
  · exact (one_div_le_one_div_of_le (one_div_pos.2 i1) h2).trans_eq (one_div_one_div _)
  · exact (one_div_le_one_div_of_le (one_div_pos.2 i0) h2).trans_eq (one_div_one_div _)
end q

variable {u b T I σ H U mJ j₀ Te T₀ : ℕ} {X₀ X₁ k₁ k₂ ϑ₀ ϑ₁ ι₀ ι₁ p₀ pe : ℝ}

/-- **`S4Num` from inequalities between the constants.** -/
theorem s4_ok (hU : 0 < U) (k0 : 0 ≤ k₁) (k12 : k₁ ≤ k₂) (t0 : 0 ≤ ϑ₀) (t01 : ϑ₀ ≤ ϑ₁) (t1 : ϑ₁ ≤ 1) (i0 : 0 < ι₀) (i01 : ι₀ ≤ ι₁) (m1 : 1/ι₁ + 1 ≤ ϑ₁*U) (m0 : 1/ι₀ + 1 ≤ ϑ₀*(2^j₀*U : ℕ)) (p0 : 0 ≤ p₀) (pp : p₀ ≤ pe)
    (hj : 6*(2^j₀*U) < T-σ-1) (bT : b ≤ T-σ) (X6 : 6*(2:ℕ)*X₁*b + 1 ≤ ((20*u*b + 2*(T-σ) : ℕ) : ℝ)) (x1 : 1 ≤ X₀) (x2 : X₀ < X₁)
    (ge : k₁*(1 + Real.log (6*(2:ℕ)) / Real.log (X₁/X₀))*(1 + 6*ϑ₁)*(8/3 + 2*ι₁) + (208 : ℕ)*pe + p₀ ≤ 1) (gl : k₂*(1 + Real.log (6*(2:ℕ)) / Real.log (X₁/X₀))*(1 + 6*ϑ₀)*(8/3 + 2*ι₀) + (208 : ℕ)*p₀ + p₀ ≤ 1) :
    S4Num u b T I σ U (qT U j₀ ϑ₁ ϑ₀) (tier (j₀+4) k₁ k₂) (tier j₀ pe p₀) X₀ X₁ k₂ ϑ₀ ϑ₁ ι₀ (Real.log (6*(2:ℕ)) / Real.log (X₁/X₀)) (k₂*(1 + 6*ϑ₁)*(5/2)*(1 + Real.log (6*(2:ℕ)) / Real.log (X₁/X₀))) (k₂*(1 + 6*ϑ₀)*(5/2)) (k₂*(1 + 6*ϑ₀)*(8/3 + 2*ι₀)) p₀ pe := by
  have t10 := t0.trans t01
  have i1 := i0.trans_le i01
  have io : ∀ j, 1/(qT U j₀ ϑ₁ ϑ₀ j : ℝ) ≤ tier j₀ ι₁ ι₀ j := one_div_qT t10 t0 i1 i0 m1 m0
  have io1 : ∀ j, 1/(qT U j₀ ϑ₁ ϑ₀ j : ℝ) ≤ ι₁ := fun j => (io j).trans (by unfold tier; split_ifs; exacts [le_rfl, i01])
  have kf2 : ∀ j, tier (j₀+4) k₁ k₂ j ≤ k₂ := fun j => by unfold tier; split_ifs; exacts [k12, le_rfl]
  have ffe : ∀ j, tier j₀ pe p₀ j ≤ pe := fun j => by unfold tier; split_ifs; exacts [le_rfl, pp]
  have pd : ∀ {j}, j < j₀ → 2*(2^j*U) ≤ 2^j₀*U := fun {j} h => by have := pwm (U := U) (Nat.succ_le_of_lt h); rw [pow_succ] at this; linarith
  refine ⟨rfl, rfl, rfl, rfl, k0.trans k12, t0, t10, i0.le, hU, fun j => ⟨⟨by unfold tier; split_ifs; exacts [k0, k0.trans k12], kf2 j⟩, ⟨?_, qT_U t0 t01 t1 j⟩, qT_le1 t0 t01 j, by unfold tier; split_ifs; exacts [p0.trans pp, p0], ffe j⟩, fun j h => ?_, bT, X6, x1, x2, fun d hd _ => ?_⟩
  · have h1 : (0:ℝ) < tier j₀ (1/ι₁) (1/ι₀) j := by unfold tier; split_ifs <;> positivity
    exact_mod_cast h1.trans_le (qT_ge t10 t0 m1 m0 j)
  · have h1 : j₀ ≤ j := not_lt.1 fun h1 => by have := pd h1; omega
    refine ⟨(qT_le t10 t0 j).trans_eq (by rw [tier_ge h1]), (io j).trans_eq (tier_ge h1), (tier_ge h1).le⟩
  · by_cases h : I-2-d ≤ 6*(2^j₀*U)
    · -- short lengths: coarse constants, factor `k₁`
      refine ⟨k₁, ϑ₁, ι₁, pe, ⟨k0, t10, i1.le, p0.trans pp⟩, fun j _ h2 => ⟨⟨(tier_lt ?_).le, qT_le1 t0 t01 j⟩, io1 j, ffe j⟩, ge⟩
      by_contra h3
      have h4 := pwm (U := U) (not_lt.1 h3)
      have h5 : 2^(j₀+4)*U = 16*(2^j₀*U) := by rw [pow_add]; ring
      have h6 : 1 < 2^j₀*U := by
        have h7 := mul_le_mul_of_nonneg_right (t01.trans t1) (Nat.cast_nonneg (α := ℝ) (2^j₀*U))
        have h8 : (1:ℝ) < ((2^j₀*U : ℕ) : ℝ) := by linarith [one_div_pos.2 i0]
        exact_mod_cast h8
      rcases h2 with h2 | h2 <;> omega
    · refine ⟨k₂, ϑ₀, ι₀, p₀, ⟨k0.trans k12, t0, i0.le, p0⟩, fun j h1 _ => ?_, gl⟩
      have h2 : j₀ ≤ j := not_lt.1 fun h2 => by have := pd h2; omega
      exact ⟨⟨kf2 j, (qT_le t10 t0 j).trans_eq (by rw [tier_ge h2])⟩, (io j).trans_eq (tier_ge h2), (tier_ge h2).le⟩

/-- `LowNum` for the two tiers. -/
theorem low_ok (hI : I + 2*σ = H) (hσ : σ ≤ T) (hU : 0 < U) (t0 : 0 ≤ ϑ₀) (t01 : ϑ₀ ≤ ϑ₁) (t1 : ϑ₁ ≤ 1) (m1 : (4:ℝ) + 1 ≤ ϑ₁*U) (m0 : (4:ℝ) + 1 ≤ ϑ₀*(2^j₀*U : ℕ)) (hm : 1 ≤ mJ) (x1 : 1 ≤ X₀) (x2 : X₀ < X₁) (hT : 2*(T-σ : ℕ) + (b:ℝ) ≤ X₀*b) (hUb : (U:ℝ) ≤ X₀*b) (top : I ≤ 2^(mJ-1)*U) :
    LowNum u b T I σ H U 2 mJ (qT U j₀ ϑ₁ ϑ₀) X₀ X₁ :=
  ⟨hI, hσ, one_le_two, hU, fun j => ⟨by
    have h := qT_ge (t0.trans t01) t0 m1 m0 j
    rw [show tier j₀ 4 4 j = 4 by unfold tier; split_ifs <;> rfl] at h
    exact_mod_cast h, qT_U t0 t01 t1 j⟩, hm, x1, x2, hT, hUb, top.trans (pwm (Nat.sub_le _ _))⟩

/-- Loss of the supply. -/
def los4 (ϑ ι ε l l₂ : ℝ) : ℝ := 3/2*ι + 12*ϑ + l + 3/4*l₂ + 5/3*ε

theorem los4_num {k ϑ ι ε l l₂ w : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 3/8) (t0 : 0 ≤ ϑ) (i0 : 0 ≤ ι) (i1 : 4*ι ≤ 1) (e0 : 0 ≤ ε) (l0 : 0 ≤ l) (l20 : 0 ≤ l₂) (w1 : w ≤ 1) :
    k*(1 + 6*ϑ)*(8/3 + 2*ι)*w - los4 ϑ ι ε l l₂ ≤ (k*(w - l) - ε)*(1 - 6*ϑ)*(2/3 + 2*(-ι)) + (2*k*(w - l - l₂) - ε)*(1 - 6*ϑ) := by
  have e1 : (k*(w - l) - ε)*(1 - 6*ϑ)*(2/3 + 2*(-ι)) + (2*k*(w - l - l₂) - ε)*(1 - 6*ϑ) = k*(1 + 6*ϑ)*(8/3 + 2*ι)*w - k*(4*ι + 32*ϑ)*w - (1 - 6*ϑ)*(k*l*(8/3 - 2*ι) + 2*(k*l₂) + ε*(5/3 - 2*ι)) := by ring
  have a1 : k*(4*ι + 32*ϑ)*w ≤ 3/8*(4*ι + 32*ϑ) := by
    have h : 0 ≤ k*(4*ι + 32*ϑ) := by positivity
    exact (mul_le_of_le_one_right h w1).trans (mul_le_mul_of_nonneg_right k1 (by positivity))
  have b1 : k*l ≤ 3/8*l := mul_le_mul_of_nonneg_right k1 l0
  have b2 : k*l₂ ≤ 3/8*l₂ := mul_le_mul_of_nonneg_right k1 l20
  have c1 : k*l*(8/3 - 2*ι) ≤ k*l*(8/3) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg k0 l0)
  have c2 : ε*(5/3 - 2*ι) ≤ ε*(5/3) := mul_le_mul_of_nonneg_left (by linarith) e0
  have s0 : 0 ≤ k*l*(8/3 - 2*ι) + 2*(k*l₂) + ε*(5/3 - 2*ι) := add_nonneg (add_nonneg (mul_nonneg (mul_nonneg k0 l0) (by linarith)) (by positivity)) (mul_nonneg e0 (by linarith))
  have a2 : (1 - 6*ϑ)*(k*l*(8/3 - 2*ι) + 2*(k*l₂) + ε*(5/3 - 2*ι)) ≤ k*l*(8/3 - 2*ι) + 2*(k*l₂) + ε*(5/3 - 2*ι) := mul_le_of_le_one_left s0 (by linarith)
  rw [e1]; unfold los4; linarith

/-- **`Sup4Num` for the two tiers.** -/
theorem sup4_ok (hU : 0 < U) (k0 : 0 ≤ k₁) (k12 : k₁ ≤ k₂) (k2 : k₂ ≤ 3/8) (t0 : 0 ≤ ϑ₀) (t01 : ϑ₀ ≤ ϑ₁) (t1 : 16*ϑ₁ ≤ 1) (i0 : 0 < ι₀) (i01 : ι₀ ≤ ι₁) (i1 : 4*ι₁ ≤ 1) (m1 : 1/ι₁ + 1 ≤ ϑ₁*U) (m0 : 1/ι₀ + 1 ≤ ϑ₀*(2^j₀*U : ℕ)) (x1 : 1 ≤ X₀) (x2 : X₀ < X₁)
    (Te2 : Te ≤ 2*T) (hT : 2*σ + 4*(2*(qT U j₀ ϑ₁ ϑ₀ 0 + 1)) ≤ T₀) (hT' : 96*(2^j₀*U) + 2*σ + 2 ≤ T₀) (top : I ≤ 2^(mJ-1)*U) :
    Sup4Num U σ T I mJ Te T₀ (qT U j₀ ϑ₁ ϑ₀) (tier (j₀+4) k₁ k₂) X₀ X₁ (k₂*(1 + 6*ϑ₀)*(8/3 + 2*ι₀))
      (1 - 8/3*k₁ + los4 ϑ₁ ι₁ (4/U) (Real.log (X₀+1) / Real.log (X₁/X₀)) (Real.log 2 / Real.log (X₁/X₀))) (los4 ϑ₀ ι₀ (4/(2^j₀*U : ℕ)) (Real.log (X₀+1) / Real.log (X₁/X₀)) (Real.log 2 / Real.log (X₁/X₀))) := by
  have t10 := t0.trans t01
  have i10 := i0.trans_le i01
  have U0 : (0:ℝ) < U := by exact_mod_cast hU
  have U1 : (0:ℝ) < (2^j₀*U : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.two_pow_pos j₀) hU
  have lg : 0 < Real.log (X₁/X₀) := Real.log_pos ((one_lt_div (by linarith)).2 x2)
  have l0 : 0 ≤ Real.log (X₀+1) / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by linarith)) lg.le
  have l2 : 0 ≤ Real.log 2 / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg one_le_two) lg.le
  have io := one_div_qT t10 t0 i10 i0 m1 m0
  have kp {ϑ ι ε : ℝ} (h1 : 0 ≤ ϑ) (h2 : 0 ≤ ι) (h3 : 0 ≤ ε) : 0 ≤ los4 ϑ ι ε (Real.log (X₀+1) / Real.log (X₁/X₀)) (Real.log 2 / Real.log (X₁/X₀)) := by unfold los4; positivity
  refine ⟨Te2, hT, top, by linarith [kp t10 i10.le (by positivity : 0 ≤ 4/(U:ℝ))], kp t0 i0.le (by positivity), ?_, ?_⟩
  · refine ⟨k₁, ϑ₁, ι₁, 4/U, ⟨k0, t10, t1, i1⟩, fun j _ => ⟨⟨by unfold tier; split_ifs; exacts [le_rfl, k12], qT_le1 t0 t01 j, ?_⟩, (io j).trans (by unfold tier; split_ifs; exacts [le_rfl, i01])⟩, ?_⟩
    · exact div_le_div_of_nonneg_left (by norm_num) U0 (by exact_mod_cast Nat.le_mul_of_pos_left U (Nat.two_pow_pos j))
    · rw [pathB_len]
      have h := los4_num (w := 1) (ε := 4/(U:ℝ)) k0 (k12.trans k2) t10 i10.le i1 (by positivity) l0 l2 le_rfl
      have h1 : 8/3*k₁ ≤ k₁*(1 + 6*ϑ₁)*(8/3 + 2*ι₁)*1 := by
        have h2 : 0 ≤ k₁*(2*ι₁ + 16*ϑ₁ + 12*(ϑ₁*ι₁)) := by positivity
        linarith
      linarith
  · refine ⟨k₂, ϑ₀, ι₀, 4/(2^j₀*U : ℕ), ⟨k0.trans k12, t0, by linarith, by linarith⟩, fun j _ h => ?_, fun w _ w1 => ?_⟩
    · have h1 : j₀+4 ≤ j := not_lt.1 fun h1 => by
        have h2 := pwm (U := U) (show j ≤ j₀+3 by omega)
        have h3 : 2^(j₀+3)*U = 8*(2^j₀*U) := by rw [pow_add]; ring
        omega
      have h2 : j₀ ≤ j := by omega
      refine ⟨⟨(tier_ge h1).ge, (qT_le t10 t0 j).trans_eq (by rw [tier_ge h2]), ?_⟩, (io j).trans_eq (tier_ge h2)⟩
      exact div_le_div_of_nonneg_left (by norm_num) U1 (by exact_mod_cast pwm h2)
    · rw [pathB_len]
      exact los4_num (k0.trans k12) k2 t0 i0.le (by linarith) (by positivity) l0 l2 w1

end LargeTrees.LongChains
