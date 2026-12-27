import LargeTrees.LongChains.Boundary.ForkBundleWeights
import LargeTrees.LongChains.Class4.FamilyNumbers
import LargeTrees.LongChains.Constants.FirstConstants
import LargeTrees.LongChains.Labelling.FromTree

/-!
# Class 3: scales, windows and families for the chosen constants

Constants of `Pre4` (with `ρ₂`) and `Mid4` (with `ρ₂/10¹²`). Coarse loss `ρ₁ = 10⁻²⁰`, `r₁ = 10⁻⁸`, slopes up to `1200`; the load factor changes at the scale `j₀+14`.
**`Mid4.big3`**: size of the late scales; **`scal3`**: fields of `StageNum` on the scales; **`low3`** (`LowNum`), **`sup3`** (`SupNum`), **`wins3`** (windows of `SideNum`), **`fams3`** (`FamNum`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- Blocks, load factors, corrections and windows of the scales. -/
def Q3 (U j₀ : ℕ) (ρ₂ : ℝ) : ℕ → ℕ := qT U j₀ (1/10^23) (ρ₂/1000)
def k3 (j₀ : ℕ) (ρ₂ : ℝ) : ℕ → ℝ := tier (j₀+14) (kb3 (1/10^20)) (kb3 ρ₂)
def f3 (j₀ : ℕ) (ρ₂ : ℝ) : ℕ → ℝ := tier j₀ (1/10^28) (ρ₂/10^9)
def s3 (U j₀ : ℕ) (ρ₂ : ℝ) : ℕ → ℕ := qT U (j₀+14) (1/10^20) (ρ₂/100)

variable {kB U₀ U₁ u m r W yc n Nl Nb T₁ j₀ U : ℕ} {ρ c₁ β ρ₁ ρ₂ X₀ X₁ εD : ℝ}

theorem Mid4.big3 (Q : Mid4 u r W yc n Nl Nb T₁ j₀ β (ρ₂/10^12) εD) (r0 : 0 < ρ₂) (r2 : ρ₂ ≤ 1/10^66) (hU : 1 ≤ U) :
    1/(ρ₂/10^11) + 1 ≤ ρ₂/1000*(2^j₀*U : ℕ) ∧ 2401 ≤ ρ₂/1000*(2^j₀*U : ℕ) ∧ 4/((2^j₀*U : ℕ) : ℝ) ≤ ρ₂/10^9 := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ((2^j₀*U : ℕ) : ℝ) := ⟨_, rfl⟩
  have w1 : (2:ℝ)^j₀ ≤ w := by rw [hw]; exact_mod_cast Nat.le_mul_of_pos_right _ hU
  have w0 : 0 < w := lt_of_lt_of_le (by positivity) w1
  have h1 := Q.j2.trans (mul_le_mul_of_nonneg_left w1 (sq_nonneg (ρ₂/10^12)))
  have h1' : 2*10^30 ≤ ρ₂^2*w := by
    have e : (ρ₂/10^12)^2*w = ρ₂^2*w/10^24 := by ring
    rw [e, le_div_iff₀ (by norm_num)] at h1; linarith only [h1]
  have h2 : 1/(ρ₂/10^11) ≤ ρ₂/1000*w - 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [h1', r2]
  have h3 : 10^70 ≤ 1/(ρ₂/10^11) := by rw [le_div_iff₀ (by positivity)]; linarith only [r2]
  rw [← hw]
  refine ⟨by linarith only [h2], by linarith only [h2, h3], ?_⟩
  rw [div_le_iff₀ w0]; linarith only [h2, h3]

theorem Mid4.fine (Q : Mid4 u r W yc n Nl Nb T₁ j₀ β (ρ₂/10^12) εD) (r2 : ρ₂ ≤ 1/10^66) :
    10^40 ≤ (Nl:ℝ) ∧ 6*10^15 ≤ Nl*ρ₂ ∧ εD ≤ 1/10^46 ∧ 10^25 ≤ n := by
  have h := Q.nl
  have h1 : 6*10^15 ≤ Nl*ρ₂ := by linarith only [h]
  have N0 : (0:ℝ) ≤ Nl := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left r2 N0
  have h3 : (10:ℝ)^40 ≤ Nl := by linarith only [h1, h2]
  have h4 := mul_le_mul_of_nonneg_right h3 Q.e0.le
  refine ⟨h3, h1, by linarith only [Q.e2, h4, r2, Q.e0], ?_⟩
  have h5 : (10^25 : ℕ) ≤ Nl := by
    have : ((10^25 : ℕ) : ℝ) ≤ Nl := by push_cast; linarith only [h3]
    exact_mod_cast this
  exact h5.trans Q.N1

section
variable (P : Pre4 kB U₀ U₁ u m ρ c₁ β ρ₁ ρ₂ X₀ X₁) (Q : Mid4 u r W yc n Nl Nb T₁ j₀ β (ρ₂/10^12) εD) (eU : U = 2*U₁) (U1 : (10:ℝ)^60 ≤ U₁)
include P Q eU U1

omit Q in
theorem q3_num : 0 < U ∧ (U:ℝ) = 2*U₁ ∧ 1/(1/10^31) + 1 ≤ (1/10^23)*(U:ℝ) ∧ (2401:ℝ) ≤ (1/10^23)*U ∧ 4/(U:ℝ) ≤ (1/10^20)/10^9 ∧ ρ₂/1000 ≤ 1/10^23 := by
  have UR : (U:ℝ) = 2*U₁ := by rw [eU]; push_cast; ring
  have U0 : (0:ℝ) < U := by rw [UR]; linarith only [U1]
  refine ⟨by exact_mod_cast U0, UR, by rw [UR]; norm_num; linarith only [U1], by rw [UR]; linarith only [U1], by rw [div_le_iff₀ U0, UR]; linarith only [U1], by linarith only [P.r21]⟩

theorem Q3_le (j : ℕ) : Q3 U j₀ ρ₂ j ≤ 2^j*U ∧ (Q3 U j₀ ρ₂ j : ℝ) ≤ 1/10^23*((2^j*U : ℕ):ℝ) ∧ 1/(Q3 U j₀ ρ₂ j : ℝ) ≤ tier j₀ (1/10^31) (ρ₂/10^11) j ∧ 2400 ≤ Q3 U j₀ ρ₂ j ∧ (j₀ ≤ j → (Q3 U j₀ ρ₂ j : ℝ) ≤ ρ₂/1000*((2^j*U : ℕ):ℝ)) := by
  have r0 := P.r20
  obtain ⟨u0, -, u1, u2, -, u4⟩ := q3_num P eU U1
  obtain ⟨b1, b2, -⟩ := Q.big3 (U := U) r0 P.r21 u0
  have t0 : 0 ≤ ρ₂/1000 := by positivity
  refine ⟨qT_U t0 u4 (by norm_num) j, qT_le1 t0 u4 j, one_div_qT (by norm_num) t0 (by norm_num) (by positivity) u1 b1 j, ?_, fun h => (qT_le (by norm_num) t0 j).trans_eq (by rw [tier_ge h])⟩
  have h := qT_ge (U := U) (j₀ := j₀) (ϑ₁ := 1/10^23) (ϑ₀ := ρ₂/1000) (M₁ := 2400) (M₀ := 2400) (by norm_num) t0 (by linarith only [u2]) (by linarith only [b2]) j
  rw [show tier j₀ 2400 2400 j = 2400 by unfold tier; split_ifs <;> rfl] at h
  have h2 : ((2400:ℕ):ℝ) ≤ Q3 U j₀ ρ₂ j := by rw [Nat.cast_ofNat]; exact h
  exact Nat.cast_le.1 h2

omit Q in
omit eU in
omit U1 in
theorem k3_bd (j : ℕ) : 0 ≤ k3 j₀ ρ₂ j ∧ k3 j₀ ρ₂ j ≤ kb3 ρ₂ ∧ kb3 (1/10^20) ≤ k3 j₀ ρ₂ j := by
  have h1 := kb3_bd (ρ := 1/10^20) (by norm_num) (by norm_num)
  have h2 := kb3_mono (ρ := ρ₂) (ρ' := 1/10^20) (by linarith only [P.r21])
  unfold k3 tier; split_ifs
  exacts [⟨h1.1, h2, le_rfl⟩, ⟨h1.1.trans h2, le_rfl, h2⟩]

omit eU in
omit U1 in
omit Q in
theorem f3_bd (j : ℕ) : 0 ≤ f3 j₀ ρ₂ j ∧ f3 j₀ ρ₂ j ≤ 1/10^28 ∧ ρ₂/10^9 ≤ f3 j₀ ρ₂ j := by
  have r0 := P.r20
  have h : ρ₂/10^9 ≤ 1/10^28 := by linarith only [P.r21]
  unfold f3 tier; split_ifs
  exacts [⟨by norm_num, le_rfl, h⟩, ⟨by positivity, h, le_rfl⟩]

omit Q in
omit eU in
omit U1 in
/-- The logarithms of the profile. -/
theorem ln3 : (0 ≤ Real.log (6*(1200:ℕ)) / Real.log (X₁/X₀) ∧ Real.log (6*(1200:ℕ)) / Real.log (X₁/X₀) ≤ ρ₂/1000) ∧ 0 ≤ Real.log (X₀+1) / Real.log (X₁/X₀) ∧ Real.log (X₀+1) / Real.log (X₁/X₀) ≤ ρ₂/1000 := by
  have X1 : 10^30 ≤ X₀ := by linarith only [P.x1, P.m1]
  exact ⟨P.ln _ (by norm_num) (by push_cast; linarith only [X1]), P.ln (X₀+1) (by linarith only [X1]) le_rfl⟩

/-- **Fields of `StageNum` on the scales.** -/
theorem scal3 {b T I : ℕ} (hj : 1800*(2^j₀*U) < T-U₁-1) :
    (∀ j, (0 ≤ k3 j₀ ρ₂ j ∧ k3 j₀ ρ₂ j ≤ kb3 ρ₂) ∧ (0 < Q3 U j₀ ρ₂ j ∧ Q3 U j₀ ρ₂ j ≤ 2^j*U) ∧ (Q3 U j₀ ρ₂ j : ℝ) ≤ 1/10^23*((2^j*U : ℕ) : ℝ) ∧ 0 ≤ f3 j₀ ρ₂ j ∧ f3 j₀ ρ₂ j ≤ 1/10^28) ∧
    (∀ j, T-U₁-1 ≤ 3*(1200*(2^j*U)) → (Q3 U j₀ ρ₂ j : ℝ) ≤ ρ₂/1000*((2^j*U : ℕ) : ℝ) ∧ 1/(Q3 U j₀ ρ₂ j : ℝ) ≤ ρ₂/10^11 ∧ f3 j₀ ρ₂ j ≤ ρ₂/10^9) ∧
    ∀ d < I, 20*(u*b) ≤ d → ∃ y ϑ ι f : ℝ, (0 ≤ y ∧ 0 ≤ ϑ ∧ 0 ≤ ι ∧ 0 ≤ f) ∧ (∀ j, Rch U 1200 j (I-2-d) (I-d) → (k3 j₀ ρ₂ j ≤ y ∧ (Q3 U j₀ ρ₂ j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) ∧ 1/(Q3 U j₀ ρ₂ j : ℝ) ≤ ι ∧ f3 j₀ ρ₂ j ≤ f) ∧
      y*(1 + Real.log (6*(1200:ℕ)) / Real.log (X₁/X₀))*(1 + 6*ϑ)*(fkb 1000).bun.len ι + (52*1200 : ℕ)*f + ρ₂/10^9 ≤ 1 := by
  have r0 := P.r20
  have r2 := P.r21
  have hQ := Q3_le P Q eU U1
  have hk := k3_bd (j₀ := j₀) P
  have hf := f3_bd (j₀ := j₀) P
  obtain ⟨u0, -⟩ := q3_num P eU U1
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := ln3 P
  have io1 : ∀ j, 1/(Q3 U j₀ ρ₂ j : ℝ) ≤ 1/10^31 := fun j => (hQ j).2.2.1.trans (by unfold tier; split_ifs; exacts [le_rfl, by linarith only [r2]])
  have pd : ∀ {j}, j < j₀ → 2*(2^j*U) ≤ 2^j₀*U := fun {j} h => by have := pwm (U := U) (Nat.succ_le_of_lt h); rw [pow_succ] at this; linarith only [this]
  refine ⟨fun j => ⟨⟨(hk j).1, (hk j).2.1⟩, ⟨by have := (hQ j).2.2.2.1; omega, (hQ j).1⟩, (hQ j).2.1, (hf j).1, (hf j).2.1⟩, fun j h => ?_, fun d hd _ => ?_⟩
  · have h1 : j₀ ≤ j := not_lt.1 fun h1 => by have := pd h1; omega
    exact ⟨(hQ j).2.2.2.2 h1, (hQ j).2.2.1.trans_eq (tier_ge h1), (tier_ge h1).le⟩
  · by_cases h : I-2-d ≤ 7200*(2^j₀*U)
    · refine ⟨kb3 (1/10^20), (1/10^20)/1000, 1/10^31, 1/10^28, ⟨(kb3_bd (by norm_num) (by norm_num)).1, by norm_num, by norm_num, by norm_num⟩, fun j hr => ⟨⟨(tier_lt ?_).le, (hQ j).2.1.trans_eq (by norm_num)⟩, io1 j, (hf j).2.1⟩, ?_⟩
      · by_contra h3
        obtain ⟨-, h2⟩ := hr
        have h4 := pwm (U := U) (not_lt.1 h3)
        have h5 : 2^(j₀+14)*U = 16384*(2^j₀*U) := by rw [pow_add]; ring
        have h6 : 0 < 2^j₀*U := Nat.mul_pos (Nat.two_pow_pos _) u0
        rcases h2 with h2 | h2 <;> omega
      · exact (tier3 (ρ := 1/10^20) (l := 0) (ε := 0) (by norm_num) (by norm_num) a0 (by linarith only [a1, r2]) le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [r2])).1
    · refine ⟨kb3 ρ₂, ρ₂/1000, ρ₂/10^11, ρ₂/10^9, ⟨(hk 0).1.trans (hk 0).2.1, by positivity, by positivity, by positivity⟩, fun j hr => ?_, ?_⟩
      · have h2 : j₀ ≤ j := not_lt.1 fun h2 => by have := pd h2; have := hr.1; omega
        exact ⟨⟨(hk j).2.1, (hQ j).2.2.2.2 h2⟩, (hQ j).2.2.1.trans_eq (tier_ge h2), (tier_ge h2).le⟩
      · exact (tier3 (ρ := ρ₂) (l := 0) (ε := 0) r0 (by linarith only [r2]) a0 a1 le_rfl (by positivity) le_rfl (by positivity) (by positivity) le_rfl (by linarith only [r0]) (by linarith only [r0])).1

theorem low3 {b T I H mJ : ℕ} (t2 : 2*b ≤ T) (t3 : T ≤ 3*b) (hI : I + 2*U₁ = H) (B1 : U ≤ b) (hm : 1 ≤ mJ) (top : I ≤ 2^(mJ-1)*U) : LowNum u b T I U₁ H U 1200 mJ (Q3 U j₀ ρ₂) X₀ X₁ := by
  have X1 : 10^30 ≤ X₀ := by linarith only [P.x1, P.m1]
  obtain ⟨u0, -⟩ := q3_num P eU U1
  have hQ := Q3_le P Q eU U1
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_right X1 b0
  refine ⟨hI, by omega, by norm_num, u0, fun j => ⟨(hQ j).2.2.2.1, (hQ j).1⟩, hm, by linarith only [X1], P.x2, ?_, ?_, top.trans (pwm (Nat.sub_le _ _))⟩
  · have h1 : 2*((T-U₁ : ℕ):ℝ) ≤ 6*b := by exact_mod_cast (by omega : 2*(T-U₁) ≤ 6*b)
    linarith only [h1, h2, b0]
  · have h1 : (U:ℝ) ≤ b := by exact_mod_cast B1
    linarith only [h1, h2, b0]

/-- **`SupNum`.** -/
theorem sup3 {T mJ T₀ : ℕ} (hT : 58982400*(2^j₀*U) + 2*U₁ + 2 + 4800*(U+1) ≤ T₀) :
    SupNum (fkb 1000).bun U 1200 U₁ T mJ T T₀ (Q3 U j₀ ρ₂) (k3 j₀ ρ₂) X₀ X₁ (kb3 ρ₂*(1 + 6*(ρ₂/1000))*(fkb 1000).bun.len (ρ₂/10^11)) (ρ₂/50) (1/10^20) := by
  have r0 := P.r20
  have r2 := P.r21
  have hQ := Q3_le P Q eU U1
  have hk := k3_bd (j₀ := j₀) P
  obtain ⟨u0, -, -, -, u4, -⟩ := q3_num P eU U1
  obtain ⟨-, -, b3⟩ := Q.big3 (U := U) r0 r2 u0
  obtain ⟨-, b0, b1⟩ := ln3 P
  have U0 : (0:ℝ) < U := by exact_mod_cast u0
  have V0 : (0:ℝ) < (2^j₀*U : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.two_pow_pos j₀) u0
  refine ⟨by omega, by have := (hQ 0).1; rw [pow_zero, one_mul] at this; omega, ?_, ?_⟩
  · refine ⟨kb3 (1/10^20), (1/10^20)/1000, 1/10^31, 4/U, ⟨(kb3_bd (by norm_num) (by norm_num)).1, by norm_num, by norm_num, by norm_num⟩, fun j _ => ⟨⟨(hk j).2.2, (hQ j).2.1.trans_eq (by norm_num), ?_⟩, (hQ j).2.2.1.trans (by unfold tier; split_ifs; exacts [le_rfl, by linarith only [r2]])⟩, ?_⟩
    · exact div_le_div_of_nonneg_left (by norm_num) U0 (by exact_mod_cast Nat.le_mul_of_pos_left U (Nat.two_pow_pos j))
    · obtain ⟨-, -, h1, h2⟩ := tier3 (ρ := 1/10^20) (la := 0) (l := Real.log (X₀+1) / Real.log (X₁/X₀)) (ε := 4/(U:ℝ)) (ι := 1/10^31) (f := 0) (p₀ := 0) (by norm_num) (by norm_num) le_rfl (by norm_num) b0 (by linarith only [b1, r2]) (by positivity) u4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 := h2 1 le_rfl
      linarith only [h1, h3]
  · refine ⟨kb3 ρ₂, ρ₂/1000, ρ₂/10^11, 4/(2^j₀*U : ℕ), ⟨(hk 0).1.trans (hk 0).2.1, by positivity, by push_cast; linarith only [r2], by push_cast; linarith only [r2]⟩, fun j _ h => ?_, fun w _ w1 => ?_⟩
    · have h1 : j₀+14 ≤ j := not_lt.1 fun h1 => by
        have h2 := pwm (U := U) (show j ≤ j₀+13 by omega)
        have h3 : 2^(j₀+13)*U = 8192*(2^j₀*U) := by rw [pow_add]; ring
        omega
      have h2 : j₀ ≤ j := by omega
      exact ⟨⟨(tier_ge h1).ge, (hQ j).2.2.2.2 h2, div_le_div_of_nonneg_left (by norm_num) V0 (by exact_mod_cast pwm h2)⟩, (hQ j).2.2.1.trans_eq (tier_ge h2)⟩
    · exact (tier3 (ρ := ρ₂) (la := 0) (f := 0) (p₀ := 0) r0 (by linarith only [r2]) le_rfl (by positivity) b0 b1 (by positivity) b3 (by positivity) le_rfl (by positivity) (by positivity)).2.2.2 w w1

/-- **Windows of the scales** (`sw1`, `sw2`, `wide`, `err`, `errl` of `SideNum`), for at most `10⁷` requests per row. -/
theorem wins3 {X qB : ℕ} (hq : qB ≤ 10^7) (hX : 10^60*((yc:ℝ)+1) + U₁ + 1 ≤ X) :
    (∀ j, 0 < s3 U j₀ ρ₂ j ∧ (s3 U j₀ ρ₂ j : ℝ) ≤ 1/10^20*(2^j*U : ℕ)) ∧ (∀ j, j₀+14 ≤ j → (s3 U j₀ ρ₂ j : ℝ) ≤ ρ₂/100*(2^j*U : ℕ)) ∧ (∀ j, 6*(1200*(2^j*U)) + 2*U₁ + 2 < nwT (j₀+14) (10^25) Nl j * s3 U j₀ ρ₂ j) ∧
      (∀ j, nwT (j₀+14) (10^25) Nl j*((if j < j₀ then 1/10^46 else εD)*(2^j*U : ℕ) + qB*(3 + if X ≤ 3*(1200*(2^j*U)) + U₁ + 1 then yc else 0 : ℕ)) ≤ 1/10^20*(2^j*U : ℕ)) ∧
      ∀ j, j₀+14 ≤ j → nwT (j₀+14) (10^25) Nl j*((if j < j₀ then 1/10^46 else εD)*(2^j*U : ℕ) + qB*(3 + if X ≤ 3*(1200*(2^j*U)) + U₁ + 1 then yc else 0 : ℕ)) ≤ ρ₂/100*(2^j*U : ℕ) := by
  have r0 := P.r20
  have r2 := P.r21
  obtain ⟨u0, UR, -⟩ := q3_num P eU U1
  obtain ⟨N1, N2, ε1, -⟩ := Q.fine r2
  obtain ⟨-, b2, -⟩ := Q.big3 (U := U) r0 r2 u0
  have e0 := Q.e0
  have t0 : 0 ≤ ρ₂/100 := by positivity
  have t1 : ρ₂/100 ≤ 1/10^20 := by linarith only [r2]
  have y0 : (0:ℝ) ≤ yc := Nat.cast_nonneg _
  have qR : (qB:ℝ) ≤ 10^7 := by exact_mod_cast hq
  have q0 : (0:ℝ) ≤ qB := Nat.cast_nonneg _
  have U60 : 2*10^60 ≤ (U:ℝ) := by rw [UR]; linarith only [U1]
  have P1 : ∀ j, (U:ℝ) ≤ ((2^j*U : ℕ) : ℝ) := fun j => by exact_mod_cast Nat.le_mul_of_pos_left U (Nat.two_pow_pos j)
  have P2 : ∀ j, j₀+14 ≤ j → ((2^j₀*U : ℕ) : ℝ) ≤ ((2^j*U : ℕ) : ℝ) := fun j h => by exact_mod_cast pwm (by omega : j₀ ≤ j)
  have w1 : (2:ℝ)^j₀ ≤ ((2^j₀*U : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right _ u0
  have d0 : 2 ≤ ρ₂/100*((2^(j₀+14)*U : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (P2 (j₀+14) le_rfl) t0
    linarith only [h, b2]
  have hf := qT_half (U := U) (j₀ := j₀+14) (ϑ₁ := 1/10^20) (by norm_num) t0 (by linarith only [U60]) d0
  have dt : ∀ j, 2 ≤ tier (j₀+14) (1/10^20) (ρ₂/100) j * ((2^j*U : ℕ) : ℝ) := fun j => by
    unfold tier; split_ifs with h
    · linarith only [mul_le_mul_of_nonneg_left (P1 j) (by norm_num : (0:ℝ) ≤ 1/10^20), U60]
    · exact d0.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast pwm (not_lt.1 h)) t0)
  have early : ∀ j, (10^25:ℝ)*((if j < j₀ then 1/10^46 else εD)*(2^j*U : ℕ) + qB*(3 + if X ≤ 3*(1200*(2^j*U)) + U₁ + 1 then yc else 0 : ℕ)) ≤ 1/10^20*(2^j*U : ℕ) := fun j => by
    have h1 : (if j < j₀ then (1/10^46 : ℝ) else εD) ≤ 1/10^46 := by split_ifs; exacts [le_rfl, ε1]
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (2^j*U))
    have h3 : ((3 + if X ≤ 3*(1200*(2^j*U)) + U₁ + 1 then yc else 0 : ℕ) : ℝ) ≤ 1/10^55*((2^j*U : ℕ) : ℝ) := by
      split_ifs with h
      · have h6 : (X:ℝ) ≤ 3600*((2^j*U : ℕ) : ℝ) + U₁ + 1 := by
          have := Nat.cast_le (α := ℝ).2 h; push_cast at this ⊢; linarith only [this]
        push_cast at h6 ⊢; linarith only [h6, hX, y0]
      · push_cast; have := P1 j; push_cast at this; linarith only [this, U60]
    have h4 := mul_le_mul qR h3 (Nat.cast_nonneg _) (by norm_num)
    linarith only [h2, h4, (Nat.cast_nonneg _ : (0:ℝ) ≤ ((2^j*U : ℕ) : ℝ))]
  have late : ∀ j, j₀+14 ≤ j → (Nl:ℝ)*((if j < j₀ then 1/10^46 else εD)*(2^j*U : ℕ) + qB*(3 + if X ≤ 3*(1200*(2^j*U)) + U₁ + 1 then yc else 0 : ℕ)) ≤ ρ₂/100*(2^j*U : ℕ) := fun j hj => by
    have h1 : (if j < j₀ then (1/10^46 : ℝ) else εD) = εD := if_neg (by omega)
    have h3 : ((3 + if X ≤ 3*(1200*(2^j*U)) + U₁ + 1 then yc else 0 : ℕ) : ℝ) ≤ 3 + yc := by split_ifs <;> push_cast <;> linarith only [y0]
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul qR h3 (Nat.cast_nonneg _) (by norm_num)) (Nat.cast_nonneg (α := ℝ) Nl)
    have h5 := mul_le_mul_of_nonneg_right Q.e2 (Nat.cast_nonneg (α := ℝ) (2^j*U))
    have h6 := Q.j3.trans (mul_le_mul_of_nonneg_left (w1.trans (P2 j hj)) (by positivity : 0 ≤ ρ₂/10^12/100))
    have h7 := mul_nonneg (Nat.cast_nonneg (α := ℝ) Nl) y0
    have h8 : 0 ≤ ρ₂*((2^j*U : ℕ) : ℝ) := by positivity
    rw [h1]; linarith only [h4, h5, h6, h7, h8]
  refine ⟨fun j => ⟨?_, (qT_le1 t0 t1 j)⟩, fun j h => (qT_le (by norm_num) t0 j).trans_eq (by rw [tier_ge h]), fun j => ?_, fun j => ?_, fun j h => ?_⟩
  · have h : (0:ℝ) < s3 U j₀ ρ₂ j := by unfold s3; linarith only [hf j, dt j]
    exact_mod_cast h
  · have h1 : 14500 ≤ nwT (j₀+14) (10^25) Nl j * tier (j₀+14) (1/10^20) (ρ₂/100) j := by
      unfold nwT tier; split_ifs
      · norm_num
      · linarith only [N2]
    have h2 := mul_le_mul_of_nonneg_left (hf j) (Nat.cast_nonneg (α := ℝ) (nwT (j₀+14) (10^25) Nl j))
    have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (2^j*U))
    have h4 := P1 j
    have h6 : ((6*(1200*(2^j*U)) + 2*U₁ + 2 : ℕ) : ℝ) < ((nwT (j₀+14) (10^25) Nl j * s3 U j₀ ρ₂ j : ℕ) : ℝ) := by
      have e : ((6*(1200*(2^j*U)) + 2*U₁ + 2 : ℕ) : ℝ) = 7200*((2^j*U : ℕ) : ℝ) + U + 2 := by rw [UR]; push_cast; ring
      rw [e, Nat.cast_mul (nwT (j₀+14) (10^25) Nl j)]; unfold s3
      linarith only [h2, h3, h4, U60]
    exact Nat.cast_lt.1 h6
  · by_cases h : j < j₀+14
    · rw [show nwT (j₀+14) (10^25) Nl j = 10^25 from if_pos h, Nat.cast_pow, Nat.cast_ofNat]; exact early j
    · rw [show nwT (j₀+14) (10^25) Nl j = Nl from if_neg h]
      exact (late j (not_lt.1 h)).trans (mul_le_mul_of_nonneg_right t1 (Nat.cast_nonneg _))
  · rw [show nwT (j₀+14) (10^25) Nl j = Nl from if_neg (not_lt.2 h)]; exact late j h

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St}

omit [DecidableEq J₀] [DecidableEq St] in
/-- **`FamNum`.** -/
theorem fams3 {b I q L mJ : ℕ} {c : ℝ} {P₀ P₁ : Law (Fin (20*(u*b)))} (m0 : ∀ x, P₀.mass x ≤ 1/b) (m1 : ∀ x, P₁.mass x ≤ 1/b)
    (hinj : ∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → (Z.D ρ).ed e = some ((i, σ), (j, τ)) → (Z.D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')))
    (cr : 10^7 ≤ r) (cc : 2*10^23 ≤ c) (cc0 : 2 ≤ c*(ρ₂/1000)) (cR : (Fintype.card R : ℝ) ≤ r*b) (cu : 160*u ≤ r) (cS : 10*(2*2^L)^Fintype.card St ≤ c) (cQ : Fintype.card J₀ + (Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV q L) + (Fintype.card (SL q L) + 1)))) ≤ r) :
    FamNum Z (fkb 1000).bun (10^25) (10^7) n r u b I U₁ q L U 1200 mJ j₀ 1 Nb (nwT (j₀+14) (10^25) Nl) (Q3 U j₀ ρ₂) (k3 j₀ ρ₂) (f3 j₀ ρ₂) (2*10^23) (1/10^28) c (ρ₂/10^9) P₀ P₁ := by
  have r0 := P.r20
  have r2 := P.r21
  obtain ⟨u0, UR, u1, u2, -, u4⟩ := q3_num P eU U1
  obtain ⟨-, b2, -⟩ := Q.big3 (U := U) r0 r2 u0
  obtain ⟨-, -, -, n1⟩ := Q.fine r2
  have hf := qT_half (U := U) (j₀ := j₀) (ϑ₁ := 1/10^23) (ϑ₀ := ρ₂/1000) (by norm_num) (by positivity) (by linarith only [u2]) (by linarith only [b2])
  have c00 : 0 ≤ c := le_trans (by norm_num) cc
  have hk : ∀ j, 2*k3 j₀ ρ₂ j ≤ ((10^7 : ℕ) : ℝ) := fun j => by
    have h1 := (k3_bd (j₀ := j₀) P j).2.1.trans (kb3_bd r0.le (by linarith only [r2])).2
    push_cast; linarith only [h1]
  refine ⟨by norm_num, n1, cr, cc, by linarith only [r2], by norm_num, by norm_num, m0, m1, hinj, cR, cu, cS, cQ, fun j _ => hk j, fun j => (hk j).trans (Nat.cast_le.2 cr), by omega, by norm_num, b3_card, fun j hj => ?_, fun j => ?_, fun j hj => (tier_lt hj).ge, fun j => (f3_bd P j).2.2, fun j hj => ?_, fun j => ?_, Q.N2⟩
  · have h1 := hf j
    rw [tier_lt hj] at h1
    unfold Q3; linarith only [h1]
  · have h1 := (mul_le_mul_of_nonneg_right (show ρ₂/1000 ≤ tier j₀ (1/10^23) (ρ₂/1000) j by unfold tier; split_ifs; exacts [u4, le_rfl]) (Nat.cast_nonneg (α := ℝ) (2^j*U))).trans (hf j)
    have h2 := mul_le_mul_of_nonneg_left h1 c00
    have h3 := mul_le_mul_of_nonneg_right cc0 (Nat.cast_nonneg (α := ℝ) (2^j*U))
    unfold Q3; linarith only [h2, h3]
  · rw [show nwT (j₀+14) (10^25) Nl j = 10^25 from if_pos (by omega)]
  · unfold nwT; split_ifs; exacts [n1, Q.N1]

end
end LargeTrees.LongChains
