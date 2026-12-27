import LargeTrees.LongChains.Constants.ScaleFunctions

/-!
# Class 4: windows of the scales

`swT`: window length `⌊δ·2^j U₁⌋` with two tiers of `δ`, `nwT`: number of windows. **`win4_ok`**: the windows are long and many enough and the errors per window are small against the scale (hypotheses `sw1`, `sw2`, `wide`, `err`, `errl` of `SideNum` and `s1`, `s2`, `er1`, `er2` of `side_of4h`).
-/

noncomputable section
namespace LargeTrees.LongChains

def swT (U₁ j₁ : ℕ) (δe δl : ℝ) (j : ℕ) : ℕ := ⌊tier j₁ δe δl j * ((2^j*U₁ : ℕ) : ℝ)⌋₊
def nwT (j₁ Ne Nl j : ℕ) : ℕ := if j < j₁ then Ne else Nl

/-- Error of a window. -/
def eeT (U σ X yc j₀ : ℕ) (εe εD : ℝ) (j : ℕ) : ℝ := (if j < j₀ then εe else εD)*(2^j*U : ℕ) + (5:ℕ)*(5 + if X ≤ 3*(2*(2^j*U)) + σ + 1 then yc else 0 : ℕ)

theorem win4_ok {U U₁ σ s₁ X yc j₀ j₁ Ne Nl : ℕ} {δe δl εe εD ηe ηl : ℝ} (eU : U = 2*U₁) (hU : 0 < U₁) (hj : j₀ ≤ j₁) (hσ : σ ≤ s₁*U) (dl : 0 < δl) (dle : δl ≤ δe) (ele : εD ≤ εe) (hl : 0 < ηl) (hle : ηl ≤ ηe)
    (d1 : 2 ≤ δe*U₁) (d2 : 2 ≤ δl*(2^j₁*U₁ : ℕ)) (n1 : 2*(26 + 4*s₁) < Ne*δe) (n2 : 2*(26 + 4*s₁) < Nl*δl)
    (a1 : 8*Ne*εe ≤ ηe) (a2 : 200*Ne ≤ ηe*U₁) (a3 : 480*Ne*yc ≤ ηe*((X:ℝ) - σ - 1)) (b1 : 8*Nl*εD ≤ ηl) (b2 : 120*Nl*(1 + yc) ≤ ηl*(2^j₁*U₁ : ℕ)) :
    (∀ j, 0 < swT U₁ j₁ δe δl j ∧ (swT U₁ j₁ δe δl j : ℝ) ≤ δe*(2^j*U₁ : ℕ)) ∧ (∀ j, j₁ ≤ j → (swT U₁ j₁ δe δl j : ℝ) ≤ δl*(2^j*U₁ : ℕ)) ∧ (∀ j, 6*(2*(2^j*U)) + 2*σ + 2 < nwT j₁ Ne Nl j * swT U₁ j₁ δe δl j) ∧
      (∀ j, nwT j₁ Ne Nl j*(eeT U σ X yc j₀ εe εD j + eeT U σ X yc j₀ εe εD j) ≤ ηe*(2^j*U₁ : ℕ)) ∧ ∀ j, j₁ ≤ j → nwT j₁ Ne Nl j*(eeT U σ X yc j₀ εe εD j + eeT U σ X yc j₀ εe εD j) ≤ ηl*(2^j*U₁ : ℕ) := by
  have P1 : ∀ j, (U₁:ℝ) ≤ ((2^j*U₁ : ℕ) : ℝ) := fun j => by exact_mod_cast Nat.le_mul_of_pos_left U₁ (Nat.two_pow_pos j)
  have P2 : ∀ j, j₁ ≤ j → ((2^j₁*U₁ : ℕ) : ℝ) ≤ ((2^j*U₁ : ℕ) : ℝ) := fun j h => by exact_mod_cast pwm h
  have U0 : (1:ℝ) ≤ U₁ := by exact_mod_cast hU
  have de : 0 < δe := dl.trans_le dle
  have dt : ∀ j, 2 ≤ tier j₁ δe δl j * ((2^j*U₁ : ℕ) : ℝ) := fun j => by
    unfold tier; split_ifs with h
    · exact d1.trans (mul_le_mul_of_nonneg_left (P1 j) de.le)
    · exact d2.trans (mul_le_mul_of_nonneg_left (P2 j (not_lt.1 h)) dl.le)
  have fl : ∀ j, (swT U₁ j₁ δe δl j : ℝ) ≤ tier j₁ δe δl j * ((2^j*U₁ : ℕ) : ℝ) := fun j => Nat.floor_le (by linarith only [dt j])
  have fg : ∀ j, tier j₁ δe δl j * ((2^j*U₁ : ℕ) : ℝ) ≤ 2*(swT U₁ j₁ δe δl j : ℝ) := fun j => by
    have h : tier j₁ δe δl j * ((2^j*U₁ : ℕ) : ℝ) < swT U₁ j₁ δe δl j + 1 := Nat.lt_floor_add_one _
    linarith only [h, dt j]
  have Ne0 : (0:ℝ) ≤ Ne := Nat.cast_nonneg _
  have Nl0 : (0:ℝ) ≤ Nl := Nat.cast_nonneg _
  have y0 : (0:ℝ) ≤ yc := Nat.cast_nonneg _
  have pU : ∀ j, ((2^j*U : ℕ) : ℝ) = 2*((2^j*U₁ : ℕ) : ℝ) := fun j => by rw [eU]; push_cast; ring
  -- early scales
  have early : ∀ j, j < j₁ → (Ne:ℝ)*(eeT U σ X yc j₀ εe εD j + eeT U σ X yc j₀ εe εD j) ≤ ηe*(2^j*U₁ : ℕ) := fun j _ => by
    have h1 : (if j < j₀ then εe else εD) ≤ εe := by split_ifs; exacts [le_rfl, ele]
    have h2 : (if j < j₀ then εe else εD)*((2^j*U : ℕ) : ℝ) ≤ εe*(2*((2^j*U₁ : ℕ) : ℝ)) := by rw [← pU]; exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    have h3 : (Ne:ℝ)*(10*(5 + if X ≤ 3*(2*(2^j*U)) + σ + 1 then yc else 0 : ℕ)) ≤ ηe*((2^j*U₁ : ℕ) : ℝ)/2 := by
      have h4 := mul_le_mul_of_nonneg_left (P1 j) (hl.le.trans hle)
      split_ifs with h
      · have h5 : (X:ℝ) - σ - 1 ≤ 12*((2^j*U₁ : ℕ) : ℝ) := by
          have h6 : (X:ℝ) ≤ ((3*(2*(2^j*U)) + σ + 1 : ℕ) : ℝ) := Nat.cast_le.2 h
          have h7 := pU j
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h7] at h6; push_cast at h6 ⊢; linarith only [h6]
        have h8 := mul_le_mul_of_nonneg_left h5 (hl.le.trans hle)
        push_cast at h4 h8 a2 ⊢; linarith only [h4, h8, a2, a3]
      · push_cast at h4 a2 ⊢; linarith only [h4, a2]
    have h4 := mul_le_mul_of_nonneg_left h2 Ne0
    have h5 := mul_le_mul_of_nonneg_right a1 (Nat.cast_nonneg (α := ℝ) (2^j*U₁))
    unfold eeT; rw [Nat.cast_ofNat]; linarith only [h3, h4, h5]
  have late : ∀ j, j₁ ≤ j → (Nl:ℝ)*(eeT U σ X yc j₀ εe εD j + eeT U σ X yc j₀ εe εD j) ≤ ηl*(2^j*U₁ : ℕ) := fun j hj' => by
    have h1 : (if j < j₀ then εe else εD) = εD := if_neg (by omega)
    have h3 : ((5 + if X ≤ 3*(2*(2^j*U)) + σ + 1 then yc else 0 : ℕ) : ℝ) ≤ 5 + yc := by split_ifs <;> push_cast <;> linarith only [y0]
    have h4 := mul_le_mul_of_nonneg_left h3 Nl0
    have h5 := mul_le_mul_of_nonneg_right b1 (Nat.cast_nonneg (α := ℝ) (2^j*U₁))
    have h6 := mul_le_mul_of_nonneg_left (P2 j hj') hl.le
    have h7 := mul_nonneg Nl0 y0
    unfold eeT; rw [h1, pU, Nat.cast_ofNat]; linarith only [h4, h5, h6, h7, b2]
  refine ⟨fun j => ⟨?_, (fl j).trans (mul_le_mul_of_nonneg_right (by unfold tier; split_ifs; exacts [le_rfl, dle]) (Nat.cast_nonneg _))⟩, fun j h => (fl j).trans_eq (by rw [tier_ge h]), fun j => ?_, fun j => ?_, fun j h => ?_⟩
  · have h : (0:ℝ) < swT U₁ j₁ δe δl j := by linarith only [fg j, dt j]
    exact_mod_cast h
  · have h1 : 2*(26 + 4*(s₁:ℝ)) < nwT j₁ Ne Nl j * tier j₁ δe δl j := by unfold nwT tier; split_ifs; exacts [n1, n2]
    have h2 := mul_le_mul_of_nonneg_left (fg j) (Nat.cast_nonneg (α := ℝ) (nwT j₁ Ne Nl j))
    have Pp : (0:ℝ) < ((2^j*U₁ : ℕ) : ℝ) := by linarith only [P1 j, U0]
    have h3 := mul_lt_mul_of_pos_right h1 Pp
    have h4 : (σ:ℝ) ≤ 2*s₁*((2^j*U₁ : ℕ) : ℝ) := by
      have h5 : (σ:ℝ) ≤ s₁*(2*U₁) := by rw [eU] at hσ; exact_mod_cast hσ
      linarith only [h5, mul_le_mul_of_nonneg_left (P1 j) (Nat.cast_nonneg (α := ℝ) s₁)]
    have h6 : ((6*(2*(2^j*U)) + 2*σ + 2 : ℕ) : ℝ) < ((nwT j₁ Ne Nl j * swT U₁ j₁ δe δl j : ℕ) : ℝ) := by
      have h7 := pU j
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul 6, Nat.cast_mul 2 (2^j*U), h7, Nat.cast_mul (nwT j₁ Ne Nl j)]
      push_cast at h2 h3 h4 ⊢
      have h8 := P1 j
      push_cast at h8
      linarith only [h2, h3, h4, h8, U0]
    exact Nat.cast_lt.1 h6
  · by_cases h : j < j₁
    · rw [show nwT j₁ Ne Nl j = Ne from if_pos h]; exact early j h
    · rw [show nwT j₁ Ne Nl j = Nl from if_neg h]
      exact (late j (not_lt.1 h)).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
  · rw [show nwT j₁ Ne Nl j = Nl from if_neg (not_lt.2 h)]; exact late j h

end LargeTrees.LongChains
