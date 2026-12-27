import LargeTrees.LongChains.Class4.Windows
import LargeTrees.LongChains.Labelling.Joined

/-!
# Class 4: `SideNum` from windows, counts and tolerances

**`side_ok4`**: takes the results of `win4_ok` (`w`), `bwin_ok` (`bw`) and `cnt_ok` (`ct`), `Te = T`, and the tolerances of the repairs.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset

theorem side_ok4 {u b T H σ U U₁ n Nb sb mJ j₀ X yc U₀ T₁ T₀ m nW W nF G₀ nT nI nS kB Ne Nl r : ℕ} {εe εD εB δe δl ηe ηl κe κl Ee E₀ C₁ r₀ r₁ ρ c₁ qh ε : ℝ}
    (eU : U = 2*U₁) (σ0 : 0 < σ) (σT : 2*σ + 2 ≤ T) (Tu : 3*T ≤ 2*(u*b)) (Uσ : U ≤ 2*σ + 1) (de0 : 0 ≤ δe) (dl0 : 0 ≤ δl) (he0 : 0 ≤ ηe) (hl0 : 0 ≤ ηl) (ke0 : 0 ≤ κe) (kl0 : 0 ≤ κl) (E0 : 0 ≤ E₀) (Ee0 : 0 ≤ Ee) (C0 : 0 ≤ C₁) (εe0 : 0 ≤ εe) (εD0 : 0 ≤ εD) (εB0 : 0 ≤ εB)
    (w : (∀ j, 0 < swT U₁ (j₀+4) δe δl j ∧ (swT U₁ (j₀+4) δe δl j : ℝ) ≤ δe*(2^j*U₁ : ℕ)) ∧ (∀ j, j₀+4 ≤ j → (swT U₁ (j₀+4) δe δl j : ℝ) ≤ δl*(2^j*U₁ : ℕ)) ∧ (∀ j, 6*(2*(2^j*U)) + 2*σ + 2 < nwT (j₀+4) Ne Nl j * swT U₁ (j₀+4) δe δl j) ∧
      (∀ j, nwT (j₀+4) Ne Nl j*(eeT U σ X yc j₀ εe εB j + eeT U σ X yc j₀ εe εB j) ≤ ηe*(2^j*U₁ : ℕ)) ∧ ∀ j, j₀+4 ≤ j → nwT (j₀+4) Ne Nl j*(eeT U σ X yc j₀ εe εB j + eeT U σ X yc j₀ εe εB j) ≤ ηl*(2^j*U₁ : ℕ))
    (bw : (0 < sb ∧ (sb : ℝ) ≤ δe*T ∧ (sb : ℝ) ≤ δl*T) ∧ H < Nb*sb ∧ Nb*(εD*b + r*(3 + yc : ℕ)) ≤ ηe*T ∧ Nb*(εD*b + r*(3 + yc : ℕ)) ≤ ηl*T)
    (z0 : 96*(2^j₀*U) + 2*σ + 2 ≤ T₀) (z1 : 3*T₀ + 6 ≤ 2*T) (hU₀ : U₀ ≤ 2*σ + 1) (hT₁ : T₁ ≤ T)
    (a1 : 2*(κe + 3*(2*δe + ηe)) ≤ r₁^2/240) (a2 : 2*Ee + 7 ≤ r₁^2/240*(2*σ)) (a3 : (2*yc : ℝ) ≤ r₁^2/240*X) (b1 : 2*(κl + 3*(2*δl + ηl)) ≤ r₀^2/240) (b2 : 2*(E₀ + C₁) + 3 + 2*yc ≤ r₀^2/240*T)
    (m1 : (T + 1 : ℝ) + (κl + 3*(2*δl + ηl))*H + (E₀ + C₁) ≤ m) (nU1 : n*((εD*b + (3 + yc : ℕ)) + ∑ j : Fin mJ, ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ)))*W + nF ≤ nW) (nT1 : G₀ + 2*m + nW ≤ nT)
    (ct : (((2*(kB+1)+3)*((2*(kB+1)+3)*(3*nT)) + (3*(3*(3*nT+1) + nS) + 2*(kB+1+1)*((kB+1+1)*(3*nT+1))) : ℕ) : ℝ) < c₁*H ∧ 2*(qh*H) + ε*H + 2*(nW : ℕ) ≤ 2*nI + ρ*H/3 ∧ (6*nI : ℝ) + ε*H ≤ 6*(qh*H) + ρ*H/3 ∧ (7*nI : ℝ) + ε*H ≤ 7*(qh*H) + ρ*H/3 ∧
      ((3*(3*nT+1) + nS : ℕ) : ℝ) ≤ ρ*H/3 ∧ (((kB+1)*(3*nT) + 1 + (4*H/5 - 16*(u*b)) : ℕ) : ℝ) ≤ ρ*H/3 ∧ 3*(ρ*H/3) ≤ ρ*H) :
    SideNum u b T H σ U 2 n Nb sb mJ j₀ (j₀+4) 5 r X yc U₀ T₁ T T₀ m nW W nF G₀ nT nI nS kB (nwT (j₀+4) Ne Nl) (swT U₁ (j₀+4) δe δl) εe εD εB δe δl ηe ηl κe κl Ee E₀ C₁ r₀ r₁ ρ c₁ qh ε (ρ*H/3) := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := w
  have P2 : ∀ j, ((2^j*U₁ : ℕ) : ℝ) ≤ ((2^j*U : ℕ) : ℝ) := fun j => by rw [eU]; exact Nat.cast_le.2 (Nat.mul_le_mul_left _ (by omega))
  have e0 : ∀ j, 0 ≤ eeT U σ X yc j₀ εe εB j := fun j => by unfold eeT; exact add_nonneg (mul_nonneg (by split_ifs <;> assumption) (Nat.cast_nonneg _)) (by positivity)
  have e3 : ∀ j, (if j < j₀ then εe else εB)*(2^j*U : ℕ) + (5:ℕ)*(3 + if X ≤ 3*(2*(2^j*U)) + σ + 1 then yc else 0 : ℕ) ≤ eeT U σ X yc j₀ εe εB j := fun j =>
    add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.add_le_add_right (by norm_num) _)) (Nat.cast_nonneg _)) _
  have dbl : ∀ j, (nwT (j₀+4) Ne Nl j : ℝ)*((if j < j₀ then εe else εB)*(2^j*U : ℕ) + (5:ℕ)*(3 + if X ≤ 3*(2*(2^j*U)) + σ + 1 then yc else 0 : ℕ)) ≤ nwT (j₀+4) Ne Nl j*(eeT U σ X yc j₀ εe εB j + eeT U σ X yc j₀ εe εB j) := fun j => mul_le_mul_of_nonneg_left (by linarith only [e0 j, e3 j]) (Nat.cast_nonneg _)
  exact
  { σT := σT, Tu := Tu, Uσ := Uσ, δe0 := de0, δl0 := dl0, ηe0 := he0, ηl0 := hl0, κe0 := ke0, κl0 := kl0, E0 := E0, Ee0 := Ee0, σ0 := by omega, C0 := C0, εe0 := εe0, εD0 := εD0
    sw1 := fun j => ⟨(w1 j).1, (w1 j).2.trans (mul_le_mul_of_nonneg_left (P2 j) de0)⟩
    sw2 := fun j h => (w2 j h).trans (mul_le_mul_of_nonneg_left (P2 j) dl0)
    sb1 := bw.1
    wide := fun j _ => w3 j
    wideb := bw.2.1
    err := fun j _ => ((dbl j).trans (w4 j)).trans (mul_le_mul_of_nonneg_left (P2 j) he0)
    errl := fun j _ h => ((dbl j).trans (w5 j h)).trans (mul_le_mul_of_nonneg_left (P2 j) hl0)
    errb := bw.2.2
    zero := fun j h => by
      have h2 := pwm (U := U) (show j ≤ j₀+3 by omega)
      have h3 : 2^(j₀+3)*U = 8*(2^j₀*U) := by rw [pow_add]; ring
      omega
    T0 := z1, Te1 := by omega, U0 := hU₀, T1 := hT₁, m1 := m1, a1 := a1, a2 := a2, a3 := a3, b1 := b1, b2 := b2, nU1 := nU1, nT1 := nT1
    big := ct.1, n1 := ct.2.1, n2 := ct.2.2.1, n3 := ct.2.2.2.1, n4 := ct.2.2.2.2.1, n5 := ct.2.2.2.2.2.1, he := ct.2.2.2.2.2.2 }

end LargeTrees.LongChains
