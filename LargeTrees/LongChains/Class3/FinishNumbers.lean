import LargeTrees.LongChains.Class3.Scales
import LargeTrees.LongChains.Class4.FinishNumbers
import LargeTrees.LongChains.Class4.Losses
import LargeTrees.LongChains.Finish.Counts

/-!
# Class 3: the finish for the chosen constants

**`sid3`**: `SideNum` from `Pre4`, `Mid4` (with `ρ₂/10¹²`) and large `b`; slopes up to `1200`, at most `10⁷` requests per bundle, `r₁ = 10⁻⁸`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset

/-- **`SideNum` for the chosen constants.** The tree gives `m'`, `G₀`, `nS`, `nI`; `B1`-`B6` hold for large `b`. -/
theorem sid3 {kB U₀ U₁ u m : ℕ} {ρ c₁ β ρ₁ ρ₂ X₀ X₁ s : ℝ} (P : Pre4 kB U₀ U₁ u m ρ c₁ β ρ₁ ρ₂ X₀ X₁) (s0 : 0 < s) (s1 : s ≤ 1) (sr : ρ₂ ≤ (β*s)^2/10^66) {r W yc n Nl Nb T₁ j₀ : ℕ} {εD : ℝ} (Q : Mid4 u r W yc n Nl Nb T₁ j₀ β (ρ₂/10^12) εD) {Wb nF : ℕ} {εB : ℝ} (QB : Mid4 u r Wb yc n Nl Nb T₁ j₀ β (ρ₂/10^12) εB) {U X b T H mJ T₀ m' G₀ nS nI cE qB Uo : ℕ} {c κl' εq : ℝ}
    (eU : U = 2*U₁) (U1 : (10:ℝ)^60 ≤ U₁) (hUo : Uo ≤ U₁) (hq : qB ≤ 10^7) (hX : 10^60*((yc:ℝ)+1) + U₁ + 1 ≤ X)
    (t2 : 2*b ≤ T) (t3 : T ≤ 3*b) (hH : 20*u*b + 2*T = H) (hJ : 2^mJ*U ≤ 4*H)
    (z0 : 58982400*(2^j₀*U) + 2*U₁ + 2 ≤ T₀) (B2 : 3*T₀ + 6 ≤ 2*T) (B3 : 40*u ≤ ρ₂/48*b) (B4 : Nb*(r*((3 + yc : ℕ):ℝ)) ≤ ρ₂/200*b) (B5 : 2*((40*(u:ℝ)+4)*(20*u) + 2*(r*c)^2) + 3 + 2*yc ≤ 1/10^64*(β*s)^2*b)
    (B6 : W*(n*(((3 + yc + 2^j₀*U : ℕ):ℝ)*(mJ+1)) + 1) ≤ β/20*H)
    (k0 : 0 ≤ κl') (k1 : κl' ≤ ρ₂) (hE : (cE:ℝ) ≤ 20*u*b) (hε : εq ≤ ρ/12)
    (g1 : β/5*H ≤ m') (g2 : m' ≤ β/4*H) (g3 : G₀ ≤ 2*β*H) (g4 : nS ≤ β/10*H) (g5 : nF ≤ β/10*H) (i1 : 1/10^28*s*H ≤ nI + ρ*H/24) (i2 : (nI:ℝ) ≤ 1/10^28*s*H + ρ*H/48) :
    ∃ nW nT : ℕ, SideNum u b T H U₁ U 1200 n Nb ⌊ρ₂/100*T⌋₊ mJ j₀ (j₀+14) qB r X yc Uo T₁ T T₀ m' nW W nF G₀ nT nI nS kB (nwT (j₀+14) (10^25) Nl) (s3 U j₀ ρ₂) (1/10^46) εD εB (1/10^20) (ρ₂/100) (1/10^20) (ρ₂/100) (1/10^20) κl'
      ((4*(1200*(Q3 U j₀ ρ₂ 0 + 1)) : ℕ) : ℝ) ((40*u+4)*cE/b) (2*(r*c)^2) (1/(4*10^30)*(β*s)) (1/10^8) ρ c₁ (1/10^28*s) εq (ρ*H/3) := by
  have r0 := P.r20
  have r2 := P.r21
  have β0 := P.β0
  have r22 := P.r22
  have hU1 : 1 ≤ U₁ := le_trans (by omega) P.U01
  have UR : (U:ℝ) = 2*U₁ := by rw [eU]; push_cast; ring
  have y0 : (0:ℝ) ≤ yc := Nat.cast_nonneg _
  have b0 : 0 < b := by omega
  have bR : (0:ℝ) < b := by exact_mod_cast b0
  have t2R : 2*(b:ℝ) ≤ T := by exact_mod_cast t2
  have s2 : (β*s)^2*b ≤ b := mul_le_of_le_one_left bR.le (pow_le_one₀ (by positivity) (mul_le_one₀ P.β1 s0.le s1))
  have s3 := mul_le_mul_of_nonneg_left t2R (sq_nonneg (β*s))
  have t3R : (T:ℝ) ≤ 3*b := by exact_mod_cast t3
  have HR : 20*(u:ℝ)*b + 2*T = H := by exact_mod_cast hH
  have ub0 : (0:ℝ) ≤ 20*(u:ℝ)*b := by positivity
  have H0 : (0:ℝ) < H := by rw [← HR]; linarith only [t2R, bR, ub0]
  have uβ : 3*(b:ℝ) ≤ β/20*H := by
    have h1 := mul_le_mul_of_nonneg_right P.u2 bR.le
    have h2 := mul_nonneg β0.le (by linarith only [t2R, bR] : (0:ℝ) ≤ T)
    have e : β/20*H = β*u*b + β*T/10 := by rw [← HR]; ring
    rw [e]; linarith only [h1, h2]
  have βH : 0 < β*H := mul_pos β0 H0
  obtain ⟨S, hS'⟩ : ∃ S : ℝ, S = n*((εD*b + (3 + yc : ℕ)) + ∑ j : Fin mJ, ((if j.1 < j₀ then (1/10^46 : ℝ) else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ))) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by
    have d0 := Q.e0.le
    rw [hS']
    refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (sum_nonneg fun j _ => add_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    split_ifs; exacts [by norm_num, d0]
  obtain ⟨nU, hn⟩ : ∃ nU : ℕ, nU = ⌈S⌉₊ := ⟨_, rfl⟩
  have hnW : (nU*W : ℝ) ≤ β/10*H := by
    have h1 : (nU:ℝ) ≤ S + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one S0).le
    have h2 := sum_sc (j₀ := j₀) (mJ := mJ) (U := U) (yc := yc) (εe := 1/10^46) (by norm_num) Q.e0.le
    have h3 : εD*((2^mJ*U : ℕ):ℝ) ≤ εD*(4*H) := mul_le_mul_of_nonneg_left (by exact_mod_cast hJ) Q.e0.le
    have h4 : ((3 + yc : ℕ):ℝ) ≤ ((3 + yc + 2^j₀*U : ℕ):ℝ) := Nat.cast_le.2 (Nat.le_add_right _ _)
    have h5 : εD*b ≤ εD*H := mul_le_mul_of_nonneg_left (by linarith only [HR, t2R, ub0, bR]) Q.e0.le
    have h6 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h5 h4) (h2.trans (add_le_add_left h3 _))) (Nat.cast_nonneg (α := ℝ) n)
    rw [← hS'] at h6
    have h7 := mul_le_mul_of_nonneg_right (h1.trans (add_le_add_right h6 1)) (Nat.cast_nonneg (α := ℝ) W)
    have h8 := mul_le_mul_of_nonneg_right Q.e4 H0.le
    refine h7.trans ?_
    have e : ((n:ℝ)*(εD*H + ((3 + yc + 2^j₀*U : ℕ):ℝ) + (mJ*((3 + yc + 2^j₀*U : ℕ):ℝ) + εD*(4*H))) + 1)*W = W*(n*(((3 + yc + 2^j₀*U : ℕ):ℝ)*(mJ+1)) + 1) + 5*(n*W*εD*H) := by ring
    rw [e]; linarith only [B6, h8]
  obtain ⟨nW, hW'⟩ : ∃ nW : ℕ, nW = nU*W + nF := ⟨_, rfl⟩
  have hnW' : (nW:ℝ) ≤ β/5*H := by rw [hW']; push_cast; linarith only [hnW, g5]
  obtain ⟨nT, hT⟩ : ∃ nT : ℕ, nT = G₀ + 2*m' + nW := ⟨_, rfl⟩
  have one1 : (1:ℝ) ≤ β/20*H := le_trans (by linarith only [(by exact_mod_cast b0 : (1:ℝ) ≤ b)]) uβ
  have hS : (nT + nS + 1 : ℝ) ≤ 3*β*H := by
    rw [hT]; push_cast; linarith only [hnW', g2, g3, g4, one1, βH]
  have hTρ : 16*(T:ℝ) ≤ ρ*H := by
    have h1 : 900*β ≤ ρ/6 := le_trans (mul_le_mul_of_nonneg_right (by nlinarith only [(by exact_mod_cast P.kB1 : (1:ℝ) ≤ kB)]) β0.le) P.b2
    have h2 := mul_le_mul_of_nonneg_right h1 H0.le
    linarith only [uβ, t3R, h2, βH]
  have ct := cnt_ok (u := u) (b := b) (T := T) (H := H) (nT := nT) (nU := nW) (W := 1) (nI := nI) (nS := nS) (kB := kB) (ρ := ρ) (c₁ := c₁) (qh := 1/10^28*s) (ε := εq) (β := 3*β) (by rw [← mul_assoc]; exact hH) (by exact_mod_cast H0) P.ρ0 (by linarith only [β0]) hS (by linarith only [P.b1]) (by linarith only [P.b2]) hTρ (by rw [Nat.cast_one, mul_one]; linarith only [hnW', βH]) hε i1 i2
  rw [Nat.mul_one] at ct
  have rT := mul_le_mul_of_nonneg_left t2R r0.le
  have rb := mul_pos r0 bR
  have u1R : (1:ℝ) ≤ u := by linarith only [P.u3, P.m1]
  have bw := bwin_ok (T := T) (H := H) (b := b) (Nb := Nb) (qZ := r) (yc := yc) (zs := 0) (δe := 1/10^20) (δl := ρ₂/100) (ηe := 1/10^20) (ηl := ρ₂/100) (εD := εD) (by linarith only [r2]) (by linarith only [r2]) (by linarith only [B3, rT, u1R, rb])
    (by
      have nb0 : (0:ℝ) ≤ Nb*ρ₂ := mul_nonneg (Nat.cast_nonneg _) r0.le
      have h0 : 20*(u:ℝ) + 6 ≤ Nb*(ρ₂/100) := by linarith only [Q.nb, nb0]
      have h1 := mul_le_mul_of_nonneg_right h0 (by linarith only [t2R, bR] : (0:ℝ) ≤ T)
      have h2 := mul_le_mul_of_nonneg_left t2R (Nat.cast_nonneg (α := ℝ) u)
      rw [← HR]; linarith only [h1, h2, t2R, bR])
    (by
      have h1 := mul_le_mul_of_nonneg_right Q.e3 bR.le
      push_cast at B4 ⊢; linarith only [h1, B4, rT, rb])
  have E1 : (40*(u:ℝ)+4)*cE/b ≤ (40*(u:ℝ)+4)*(20*u) := by
    rw [div_le_iff₀ bR]
    have := mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ) ≤ 40*(u:ℝ)+4); linarith only [this]
  have E0 : 0 ≤ (40*(u:ℝ)+4)*cE/b := by positivity
  have C0 : 0 ≤ 2*((r:ℝ)*c)^2 := by positivity
  have uR : 3*T ≤ 2*(u*b) := by
    have h1 : (5:ℝ) ≤ u := by linarith only [P.u3, P.m1]
    have h2 : 5 ≤ u := by exact_mod_cast h1
    have h3 := Nat.mul_le_mul_right b h2; omega
  obtain ⟨w1, w2, w3, w4, w5⟩ := wins3 P QB eU U1 hq hX
  have j1 : T₁ ≤ 2^j₀*U := Q.j1.trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨nW, nT,
  { σT := by omega, Tu := uR, Uσ := by omega, δe0 := by norm_num, δl0 := by positivity, ηe0 := by norm_num, ηl0 := by positivity, κe0 := by norm_num, κl0 := k0, E0 := E0, Ee0 := Nat.cast_nonneg _, σ0 := by omega, C0 := C0, εe0 := by norm_num, εD0 := Q.e0.le
    sw1 := w1, sw2 := w2, sb1 := bw.1, wide := fun j _ => w3 j, wideb := bw.2.1, err := fun j _ => w4 j, errl := fun j _ h => w5 j h, errb := bw.2.2
    zero := fun j h => by
      have h2 := pwm (U := U) (show j ≤ j₀+13 by omega)
      have h3 : 2^(j₀+13)*U = 8192*(2^j₀*U) := by rw [pow_add]; ring
      omega
    T0 := B2, Te1 := by omega, U0 := by omega, T1 := by omega, m1 := ?_, a1 := by norm_num, a2 := ?_, a3 := ?_, b1 := ?_, b2 := ?_
    nU1 := by rw [← hS', hW', hn]; push_cast; exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)) _
    nT1 := by rw [hT]
    big := ct.1, n1 := ct.2.1, n2 := ct.2.2.1, n3 := ct.2.2.2.1, n4 := ct.2.2.2.2.1, n5 := ct.2.2.2.2.2.1, he := ct.2.2.2.2.2.2 }⟩
  · have h1 := mul_le_mul_of_nonneg_right (show κl' + 3*(2*(ρ₂/100) + ρ₂/100) ≤ 3*(β/1000) by linarith only [k1, r22, r0]) H0.le
    have h2 : 1 + ((40*(u:ℝ)+4)*cE/b + 2*(r*c)^2) ≤ β/20*H := by linarith only [E1, B5, s2, y0, uβ, bR, C0, (by positivity : (0:ℝ) ≤ (40*(u:ℝ)+4)*(20*u))]
    linarith only [h1, h2, t3R, uβ, g1, βH]
  · have h1 := (Q3_le P Q eU U1 0).2.1
    rw [pow_zero, one_mul, UR] at h1
    push_cast; linarith only [h1, U1]
  · linarith only [hX, y0, U1]
  · linarith only [k1, sr, r0]
  · linarith only [E1, B5, s3, mul_pos (pow_pos (mul_pos β0 s0) 2) bR]

end LargeTrees.LongChains
