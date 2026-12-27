import LargeTrees.LongChains.Class3.BalanceConditions
import LargeTrees.LongChains.Class3.Scales

/-!
# Class 3: the numbers of the stage for the chosen constants

**`stage3`**: `BaseW`, `Slow` and `StageNum` for the bundle `fkb 1000`, from `gen3` (balance), a second use of `gen3` (centres) and `scal3` (scales).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- Loads of the bundle: labels at most `1 - 10⁻⁷` of the lengths, few centres. -/
theorem b3_loads {ρ ϑ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1/100) (t0 : 0 ≤ ϑ) (t1 : 24*ϑ ≤ ρ) :
    (0 ≤ kb3 ρ*(1 + 6*ϑ)/2*(fkb 1000).bun.lam ∧ kb3 ρ*(1 + 6*ϑ)/2*(fkb 1000).bun.lam ≤ 1 - 1/10^7) := by
  have p := b3_pos
  have k0 := (kb3_bd h0 (by linarith only [h1] : ρ ≤ 1)).1
  refine ⟨mul_nonneg (by positivity) b3_lam0, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left b3_gain (by positivity : 0 ≤ kb3 ρ*(1 + 6*ϑ))
  have h3 : kb3 ρ*(1 + 6*ϑ)*((1 - 1/10^7)*ln3B) = (1 - ρ/4)*((1 + 6*ϑ)*(1 - 1/10^7)) := by
    rw [← kb3_mul]; ring
  have h4 : (1 - ρ/4)*(1 + 6*ϑ) ≤ 1 := by nlinarith only [h0, t0, t1]
  have e : kb3 ρ*(1 + 6*ϑ)/2*(fkb 1000).bun.lam = kb3 ρ*(1 + 6*ϑ)*((fkb 1000).bun.lam/2) := by ring
  rw [e]
  refine (h2.trans_eq h3).trans ?_
  have h5 := mul_le_mul_of_nonneg_right h4 (by norm_num : (0:ℝ) ≤ 1 - 1/10^7)
  linarith only [h5]

theorem b3_cenl {ρ ϑ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1/100) (t0 : 0 ≤ ϑ) (t1 : ϑ ≤ 1/10^6) :
    0 ≤ kb3 ρ*(1 + 6*ϑ)*(fkb 1000).bun.cen ∧ kb3 ρ*(1 + 6*ϑ)*(fkb 1000).bun.cen ≤ 1.0001/3000 := by
  have k0 := (kb3_bd h0 (by linarith only [h1] : ρ ≤ 1)).1
  refine ⟨mul_nonneg (by positivity) b3_cen0, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left b3_cen (by positivity : 0 ≤ kb3 ρ*(1 + 6*ϑ))
  have h3 : kb3 ρ*(1 + 6*ϑ)*(ln3B/3000) = (1 - ρ/4)*((1 + 6*ϑ)/3000) := by rw [← kb3_mul]; ring
  refine (h2.trans_eq h3).trans ?_
  have h4 : (1 - ρ/4)*((1 + 6*ϑ)/3000) ≤ (1 + 6*ϑ)/3000 := mul_le_of_le_one_left (by positivity) (by linarith only [h0])
  linarith only [h4, t1]

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St}

omit [DecidableEq St] in
/-- **`StageNum` for Class 3.** -/
theorem stage3 {kB U₀ U₁ u m : ℕ} {ρ c₁ β ρ₁ ρ₂ X₀ X₁ s : ℝ} (P : Pre4 kB U₀ U₁ u m ρ c₁ β ρ₁ ρ₂ X₀ X₁) (s0 : 0 < s) (s1 : s ≤ 1) (sr : ρ₂ ≤ (β*s)^2/10^66) (sm : 10^30 ≤ (m:ℝ)*s) (sβ : β ≤ s/10^30) {r W yc n Nl Nb T₁ j₀ : ℕ} {εD : ℝ} (Q : Mid4 u r W yc n Nl Nb T₁ j₀ β (ρ₂/10^12) εD) {U b T H I L g : ℕ} {θ a D lam V M : ℝ}
    (eU : U = 2*U₁) (U1 : (10:ℝ)^60 ≤ U₁) (hb : 40*u ≤ ρ₂/48*b) (b0 : 0 < b) (hH : 20*u*b + 2*T = H) (hI : I + 2*U₁ = H) (T3 : 3*T ≤ 2*(u*b)) (T4 : T ≤ 3*b) (bT : b + U₁ ≤ T) (hj : 1800*(2^j₀*U) < T-U₁-1) (hL : L = 108000*1022)
    (t1 : 1/(2*10^14) ≤ θ) (t2 : θ ≤ 1/10^14) (θe : g*θ = 28*L*Fintype.card Z.An) (hM : M = 20*u*b)
    (ha : (Fintype.card Z.An : ℝ) = a*M) (hD : (Fintype.card Z.Ed : ℝ) = D*M) (hlam : (Z.nl : ℝ) = lam*M) (hV : (Fintype.card (Z.V 1) : ℝ) = V*M) (a1 : 2/10^28*s ≤ a + β/100) (a2 : a + ρ₂ ≤ 2/10^28*s)
    (l1 : 1 - 1000*a ≤ lam + 14*L*a) (l2 : lam + 14*L*a + 517*a ≤ 1 - β/2) (d1 : 1 - 1000*a ≤ D + 14*L*a) (d2 : D + 14*L*a + 517.5*a ≤ 1 - β/2) (V3 : V ≤ 2/10^4) :
    BaseW (20*u) (baseW (20*u) X₀ X₁) ∧ Slow (20*u) m θ (baseW (20*u) X₀ X₁) (1/(20*u : ℕ)) (1/(20*u : ℕ)*(Real.log 4 / Real.log (X₁/X₀))) ∧
    ∃ Ae Ce τ e₃ α G κ e K C₀ la ρ₀ ζL v₀ v₁ ε sL sD : ℝ, StageNum Z (fkb 1000).bun u b T H I U₁ m 500 L g U 1200 (Q3 U j₀ ρ₂) (k3 j₀ ρ₂) (f3 j₀ ρ₂) θ (1/(20*u : ℕ)) (1/(20*u : ℕ)*(Real.log 4 / Real.log (X₁/X₀))) X₀ X₁ Ae Ce τ e₃ α G κ e (1/(2*(u*b)+1)) K C₀
      (kb3 ρ₂) (ρ₂/1000) (1/10^23) (ρ₂/10^11) (1/10^28*s) (ρ₂/10^9) (1/10^28) (1/(4*10^30)*(β*s)) (1/10^8) la ρ₀ ζL (kb3 ρ₂*(1 + 6*(ρ₂/1000))*(fkb 1000).bun.len (ρ₂/10^11)) v₀ v₁ ε sL sD := by
  have r0 := P.r20
  have r2 := P.r21
  obtain ⟨⟨la0, la1⟩, -⟩ := ln3 P
  obtain ⟨la, hla⟩ : ∃ la, la = Real.log (6*(1200:ℕ)) / Real.log (X₁/X₀) := ⟨_, rfl⟩
  rw [← hla] at la0 la1
  obtain ⟨-, zD1, zD0, -⟩ := tier3 (ρ := ρ₂) (la := 0) (l := 0) (ε := 0) (ι := ρ₂/10^11) (f := 0) (p₀ := 0) r0 (by linarith only [r2]) le_rfl (by positivity) le_rfl (by positivity) le_rfl (by positivity) (by positivity) le_rfl (by positivity) (by positivity)
  obtain ⟨zL0, zL1⟩ := b3_loads (ρ := ρ₂) (ϑ := ρ₂/1000) r0.le (by linarith only [r2]) (by positivity) (by linarith only [r0])
  -- outside the window the load is as small
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = kb3 ρ₂*(1 + 6*(1/10^23))/2*(fkb 1000).bun.lam*(1 + la) := ⟨_, rfl⟩
  have k0 := (kb3_bd r0.le (by linarith only [r2] : ρ₂ ≤ 1)).1
  have lo1 : lo ≤ 1 - 1/10^7 + 1/10^20 := by
    have h1 : kb3 ρ₂/2*(fkb 1000).bun.lam ≤ 1 - 1/10^7 := by
      have := (b3_loads (ρ := ρ₂) (ϑ := 0) r0.le (by linarith only [r2]) le_rfl (by linarith only [r0])).2
      rw [mul_zero, add_zero, mul_one] at this; exact this
    have h0 : 0 ≤ kb3 ρ₂/2*(fkb 1000).bun.lam := mul_nonneg (by positivity) b3_lam0
    have h2 : (1 + 6*(1/10^23 : ℝ))*(1 + la) ≤ 1 + 1/10^20 := by
      have h3 : la ≤ 1/10^30 := by linarith only [la1, r2]
      nlinarith only [h3, la0]
    have e : lo = kb3 ρ₂/2*(fkb 1000).bun.lam*((1 + 6*(1/10^23 : ℝ))*(1 + la)) := by rw [hlo]; ring
    have h4 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    rw [e]; refine h4.trans ?_; norm_num
  obtain ⟨c0, c1⟩ := b3_cenl (ρ := ρ₂) (ϑ := 1/10^23) r0.le (by linarith only [r2]) (by norm_num) (by norm_num)
  obtain ⟨hw, hs, Ae, Ce, τ, e₃, α, G, κ, e, K, C₀, ρ₀, v₀, v₁, ε, sL, sD, nu⟩ := gen3 (Z := Z) (Nc := 52*1200) (ζL := kb3 ρ₂*(1 + 6*(ρ₂/1000))/2*(fkb 1000).bun.lam) (ζD := kb3 ρ₂*(1 + 6*(ρ₂/1000))*(fkb 1000).bun.len (ρ₂/10^11)) (p₀ := ρ₂/10^9) (pe := 1/10^28) (lo := lo) (r₁ := 1/10^8) (la := la) P s0 s1 sr sm sβ hb b0 hH T3 T4 hL t1 t2 θe hM ha hD hlam hV a1 a2 l1 l2 d1 d2 V3
    la0 la1 (by positivity) (by linarith only [r2]) (by push_cast; linarith only [r0]) (by norm_num) zL0 zL1 (by linarith only [zD0, r0]) zD1 (by linarith only [V3]) (by push_cast; linarith only [lo1])
  -- the centres
  obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nc⟩ := gen3 (Z := Z) (Nc := 0) (ζL := kb3 ρ₂*(1 + 6*(ρ₂/1000))/2*(fkb 1000).bun.lam) (ζD := kb3 ρ₂*(1 + 6*(ρ₂/1000))*(fkb 1000).bun.len (ρ₂/10^11)) (p₀ := 0) (pe := kb3 ρ₂*(1 + 6*(1/10^23))*(fkb 1000).bun.cen + ((52*1200 : ℕ)+1)*(1/10^28)) (lo := 0) (r₁ := 1/10^8) (la := la) P s0 s1 sr sm sβ hb b0 hH T3 T4 hL t1 t2 θe hM ha hD hlam hV a1 a2 l1 l2 d1 d2 V3
    la0 la1 le_rfl (add_nonneg c0 (by positivity)) (by simp; positivity) (by norm_num) zL0 zL1 (by linarith only [zD0, r0]) zD1 (by push_cast; linarith only [V3, c1]) (by push_cast; linarith only [c1])
  obtain ⟨s1, s2, s3'⟩ := scal3 P Q eU U1 (b := b) (I := I) hj
  have u0 := (q3_num P eU U1).1
  have uR : (1:ℝ) ≤ u := by linarith only [P.u3, P.m1]
  have bR : (0:ℝ) < b := by exact_mod_cast b0
  refine ⟨hw, hs, Ae, Ce, τ, e₃, α, G, κ, e, K, C₀, la, ρ₀, kb3 ρ₂*(1 + 6*(ρ₂/1000))/2*(fkb 1000).bun.lam, v₀, v₁, ε, sL, sD,
  { lae := by rw [hla], ρe := nu.ρe, ζLe := rfl, ζDe := rfl, v₀e := nu.v₀e, v₁e := nu.v₁e, εe := nu.εe, sLe := nu.sLe, sDe := nu.sDe, bal := nu.bal, fit := fun ok bal => nu.fit _ ok bal.lbal (bal.nod ok (by exact_mod_cast (zero_lt_one.trans_le uR : (0:ℝ) < u)) b0 (le_trans (by norm_num) t1) (t2.trans (by norm_num)) (by linarith only [nu.X1, nu.X2]) hw hs), p0 := nu.p0, pe0 := nu.pe0, r0 := nu.r0, r1 := nu.r1
    k0 := k0, t0 := by positivity, t1 := by norm_num, i0 := by positivity, A1 := by norm_num, U1 := u0
    all := s1, late := s2, bT := by omega, X6 := ?_, X1 := nu.X1, X2 := nu.X2, H20 := nu.H20, q0 := nu.q0, q1 := nu.q1
    out := by rw [← hlo]; exact nu.out
    o2 := nu.o2, o3 := nu.o3
    gr := fun d hd h => by rw [hla]; exact s3' d hd h
    ce := by have := nc.ce; linarith only [this] }⟩
  have h1 := mul_le_mul_of_nonneg_right P.u1 bR.le
  have h2 := mul_le_mul_of_nonneg_right r2 (by positivity : 0 ≤ 20*(u:ℝ)*b)
  have h3 : (I:ℝ) + 2*U₁ = H := by exact_mod_cast hI
  have h4 : 20*(u:ℝ)*b + 2*T = H := by exact_mod_cast hH
  have h5 : (b:ℝ) + U₁ ≤ T := by exact_mod_cast bT
  have h6 : (1:ℝ) ≤ b := by exact_mod_cast b0
  have h7 : 0 < 20*(u:ℝ)*b := by positivity
  push_cast; linarith only [h1, h2, h3, h4, h5, h6, h7]

end LargeTrees.LongChains
