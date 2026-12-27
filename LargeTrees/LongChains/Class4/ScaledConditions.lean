import LargeTrees.LongChains.Class3.BalanceConditions
import LargeTrees.LongChains.Class4.FinishNumbers
import LargeTrees.LongChains.Class4.Scales
import LargeTrees.LongChains.Class4.SideNumbers
import LargeTrees.LongChains.Finish.Counts

noncomputable section
namespace LargeTrees.LongChains
open Finset

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St}

omit [DecidableEq St] in
/-- **`gen3` with a scale** and any relative errors `Θ`, `Ξ` of the tilted edges: `θ ≥ s/(2*10¹⁴)` is enough. -/
theorem gen3w {kB U₀ U₁ u m b T H L g Nc : ℕ} {ρ c₁ β ρ₁ ρ₂ X₀ X₁ θ a D lam V M ζL ζD p₀ pe lo r₁ la s Θ Ξ : ℝ} (P : Pre4 kB U₀ U₁ u m ρ c₁ β ρ₁ ρ₂ X₀ X₁) (s0 : 0 < s) (s1 : s ≤ 1) (sr : ρ₂ ≤ (β*s)^2/10^66) (sm : 10^30 ≤ (m:ℝ)*s) (sβ : β ≤ s/10^30) (hb : 40*u ≤ ρ₂/48*b) (b0 : 0 < b) (hH : 20*u*b + 2*T = H) (T3 : 3*T ≤ 2*(u*b)) (T4 : T ≤ 3*b) (hL : L = 108000*1022)
    (t1 : s/(2*10^14) ≤ θ) (t2 : θ ≤ 1/10^14) (Θ0 : 0 ≤ Θ) (Θ1 : Θ ≤ 71/10^14*θ) (Ξ0 : 0 ≤ Ξ) (Ξ1 : Real.log 4 / Real.log (X₁/X₀) * Ξ ≤ 161/1000*ρ₂) (θe : g*θ = 28*L*Fintype.card Z.An) (hM : M = 20*u*b)
    (ha : (Fintype.card Z.An : ℝ) = a*M) (hD : (Fintype.card Z.Ed : ℝ) = D*M) (hlam : (Z.nl : ℝ) = lam*M) (hV : (Fintype.card (Z.V 1) : ℝ) = V*M) (a1 : 2/10^28*s ≤ a + β/100) (a2 : a + ρ₂ ≤ 2/10^28*s)
    (l1 : 1 - 1000*a ≤ lam + 14*L*a) (l2 : lam + 14*L*a + 517*a ≤ 1 - β/2) (d1 : 1 - 1000*a ≤ D + 14*L*a) (d2 : D + 14*L*a + 517.5*a ≤ 1 - β/2) (V3 : V ≤ 3/10^4)
    (la0 : 0 ≤ la) (la1 : la ≤ ρ₂/1000) (p0 : 0 ≤ p₀) (pp : p₀ ≤ pe) (p1 : (Nc+1)*p₀ ≤ ρ₂/400) (r1 : 0 ≤ r₁) (L0 : 0 ≤ ζL) (L1 : ζL ≤ 1 - 1/10^7) (z1 : 1 - ζD ≤ ρ₂) (z2 : ζD ≤ 1 - ρ₂/8) (h9 : 3*V + pe ≤ 0.001) (h10 : lo + 808*(1/10^28) + r₁ + 4*((Nc+1)*pe) ≤ 1) :
    BaseW (20*u) (baseW (20*u) X₀ X₁) ∧ Slow (20*u) m θ (baseW (20*u) X₀ X₁) (1/(20*u : ℕ)) (1/(20*u : ℕ)*(Real.log 4 / Real.log (X₁/X₀))) ∧
    ∃ Ae Ce τ e₃ α G κ e K C₀ ρ₀ v₀ v₁ ε sL sD : ℝ, GenNum Z u b T H m 500 L g Nc θ (1/(20*u : ℕ)) (1/(20*u : ℕ)*(Real.log 4 / Real.log (X₁/X₀))) X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e (1/(2*(u*b)+1)) K C₀ (1/10^28*s) p₀ pe (1/(4*10^30)*(β*s)) r₁
      la lo ρ₀ ζL ζD v₀ v₁ ε sL sD := by
  have m0 := P.m1
  have r0 := P.r20
  have r2 := P.r21
  have β0 := P.β0
  have βs1 : β*s ≤ s := mul_le_of_le_one_left s0.le P.β1
  have βs2 : β*s ≤ β := mul_le_of_le_one_right β0.le s1
  have s2 : (β*s)^2 ≤ s := by rw [pow_two]; exact (mul_le_of_le_one_left (by positivity) (βs1.trans s1)).trans βs1
  have r3 : ρ₂ ≤ s/10^66 := by linarith only [sr, s2]
  have a0 : 0 < a := by linarith only [a1, sβ, s0]
  have x0 : 2*10^30 ≤ 2*(m:ℝ)+1 := by linarith only [m0]
  have u3 := P.u3
  have uR : (1:ℝ) ≤ u := by linarith only [u3, x0]
  have hu : 0 < u := by exact_mod_cast (zero_lt_one.trans_le uR)
  have bR : (0:ℝ) < b := by exact_mod_cast b0
  have M0 : 0 < M := by rw [hM]; positivity
  have X1 : 40 ≤ X₀ := by linarith only [P.x1, m0]
  have q1 : ρ₂/48*(20*u) ≤ 1/10^6*(20*u) := mul_le_mul_of_nonneg_right (by linarith only [r2]) (by positivity)
  have X4 : 4*X₁ ≤ ((20*u : ℕ) : ℝ) := by push_cast; linarith only [P.u1, q1, uR]
  have hN : 1 ≤ 20*u := by omega
  have T0 : 0 < θ := lt_of_lt_of_le (by positivity) t1
  have LR : (L:ℝ) = 108000*1022 := by rw [hL]; norm_num
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 14*L*a := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA, LR]; linarith only [a0]
  have A1 : A ≤ 3.1/10^19*s := by rw [hA, LR]; linarith only [a2, s0, r0]
  have G' : (g:ℝ)/M*θ = 2*A := by rw [div_mul_eq_mul_div, θe, ha, hA]; field_simp; ring
  have G0 : 0 ≤ (g:ℝ)/M := by positivity
  have G1 : (g:ℝ)/M ≤ 1.25/10^4 := by
    have := mul_le_mul_of_nonneg_left t1 G0
    exact le_of_mul_le_mul_right (by linarith only [this, G', A1, s0]) s0
  have V0 : 0 ≤ V := by
    by_contra h; push_neg at h
    have h2 := mul_neg_of_neg_of_pos h M0
    rw [← hV] at h2; exact absurd h2 (not_lt.2 (Nat.cast_nonneg _))
  obtain ⟨l40, l41⟩ := P.ln 4 (by norm_num) (by linarith only [X1])
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log 4 / Real.log (X₁/X₀) := ⟨_, rfl⟩
  have hs := baseW_slow (θ := θ) (m := m) hN (t2.trans (by norm_num)) P.x1 P.x2 X4
  rw [← hl] at l40 l41 hs Ξ1 ⊢
  have D0 : 0 ≤ ζD := by linarith only [z1, r2]
  have lam1 : lam ≤ 1 := by rw [← hA] at l2; linarith only [l2, A0, a0, β0]
  have B4 : 4/(2*(m:ℝ)+1) ≤ 2/10^30 := by rw [div_le_iff₀ (by linarith only [x0])]; linarith only [x0]
  have B2 : θ^2 ≤ 1/10^14*θ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right t2 T0.le
  have cL : ((108000*1022 : ℕ) : ℝ) = (L:ℝ) := by rw [hL]
  have sh := shares_ok (a := a) (D := D) (lam := lam) (η := 1/10^30*s) (η₂ := ρ₂/48) (η₃ := β/20) (q' := 1/10^28*s) (ζD := ζD) (β := β) P.β0 (by linarith only [sβ]) (by linarith only [a1]) (by linarith only [s0]) (by linarith only [P.r22, P.β0]) le_rfl (by rw [cL]; exact l1) (by rw [cL]; exact l2) (by rw [cL]; exact d1) (by rw [cL]; exact d2) (by linarith only [z1, r3, a1, s0, sβ]) (by linarith only [z2])
  rw [cL] at sh
  obtain ⟨h1, h1s, h2, h3, h3s, h4, h5, h5', h8, h8', h11⟩ := sh
  refine ⟨baseW_base hN (by linarith only [X1]) P.x2 X4, hs, ?_⟩
  refine gen_ok (Kc := 1022) (η := 1/10^30*s) (η₂ := ρ₂/48) (η₃ := β/20) (M := M) hu b0 hH T3 T4 hM (by linarith only [X1]) P.x2 (by push_cast at X4; linarith only [X4, uR, P.u1, q1]) (by omega) l40 T0 θe Θ0 Ξ0 (t2.trans (by norm_num)) (baseW_base hN (by linarith only [X1]) P.x2 X4) hs ha hD hlam hV a0 (by positivity) (by linarith only [P.r22, β0]) (by linarith only [sβ, s0]) (by linarith only [s1]) P.u1 ?_ ?_ ?_ hb ?_ ?_ ?_ ?_ p0 pp (by positivity) r1 la0 L0 (by linarith only [L1]) D0 (by positivity) (by linarith only [s1]) h1 h1s h2 h3 h3s h4 h5 h5' ?_ ?_ h8 h8' h9 (by linarith only [h10, s1]) h11
  · rw [← hA]
    have := mul_le_mul_of_nonneg_left Θ1 A0
    have h := mul_le_mul_of_nonneg_right A1 (by positivity : 0 ≤ 71/10^14*θ)
    linarith only [this, h, mul_pos s0 T0]
  · have g1 : (g:ℝ) = (g:ℝ)/M*M := (div_mul_cancel₀ _ M0.ne').symm
    have s2 := mul_le_mul G1 Ξ1 (mul_nonneg l40 Ξ0) (by norm_num)
    have s3 := mul_le_mul_of_nonneg_right s2 M0.le
    have s4 := mul_pos r0 M0
    rw [g1]
    calc _ = (g:ℝ)/M*(l*Ξ)*M := by ring
      _ ≤ _ := s3
      _ ≤ _ := by linarith only [s4]
  · exact e5_3 A1 T0.le t2 G' G1 lam1 l40 (by linarith only [l41, r3, s0]) (by linarith only [V3]) s0 (by linarith only [sm, s0]) (by linarith only [x0])
  · have := mul_le_mul_of_nonneg_right (show ζL ≤ 1 by linarith only [L1]) la0
    linarith only [this, la1, P.r22, r0, p1, βs2, β0]
  · have := mul_le_mul_of_nonneg_right (show ζD ≤ 1 by linarith only [z2, r0]) la0
    linarith only [this, la1, r0, p1]
  · linarith only [B2, B4, l41, r2, t2]
  · have P0 : (0:ℝ) < 2*(u*b)+1 := by positivity
    rw [hM, one_div, inv_mul_le_iff₀ P0]; linarith only []
  · rw [← hA]; rw [← hA] at d1; linarith only [d1, a2, A1, s1, r0]
  · rw [← hA]; linarith only [L1, A1, s1]

omit [DecidableEq St] in
/-- **`GenNum` with a scale `s`** and up to `209` families: `gen3w` for the loads of Class 4. -/
theorem gen4s {kB U₀ U₁ u m b T H L g Nc : ℕ} {ρ c₁ β ρ₁ ρ₂ X₀ X₁ θ a D lam V M s Θ Ξ : ℝ} (P : Pre4 kB U₀ U₁ u m ρ c₁ β ρ₁ ρ₂ X₀ X₁) (s0 : 0 < s) (s1 : s ≤ 1) (sr : ρ₂ ≤ (β*s)^2/10^66) (sm : 10^30 ≤ (m:ℝ)*s) (sβ : β ≤ s/10^30) (hNc : Nc ≤ 209) (hb : 40*u ≤ ρ₂/48*b) (b0 : 0 < b) (hH : 20*u*b + 2*T = H) (T3 : 3*T ≤ 2*(u*b)) (T4 : T ≤ 3*b) (hL : L = 108000*1022)
    (t1 : s/(2*10^14) ≤ θ) (t2 : θ ≤ 1/10^14) (Θ0 : 0 ≤ Θ) (Θ1 : Θ ≤ 71/10^14*θ) (Ξ0 : 0 ≤ Ξ) (Ξ1 : Real.log 4 / Real.log (X₁/X₀) * Ξ ≤ 161/1000*ρ₂) (θe : g*θ = 28*L*Fintype.card Z.An) (hM : M = 20*u*b)
    (ha : (Fintype.card Z.An : ℝ) = a*M) (hD : (Fintype.card Z.Ed : ℝ) = D*M) (hlam : (Z.nl : ℝ) = lam*M) (hV : (Fintype.card (Z.V 1) : ℝ) = V*M) (a1 : 2/10^28*s ≤ a + β/100) (a2 : a + ρ₂ ≤ 2/10^28*s)
    (l1 : 1 - 1000*a ≤ lam + 14*L*a) (l2 : lam + 14*L*a + 517*a ≤ 1 - β/2) (d1 : 1 - 1000*a ≤ D + 14*L*a) (d2 : D + 14*L*a + 517.5*a ≤ 1 - β/2) (V3 : V ≤ 3/10^4) :
    BaseW (20*u) (baseW (20*u) X₀ X₁) ∧ Slow (20*u) m θ (baseW (20*u) X₀ X₁) (1/(20*u : ℕ)) (1/(20*u : ℕ)*(Real.log 4 / Real.log (X₁/X₀))) ∧
    ∃ Ae Ce τ e₃ α G κ e K C₀ ρ₀ v₀ v₁ ε sL sD : ℝ, GenNum Z u b T H m 500 L g Nc θ (1/(20*u : ℕ)) (1/(20*u : ℕ)*(Real.log 4 / Real.log (X₁/X₀))) X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e (1/(2*(u*b)+1)) K C₀ (1/10^28*s) (ρ₂/10^5) (ρ₁/10^4) (1/(4*10^30)*(β*s)) (1/50)
      (Real.log (6*(2:ℕ)) / Real.log (X₁/X₀)) (3/8*(1 - ρ₂/4)*(1 + 6*(ρ₁/1000))*(5/2)*(1 + Real.log (6*(2:ℕ)) / Real.log (X₁/X₀))) ρ₀ (3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(5/2)) (3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(8/3 + 2*(ρ₂/1000))) v₀ v₁ ε sL sD := by
  have r0 := P.r20
  have r2 := P.r21
  have r1 := P.r1
  obtain ⟨la0, la1⟩ := P.ln (6*(2:ℕ)) (by norm_num) (by push_cast; linarith only [P.x1, P.m1])
  obtain ⟨la, hla⟩ : ∃ la, la = Real.log (6*(2:ℕ)) / Real.log (X₁/X₀) := ⟨_, rfl⟩
  rw [← hla] at la0 la1 ⊢
  have tf := tier_exp (ρ := ρ₂) (la := la) (l := 0) (l₂ := 0) (ε := 0) (p₀ := ρ₂/10^5) (pe := ρ₂/10^5) r0 (r2.trans (by norm_num)) la0 la1 (by positivity) (by positivity) (by positivity) (by linarith only [r0]) (by linarith only [r0])
  obtain ⟨k₂, hk⟩ : ∃ k₂ : ℝ, k₂ = 3/8*(1 - ρ₂/4) := ⟨_, rfl⟩
  have k0 : 0 ≤ k₂ := by rw [hk]; linarith only [r2]
  have k1 : k₂ ≤ 3/8 := by rw [hk]; linarith only [r0]
  rw [← hk] at tf ⊢
  have c0 : 0 ≤ k₂*(1 + 6*(ρ₂/1000)) := by positivity
  have L1 : k₂*(1 + 6*(ρ₂/1000))*(5/2) ≤ 15/16*(k₂*(1 + 6*(ρ₂/1000))*(8/3 + 2*(ρ₂/1000))) := by
    have := mul_nonneg c0 r0.le
    linarith only [this]
  obtain ⟨-, -, z2, z3⟩ := tf
  have z4 : 0 ≤ los4 (ρ₂/1000) (ρ₂/1000) 0 0 0 := by unfold los4; positivity
  have N1 : (Nc:ℝ) + 1 ≤ 210 := by have : (Nc:ℝ) ≤ 209 := by exact_mod_cast hNc
                                   linarith only [this]
  have p1 : ((Nc:ℝ)+1)*(ρ₂/10^5) ≤ ρ₂/400 := (mul_le_mul_of_nonneg_right N1 (by positivity)).trans (by linarith only [r0])
  have p2 : ((Nc:ℝ)+1)*(ρ₁/10^4) ≤ 210*(ρ₁/10^4) := mul_le_mul_of_nonneg_right N1 (by rw [r1]; norm_num)
  have la2 : k₂*(1 + 6*(ρ₁/1000))*(5/2)*(1 + la) ≤ 3/8*(1 + 6*(ρ₁/1000))*(5/2)*(1 + 1/1000) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 (by rw [r1]; norm_num)) (by norm_num)) (by linarith only [la1, r2]) (by linarith only [la0]) (by rw [r1]; norm_num)
  exact gen3w P s0 s1 sr sm sβ hb b0 hH T3 T4 hL t1 t2 Θ0 Θ1 Ξ0 Ξ1 θe hM ha hD hlam hV a1 a2 l1 l2 d1 d2 V3 la0 la1 (by positivity) (by rw [r1]; linarith only [r2]) p1 (by norm_num) (by positivity) (by linarith only [L1, z2, r0]) (by linarith only [z3, z4]) z2 (by rw [r1]; linarith only [V3])
    (by rw [r1] at p2 la2 ⊢; linarith only [p2, la2])

theorem sid4s {kB U₀ U₁ u m : ℕ} {ρ c₁ β ρ₁ ρ₂ X₀ X₁ s : ℝ} (P : Pre4 kB U₀ U₁ u m ρ c₁ β ρ₁ ρ₂ X₀ X₁) (s0 : 0 < s) (s1 : s ≤ 1) (sr : ρ₂ ≤ (β*s)^2/10^66) {r W yc n Nl Nb T₁ j₀ : ℕ} {εD : ℝ} (Q : Mid4 u r W yc n Nl Nb T₁ j₀ β ρ₂ εD) {Wb nF zs : ℕ} {εB : ℝ} (QB : Mid4 u r Wb yc n Nl Nb T₁ j₀ β ρ₂ εB) {U X b T H mJ T₀ m' G₀ nS nI cE : ℕ} {c κs κl' κu Eu εq : ℝ} {oN : ℕ} (ho : (10*u+4)*oN ≤ b) (eU : U = 2*U₁) (hX : 10^22*((yc:ℝ)+1) + U₁ + 1 ≤ X)
    (t2 : 2*b ≤ T) (t3 : T ≤ 3*b) (hH : 20*u*b + 2*T = H) (hJ : 2^mJ*U ≤ 4*H)
    (z0 : 96*(2^j₀*U) + 2*U₁ + 2 ≤ T₀) (B2 : 3*T₀ + 6 ≤ 2*T) (B3 : 40*u ≤ ρ₂/48*b) (B4 : Nb*(r*((3 + yc + zs : ℕ):ℝ)) ≤ ρ₂/200*b) (B5 : 2*((40*(u:ℝ)+4)*(20*u) + Eu + 2*(r*c)^2) + 3 + 2*yc ≤ 1/10^64*(β*s)^2*b)
    (B6 : W*(n*(((3 + yc + 2^j₀*U : ℕ):ℝ)*(mJ+1)) + 1) ≤ β/20*H)
    (ks0 : 0 ≤ κs) (ks1 : κs ≤ ρ₁) (k0 : 0 ≤ κl') (k1 : κl' ≤ ρ₂) (u0 : 0 ≤ κu) (u1 : κu ≤ ρ₂) (v0 : 0 ≤ Eu) (v1 : Eu ≤ U₁/10^7) (hE : (cE:ℝ) ≤ 20*u*b) (hε : εq ≤ ρ/12)
    (g1 : β/5*H ≤ m') (g2 : m' ≤ β/4*H) (g3 : G₀ ≤ 2*β*H) (g4 : nS ≤ β/10*H) (g5 : nF ≤ β/10*H) (i1 : 1/10^28*s*H ≤ nI + ρ*H/24) (i2 : (nI:ℝ) ≤ 1/10^28*s*H + ρ*H/48) :
    ∃ nW nT : ℕ, SideNum u b T H U₁ U 2 n Nb ⌊ρ₂/100*(T-oN : ℕ)⌋₊ mJ j₀ (j₀+4) 5 r X yc U₀ T₁ T T₀ m' nW W nF G₀ nT nI nS kB (nwT (j₀+4) (10^10) Nl) (swT U₁ (j₀+4) (1/10^8) (ρ₂/100)) (1/10^19) εD εB (1/10^8) (ρ₂/100) (1/10^8) (ρ₂/100) (κs+κu) (κl'+κu)
      (((4*(2*(qT U j₀ (ρ₁/1000) (ρ₂/1000) 0 + 1)) : ℕ) : ℝ) + Eu) ((40*u+4)*cE/b + Eu) (2*(r*c)^2) (1/(4*10^30)*(β*s)) (1/50) ρ c₁ (1/10^28*s) εq (ρ*H/3) ∧
      ((⌊ρ₂/100*(T-oN : ℕ)⌋₊:ℝ) ≤ 1/10^8*(T-oN : ℕ) ∧ (⌊ρ₂/100*(T-oN : ℕ)⌋₊:ℝ) ≤ ρ₂/100*(T-oN : ℕ)) ∧ Nb*(εD*b + r*(3 + yc + zs : ℕ)) ≤ 1/10^8*(T-oN : ℕ) ∧ Nb*(εD*b + r*(3 + yc + zs : ℕ)) ≤ ρ₂/100*(T-oN : ℕ) := by
  have r0 := P.r20
  have r2 := P.r21
  have r1 := P.r1
  have β0 := P.β0
  have r22 := P.r22
  have U1 : (10:ℝ)^22 ≤ U₁ := by exact_mod_cast (Nat.le_add_left _ _).trans P.U01
  have hU1 : 1 ≤ U₁ := le_trans (by omega) P.U01
  have UR : (U:ℝ) = 2*U₁ := by rw [eU]; push_cast; ring
  have y0 : (0:ℝ) ≤ yc := Nat.cast_nonneg _
  have b0 : 0 < b := by omega
  have bR : (0:ℝ) < b := by exact_mod_cast b0
  have t2R : 2*(b:ℝ) ≤ T := by exact_mod_cast t2
  have t3R : (T:ℝ) ≤ 3*b := by exact_mod_cast t3
  have HR : 20*(u:ℝ)*b + 2*T = H := by exact_mod_cast hH
  have H0 : (0:ℝ) < H := by rw [← HR]; linarith only [t2R, bR, (by positivity : (0:ℝ) ≤ 20*(u:ℝ)*b)]
  have uβ : 3*(b:ℝ) ≤ β/20*H := by
    have h1 := mul_le_mul_of_nonneg_right P.u2 bR.le
    have h2 := mul_nonneg β0.le (by linarith only [t2R, bR] : (0:ℝ) ≤ T)
    have e : β/20*H = β*u*b + β*T/10 := by rw [← HR]; ring
    rw [e]; linarith only [h1, h2]
  have βH : 0 < β*H := mul_pos β0 H0
  -- the finish
  obtain ⟨nU, hn⟩ : ∃ nU : ℕ, nU = ⌈n*((εD*b + (3 + yc : ℕ)) + ∑ j : Fin mJ, ((if j.1 < j₀ then (1/10^19 : ℝ) else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ)))⌉₊ := ⟨_, rfl⟩
  have S0 : (0:ℝ) ≤ n*((εD*b + (3 + yc : ℕ)) + ∑ j : Fin mJ, ((if j.1 < j₀ then (1/10^19 : ℝ) else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ))) := by
    have d0 := Q.e0.le
    refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (sum_nonneg fun j _ => add_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    split_ifs; exacts [by norm_num, d0]
  have hnW : (nU*W : ℝ) ≤ β/10*H := by
    have h1 : (nU:ℝ) ≤ n*((εD*b + (3 + yc : ℕ)) + ∑ j : Fin mJ, ((if j.1 < j₀ then (1/10^19 : ℝ) else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ))) + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one S0).le
    have h2 := sum_sc (j₀ := j₀) (mJ := mJ) (U := U) (yc := yc) (εe := 1/10^19) (by norm_num) Q.e0.le
    have h3 : εD*((2^mJ*U : ℕ):ℝ) ≤ εD*(4*H) := mul_le_mul_of_nonneg_left (by exact_mod_cast hJ) Q.e0.le
    have h4 : ((3 + yc : ℕ):ℝ) ≤ ((3 + yc + 2^j₀*U : ℕ):ℝ) := Nat.cast_le.2 (Nat.le_add_right _ _)
    have h5 : εD*b ≤ εD*H := mul_le_mul_of_nonneg_left (by linarith only [uβ, HR, t2R, (by positivity : (0:ℝ) ≤ 20*(u:ℝ)*b)]) Q.e0.le
    have h6 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h5 h4) (h2.trans (add_le_add_left h3 _))) (Nat.cast_nonneg (α := ℝ) n)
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
  have hoR : (10*(u:ℝ)+4)*oN ≤ b := by exact_mod_cast ho
  have o0 : (0:ℝ) ≤ oN := Nat.cast_nonneg _
  have uo : (0:ℝ) ≤ u*oN := by positivity
  have oT : oN ≤ T := by have := Nat.le_mul_of_pos_left oN (by omega : 0 < 10*u+4); omega
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ, T' = T - oN := ⟨_, rfl⟩
  have eT : (T':ℝ) + oN = T := by exact_mod_cast (by omega : T' + oN = T)
  have t2' : 3/2*(b:ℝ) ≤ T' := by linarith only [eT, t2R, hoR, uo, o0]
  have bw := bwin_ok (T := T') (H := H) (b := b) (Nb := Nb) (qZ := r) (yc := yc) (zs := zs) (δe := 1/10^8) (δl := ρ₂/100) (ηe := 1/10^8) (ηl := ρ₂/100) (εD := εD) (by linarith only [r2]) (by linarith only [r2]) (by linarith only [B3, t2', (by exact_mod_cast Nat.pos_of_ne_zero (fun h => by have := P.u3; rw [h, Nat.cast_zero] at this; linarith only [this, P.m1]) : (1:ℝ) ≤ u), mul_pos r0 bR, mul_le_mul_of_nonneg_left t2' r0.le])
    (by
      have h1 := mul_le_mul_of_nonneg_right Q.nb (Nat.cast_nonneg (α := ℝ) T')
      have h2 := mul_le_mul_of_nonneg_left t2R (Nat.cast_nonneg (α := ℝ) u)
      have h3 : (u:ℝ)*T' = u*T - u*oN := by rw [← eT]; ring
      rw [← HR]; linarith only [h1, h2, h3, eT, hoR, o0, t2R, bR])
    (by
      have h1 := mul_le_mul_of_nonneg_right Q.e3 bR.le
      have h2 := mul_le_mul_of_nonneg_left t2' r0.le
      push_cast at B4 ⊢; linarith only [h1, B4, h2, mul_pos r0 bR])
  have TT : (T':ℝ) ≤ T := by linarith only [eT, o0]
  have up {δ x : ℝ} (h0 : 0 ≤ δ) (h : x ≤ δ*T') : x ≤ δ*T := h.trans (mul_le_mul_of_nonneg_left TT h0)
  have d8 : (0:ℝ) ≤ 1/10^8 := by norm_num
  have dl : 0 ≤ ρ₂/100 := by positivity
  have zs0 : Nb*(εD*b + r*(3 + yc : ℕ)) ≤ Nb*(εD*b + r*(3 + yc + zs : ℕ)) :=
    mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_add_right _ _)) (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  have bw' := And.intro (And.intro bw.1.1 (And.intro (up d8 bw.1.2.1) (up dl bw.1.2.2))) (And.intro bw.2.1 (And.intro (up d8 (zs0.trans bw.2.2.1)) (up dl (zs0.trans bw.2.2.2))))
  rw [← hT']
  have E1 : (40*(u:ℝ)+4)*cE/b ≤ (40*(u:ℝ)+4)*(20*u) := by
    rw [div_le_iff₀ bR]
    have := mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ) ≤ 40*(u:ℝ)+4); linarith only [this]
  have E0 : 0 ≤ (40*(u:ℝ)+4)*cE/b := by positivity
  have C0 : 0 ≤ 2*((r:ℝ)*c)^2 := by positivity
  have hU2 : U ≤ 2^j₀*U := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have uR : 3*T ≤ 2*(u*b) := by
    have h1 : (5:ℝ) ≤ u := by linarith only [P.u3, P.m1]
    have h2 : 5 ≤ u := by exact_mod_cast h1
    have h3 := Nat.mul_le_mul_right b h2; omega
  refine ⟨nW, nT, side_ok4 eU (by omega) (by omega) uR (by omega) (by norm_num) (by positivity) (by norm_num) (by positivity) (by linarith only [ks0, u0]) (by linarith only [k0, u0]) (by linarith only [E0, v0]) (by positivity) C0 (by norm_num) Q.e0.le QB.e0.le
    (wins4 P QB eU hX) bw' z0 B2 (by have := P.U01; omega) (by have := Q.j1; have : 2^j₀ ≤ 2^j₀*U := Nat.le_mul_of_pos_right _ (by omega); omega) ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hW', hn]; push_cast; exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)) _) (by rw [hT]) ct, ⟨bw.1.2.1, bw.1.2.2⟩, bw.2.2⟩
  · rw [r1] at ks1; linarith only [ks1, u1, r2]
  · have h1 := qT_le1 (U := U) (j₀ := j₀) (ϑ₁ := ρ₁/1000) (ϑ₀ := ρ₂/1000) (by positivity) (by rw [r1]; linarith only [r2]) 0
    rw [pow_zero, one_mul, UR] at h1
    have h2 : ρ₁/1000*(2*(U₁:ℝ)) = 1/10^10*(2*U₁) := by rw [r1]; norm_num
    rw [h2] at h1
    push_cast; linarith only [h1, v1, U1]
  · linarith only [hX, y0, U1]
  · linarith only [k1, u1, sr, r0]
  · linarith only [E1, B5, mul_le_mul_of_nonneg_left t2R (sq_nonneg (β*s)), mul_pos (pow_pos (mul_pos β0 s0) 2) bR]
  · have h1 := mul_le_mul_of_nonneg_right (show κl'+κu + 3*(2*(ρ₂/100) + ρ₂/100) ≤ 3*(β/1000) by linarith only [k1, u1, r22, r0]) H0.le
    have h2 : 1 + ((40*(u:ℝ)+4)*cE/b + Eu + 2*(r*c)^2) ≤ β/20*H := by linarith only [E1, B5, mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (mul_le_one₀ P.β1 s0.le s1) : (β*s)^2 ≤ 1) bR.le, y0, uβ, bR, C0, v0, (by positivity : (0:ℝ) ≤ (40*(u:ℝ)+4)*(20*u))]
    linarith only [h1, h2, t3R, uβ, g1, βH]

end LargeTrees.LongChains
