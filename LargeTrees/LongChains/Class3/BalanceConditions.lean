import LargeTrees.LongChains.Class4.BalanceConditions
import LargeTrees.LongChains.Constants.BalanceShares
import LargeTrees.LongChains.Constants.CompatibleShares
import LargeTrees.LongChains.Constants.FirstConstants

/-!
# Class 3: the balance conditions hold for the chosen constants

**`gen3`**: `BaseW`, `Slow` and `GenNum` from `Pre4` and the shares of the tree, for arbitrary boundary loads `ζL ≤ 1 - 10⁻⁷`, `ζD`. The centres get the room `V ≤ 2/10⁴`, and the shares of strings and holes carry a scale `s ≤ 1` that is chosen after the start.
**`e5_3`**: the conditions on the losses, with the scale.
-/

noncomputable section
namespace LargeTrees.LongChains

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St}

theorem e5_3 {A θ G lam l V x s : ℝ} (A1 : A ≤ 3.1/10^19*s) (t0 : 0 ≤ θ) (t2 : θ ≤ 1/10^14) (hG : G*θ = 2*A) (G1 : G ≤ 1.25/10^4) (L1 : lam ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ s/10^60) (V1 : V ≤ 3/10^4) (s0 : 0 < s) (x0 : 2*10^30 ≤ x*s) (xp : 0 < x) :
    3*lam*l + 3*G*(12*θ^2 + 4/x + 19*l) + 8*V/x ≤ 1/10^30*s := by
  have h1 : lam*l ≤ l := mul_le_of_le_one_left l0 L1
  have h2 : G*θ^2 = 2*A*θ := by rw [← hG]; ring
  have h3 : A*θ ≤ 3.1/10^19*s*(1/10^14) := mul_le_mul A1 t2 t0 (by positivity)
  have h4 : 1/x ≤ s/(2*10^30) := by rw [div_le_div_iff₀ xp (by norm_num)]; linarith only [x0]
  have h5 : 0 ≤ 1/x := by positivity
  have h6 := mul_le_mul G1 h4 h5 (by norm_num)
  have h7 := mul_le_mul G1 l1 l0 (by norm_num)
  have h8 := mul_le_mul V1 h4 h5 (by norm_num)
  have e : 3*lam*l + 3*G*(12*θ^2 + 4/x + 19*l) + 8*V/x = 3*(lam*l) + 36*(G*θ^2) + 12*(G*(1/x)) + 57*(G*l) + 8*(V*(1/x)) := by ring
  rw [e, h2]; linarith only [h1, l1, h3, h6, h7, h8, s0]

omit [DecidableEq St] in
theorem gen3 {kB U₀ U₁ u m b T H L g Nc : ℕ} {ρ c₁ β ρ₁ ρ₂ X₀ X₁ θ a D lam V M ζL ζD p₀ pe lo r₁ la s : ℝ} (P : Pre4 kB U₀ U₁ u m ρ c₁ β ρ₁ ρ₂ X₀ X₁) (s0 : 0 < s) (s1 : s ≤ 1) (sr : ρ₂ ≤ (β*s)^2/10^66) (sm : 10^30 ≤ (m:ℝ)*s) (sβ : β ≤ s/10^30) (hb : 40*u ≤ ρ₂/48*b) (b0 : 0 < b) (hH : 20*u*b + 2*T = H) (T3 : 3*T ≤ 2*(u*b)) (T4 : T ≤ 3*b) (hL : L = 108000*1022)
    (t1 : 1/(2*10^14) ≤ θ) (t2 : θ ≤ 1/10^14) (θe : g*θ = 28*L*Fintype.card Z.An) (hM : M = 20*u*b)
    (ha : (Fintype.card Z.An : ℝ) = a*M) (hD : (Fintype.card Z.Ed : ℝ) = D*M) (hlam : (Z.nl : ℝ) = lam*M) (hV : (Fintype.card (Z.V 1) : ℝ) = V*M) (a1 : 2/10^28*s ≤ a + β/100) (a2 : a + ρ₂ ≤ 2/10^28*s)
    (l1 : 1 - 1000*a ≤ lam + 14*L*a) (l2 : lam + 14*L*a + 517*a ≤ 1 - β/2) (d1 : 1 - 1000*a ≤ D + 14*L*a) (d2 : D + 14*L*a + 517.5*a ≤ 1 - β/2) (V3 : V ≤ 2/10^4)
    (la0 : 0 ≤ la) (la1 : la ≤ ρ₂/1000) (p0 : 0 ≤ p₀) (pp : p₀ ≤ pe) (p1 : (Nc+1)*p₀ ≤ ρ₂/1000) (r1 : 0 ≤ r₁) (L0 : 0 ≤ ζL) (L1 : ζL ≤ 1 - 1/10^7) (z1 : 1 - ζD ≤ ρ₂) (z2 : ζD ≤ 1 - ρ₂/8) (h9 : 3*V + pe ≤ 0.001) (h10 : lo + 808*(1/10^28) + r₁ + 4*((Nc+1)*pe) ≤ 1) :
    BaseW (20*u) (baseW (20*u) X₀ X₁) ∧ Slow (20*u) m θ (baseW (20*u) X₀ X₁) (1/(20*u : ℕ)) (1/(20*u : ℕ)*(Real.log 4 / Real.log (X₁/X₀))) ∧
    ∃ Ae Ce τ e₃ α G κ e K C₀ ρ₀ v₀ v₁ ε sL sD : ℝ, GenNum Z u b T H m 500 L g Nc θ (1/(20*u : ℕ)) (1/(20*u : ℕ)*(Real.log 4 / Real.log (X₁/X₀))) X₀ X₁ Ae Ce τ e₃ (tlE u m θ) (tlE u m θ + 160) α G κ e (1/(2*(u*b)+1)) K C₀ (1/10^28*s) p₀ pe (1/(4*10^30)*(β*s)) r₁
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
  have T0 : 0 < θ := lt_of_lt_of_le (by norm_num) t1
  have LR : (L:ℝ) = 108000*1022 := by rw [hL]; norm_num
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 14*L*a := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA, LR]; linarith only [a0]
  have A1 : A ≤ 3.1/10^19*s := by rw [hA, LR]; linarith only [a2, s0, r0]
  have G' : (g:ℝ)/M*θ = 2*A := by rw [div_mul_eq_mul_div, θe, ha, hA]; field_simp; ring
  have G0 : 0 ≤ (g:ℝ)/M := by positivity
  have G1 : (g:ℝ)/M ≤ 1.25/10^4 := by
    have := mul_le_mul_of_nonneg_left t1 G0
    linarith only [this, G', A1, s1]
  have V0 : 0 ≤ V := by
    by_contra h; push_neg at h
    have h2 := mul_neg_of_neg_of_pos h M0
    rw [← hV] at h2; exact absurd h2 (not_lt.2 (Nat.cast_nonneg _))
  obtain ⟨l40, l41⟩ := P.ln 4 (by norm_num) (by linarith only [X1])
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log 4 / Real.log (X₁/X₀) := ⟨_, rfl⟩
  have hs := baseW_slow (θ := θ) (m := m) hN (t2.trans (by norm_num)) P.x1 P.x2 X4
  rw [← hl] at l40 l41 hs ⊢
  have D0 : 0 ≤ ζD := by linarith only [z1, r2]
  have lam1 : lam ≤ 1 := by rw [← hA] at l2; linarith only [l2, A0, a0, β0]
  obtain ⟨B0, B1, B4, B2⟩ := brk4 (N := ((20*u : ℕ):ℝ)) t1 t2 x0 (by push_cast; linarith only [u3])
  have cL : ((108000*1022 : ℕ) : ℝ) = (L:ℝ) := by rw [hL]
  have sh := shares_ok (a := a) (D := D) (lam := lam) (η := 1/10^30*s) (η₂ := ρ₂/48) (η₃ := β/20) (q' := 1/10^28*s) (ζD := ζD) (β := β) P.β0 (by linarith only [sβ]) (by linarith only [a1]) (by linarith only [s0]) (by linarith only [P.r22, P.β0]) le_rfl (by rw [cL]; exact l1) (by rw [cL]; exact l2) (by rw [cL]; exact d1) (by rw [cL]; exact d2) (by linarith only [z1, r3, a1, s0, sβ]) (by linarith only [z2])
  rw [cL] at sh
  obtain ⟨h1, h1s, h2, h3, h3s, h4, h5, h5', h8, h8', h11⟩ := sh
  refine ⟨baseW_base hN (by linarith only [X1]) P.x2 X4, hs, ?_⟩
  refine gen_ok (Kc := 1022) (η := 1/10^30*s) (η₂ := ρ₂/48) (η₃ := β/20) (M := M) hu b0 hH T3 T4 hM (by linarith only [X1]) P.x2 (by push_cast at X4; linarith only [X4, uR, P.u1, q1]) (by omega) l40 T0 θe (tlE_nn _ _ T0.le) (add_nonneg (tlE_nn _ _ T0.le) (by norm_num)) (t2.trans (by norm_num)) (baseW_base hN (by linarith only [X1]) P.x2 X4) hs ha hD hlam hV a0 (by positivity) (by linarith only [P.r22, β0]) (by linarith only [sβ, s0]) (by linarith only [s1]) P.u1 ?_ ?_ ?_ hb ?_ ?_ ?_ ?_ p0 pp (by positivity) r1 la0 L0 (by linarith only [L1]) D0 (by positivity) (by linarith only [s1]) h1 h1s h2 h3 h3s h4 h5 h5' ?_ ?_ h8 h8' h9 (by linarith only [h10, s1]) h11
  · rw [← hA]; unfold tlE
    have := mul_le_mul_of_nonneg_left B1 A0
    have h := mul_le_mul_of_nonneg_right A1 (by positivity : 0 ≤ 71/10^14*θ)
    linarith only [this, h, mul_pos s0 T0]
  · unfold tlE
    have g1 : (g:ℝ) = (g:ℝ)/M*M := (div_mul_cancel₀ _ M0.ne').symm
    have s1 : l*(66*θ^2 + 34*θ*(2*m+1)/(20*u : ℕ) + 400/(2*m+1) + 160) ≤ ρ₂/1000*161 := mul_le_mul l41 (by linarith only [B1, t2]) (by linarith only [B0]) (by positivity)
    have s2 := mul_le_mul G1 s1 (mul_nonneg l40 (by linarith only [B0])) (by norm_num)
    have s3 := mul_le_mul_of_nonneg_right s2 M0.le
    have s4 := mul_pos r0 M0
    rw [g1]
    calc _ = (g:ℝ)/M*(l*(66*θ^2 + 34*θ*(2*m+1)/(20*u : ℕ) + 400/(2*m+1) + 160))*M := by ring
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

end LargeTrees.LongChains
