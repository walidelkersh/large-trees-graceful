import Mathlib

/-!
# Class 4: the constants of the hub and contact part

**`hub_const`**: the number conditions of `Dsg.Wk.hp4` (`LongChains/Hubs/DesignLabels.lean`) can all be met, with the constants chosen in the order in which the tree assembly gets them:
`c₁, βF` (before the number of hubs), then `ℓ, Bs, r₀` (after the number of hubs), then `X₂, q₂, Sc, Bc` (after `Xm`), then large `b'`.
No tree, no layout: natural and real numbers only.
-/

noncomputable section
namespace LargeTrees.LongChains

private theorem le_mul_of_ceil_div_le {a x : ℝ} {n : ℕ}
    (hx : 0 < x) (hn : ⌈a/x⌉₊ ≤ n) : a ≤ x*n := by
  simpa only [mul_comm] using (div_le_iff₀ hx).1 (Nat.ceil_le.1 hn)

private theorem contact_ceil_le {X : ℝ} {b : ℕ}
    (hb : 1 ≤ X*b) : (⌈6*(X*b)⌉₊ : ℝ) ≤ 7*(X*b) := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ 6*(X*b) by linarith)
  linarith

private theorem frozen_budget {c q Q P b nF nP Bc : ℕ} {X : ℝ}
    (hc : 0 < c) (hX : 0 < X)
    (hBc : 200000*(c:ℝ)*Q*P*X ≤ Bc)
    (hF : (nF:ℝ) ≤ 1/(6400*(c:ℝ))*b)
    (hP : nP*Bc ≤ 2*⌈6*(X*b)⌉₊)
    (hCeil : (⌈6*(X*b)⌉₊ : ℝ) ≤ 7*(X*b))
    (hb : 8*(8*c*(q+50*(Q*(2*P+1))+2)) ≤ b) :
    4*(8*c*(q+50*(nF+Q*((2*nP+2)*P+1))+2)) ≤ b := by
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hF' : (nF:ℝ) ≤ b/(6400*(c:ℝ)) := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hF
  have hf := (le_div_iff₀ (by positivity : 0 < 6400*(c:ℝ))).1 hF'
  have hf' : 400*(c:ℝ)*nF ≤ b/16 := by nlinarith only [hf]
  have hP' : (nP:ℝ)*Bc ≤ 2*(⌈6*(X*b)⌉₊ : ℝ) := by exact_mod_cast hP
  have hp := mul_le_mul_of_nonneg_right hBc (Nat.cast_nonneg (α := ℝ) nP)
  have hx : (200000*(c:ℝ)*Q*P*nP)*X ≤ (14*(b:ℝ))*X := by
    nlinarith only [hp, hP', hCeil]
  have hp' := le_of_mul_le_mul_right hx hX
  have hp'' : 800*(c:ℝ)*Q*P*nP ≤ b/16 := by
    nlinarith only [hp', Nat.cast_nonneg (α := ℝ) b]
  have hb' : (8:ℝ)*(8*c*(q+50*(Q*(2*P+1))+2)) ≤ b := by exact_mod_cast hb
  have hOut : (4:ℝ)*(8*c*(q+50*(nF+Q*((2*nP+2)*P+1))+2)) ≤ b := by
    nlinarith only [hf', hp'', hb']
  exact_mod_cast hOut

private theorem collision_budget {A Bs b : ℕ} {X : ℝ} (hX : 0 < X)
    (hBs : 30000000*(A:ℝ)*X ≤ Bs) (hb : 4096000*A ≤ b)
    (hCeil : (⌈6*(X*b)⌉₊ : ℝ) ≤ 7*(X*b)) :
    (800:ℝ)*(256*A*Bs + 768*A*(⌈6*(X*b)⌉₊ : ℝ)) ≤ Bs*b/5 := by
  have hb' : (4096000:ℝ)*A ≤ b := by exact_mod_cast hb
  have hFixed := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) Bs)
  have hCeil' := mul_le_mul_of_nonneg_left hCeil (Nat.cast_nonneg (α := ℝ) A)
  have hLinear := mul_le_mul_of_nonneg_right hBs (Nat.cast_nonneg (α := ℝ) b)
  have hNonneg : 0 ≤ (A:ℝ)*X*b := by positivity
  nlinarith only [hFixed, hCeil', hLinear, hNonneg]

private theorem choose_NB {A Bs Dm core b : ℕ} {X : ℝ}
    (hBs : 0 < Bs) (hCore : 4*core ≤ b) (hDm : Dm = b/2) (hb : 20 ≤ b)
    (hBudget : (800:ℝ)*(256*A*Bs + 768*A*(⌈6*(X*b)⌉₊ : ℝ)) ≤ Bs*b/5) :
    ∃ NB : ℕ, core + 800*NB ≤ Dm ∧
      256*A*Bs + 768*A*⌈6*(X*b)⌉₊ < Bs*(NB+1) := by
  let NB := (Dm-core)/800
  have hFit : core + 800*NB ≤ Dm := by dsimp only [NB]; omega
  have hLower : b ≤ 5*(Dm-core) := by omega
  have hUpper : Dm-core < 800*(NB+1) := by dsimp only [NB]; omega
  have hLower' : (b:ℝ) ≤ 5*((Dm-core : ℕ) : ℝ) := by exact_mod_cast hLower
  have hUpper' : ((Dm-core : ℕ) : ℝ) < 800*((NB:ℝ)+1) := by exact_mod_cast hUpper
  have hlo := mul_le_mul_of_nonneg_left hLower' (Nat.cast_nonneg (α := ℝ) Bs)
  have hhi := mul_lt_mul_of_pos_left hUpper' (Nat.cast_pos.2 hBs : (0:ℝ) < Bs)
  refine ⟨NB, hFit, ?_⟩
  have hOut : (256:ℝ)*A*Bs + 768*A*(⌈6*(X*b)⌉₊ : ℝ) < Bs*((NB:ℝ)+1) := by
    nlinarith only [hBudget, hlo, hhi]
  exact_mod_cast hOut

private theorem long_contact_budget {u b U o : ℕ} {ρ X : ℝ}
    (hρ : ρ ≤ 1/10) (hX : 0 < X) (hXu : 2*X+3 ≤ ρ/48*(20*u))
    (hb : U+o+6 ≤ b) :
    2*⌈6*(X*b)⌉₊ + (U+o) + 4 ≤ u*b := by
  have hu0 : (0:ℝ) ≤ u := Nat.cast_nonneg _
  have hu := mul_le_mul_of_nonneg_right hρ hu0
  have hRate : 12*X+1 ≤ (u:ℝ) := by nlinarith only [hu, hu0, hXu]
  have hScaled := mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg (α := ℝ) b)
  have hRounding := Nat.ceil_lt_add_one (show 0 ≤ 6*(X*b) by positivity)
  have hb' : (U:ℝ)+o+6 ≤ b := by exact_mod_cast hb
  have hResult : 2*(⌈6*(X*b)⌉₊ : ℝ) + ((U:ℝ)+o) + 4 ≤ u*b := by
    nlinarith only [hScaled, hRounding, hb']
  exact_mod_cast hResult

/-- **Constants for hubs and contacts.** -/
theorem hub_const {U₁ N oN o₀ u : ℕ} {ρ₂ X₁ η : ℝ} (hU : 2 ≤ U₁) (hN : U₁ + 1 ≤ N) (ho : oN ≤ o₀) (hu : 0 < u) (hρ : 0 < ρ₂) (hρ1 : ρ₂ ≤ 1/10) (hX₁ : 0 < X₁) (hX₁u : 2*X₁ + 3 ≤ ρ₂/48*(20*u)) (hη : 0 < η) :
    ∃ (c₁ : ℕ) (βF : ℝ), 20*(N+1) ≤ c₁ ∧ 0 < βF ∧
    ∀ nH Kh : ℕ, 2*nH + 1 ≤ Kh → ∃ ℓ Bs r₀ : ℕ, 3 ≤ ℓ ∧
      (∀ r : ℕ, r₀ ≤ r → 600 ≤ r ∧ (160 + 20*Kh)*u ≤ r ∧ 24000*(Kh+1)^2 + 2*(2*ℓ) ≤ r ∧ 10000*((Kh+1)^4*(2*(2*ℓ)+7))*(Bs+1) ≤ r^2) ∧
    ∀ Xm : ℕ, ∃ X₂ q₂ Sc Bc : ℕ, Xm ≤ X₂ ∧ X₂ + N + 2 ≤ 8*c₁*q₂ ∧ 2*U₁ < X₂ ∧ 10 ≤ η*X₂ ∧ 20*((X₂:ℝ) + N) ≤ η/2*((8*c₁ : ℕ)*X₂) ∧
      4*(N+1) + 8*c₁*(q₂ + 2*3^(2*nH)) + (U₁ + o₀) ≤ Sc ∧ Sc + 1 ≤ Bc ∧
    ∃ B₀ : ℕ, ∀ b' T' H : ℕ, B₀ ≤ b' → 2*b' ≤ T' → T' + oN ≤ 3*b' → 20*u*b' + 2*T' = H →
    ∀ nF nP : ℕ, (nF : ℝ) ≤ βF*b' → nP*Bc ≤ 2*⌈6*(X₁*b')⌉₊ →
    ∃ Dm NB X₃ : ℕ, 2*Dm + N + 1 ≤ X₃ ∧ X₃ + 2 ≤ T' ∧ 8*Dm + 8*N + 8 ≤ H ∧ 4*U₁ + 8 ≤ H ∧
      8*c₁*(q₂ + 50*(nF + (2*nH+1)*((2*nP+2)*3^(2*nH)+1)) + 2) + 800*NB ≤ Dm ∧
      256*((Kh+1)^4*(2*(2*ℓ)+6+1))*Bs + 768*((Kh+1)^4*(2*(2*ℓ)+6+1))*⌈6*(X₁*b')⌉₊ < Bs*(NB+1) ∧
      T' ≤ 3*(u*b') ∧ 2*⌈6*(X₁*b')⌉₊ + (U₁ + o₀) + 4 ≤ u*b' ∧ ℓ ≤ b' ∧ b' + (U₁ + o₀) ≤ T' ∧ Dm < T' ∧ N + 2 < T' ∧ oN < T' ∧
      (Sc:ℝ)/Bc + 4/ℓ ≤ ρ₂ := by
  let c₁ := max (20*(N+1)) ⌈10/η⌉₊
  have hcN : 20*(N+1) ≤ c₁ := le_max_left _ _
  have hc : 0 < c₁ := by omega
  have hcη : 10 ≤ η*(c₁:ℝ) := le_mul_of_ceil_div_le hη (le_max_right _ _)
  let βF : ℝ := 1/(6400*(c₁:ℝ))
  refine ⟨c₁, βF, hcN, by dsimp [βF]; positivity, ?_⟩
  intro nH Kh _
  let ℓ := max 3 ⌈8/ρ₂⌉₊
  have hℓ : 3 ≤ ℓ := le_max_left _ _
  let A := (Kh+1)^4*(2*(2*ℓ)+7)
  let Bs := max 1 ⌈30000000*(A:ℝ)*X₁⌉₊
  have hBs : 0 < Bs := show 1 ≤ Bs from le_max_left _ _
  have hBs' : 30000000*(A:ℝ)*X₁ ≤ Bs := Nat.ceil_le.1 (le_max_right _ _)
  let r₀ := 600 + (160+20*Kh)*u + (24000*(Kh+1)^2+2*(2*ℓ)) + 10000*A*(Bs+1)
  refine ⟨ℓ, Bs, r₀, hℓ, ?_, ?_⟩
  · intro r hr
    dsimp only [r₀] at hr
    have hr1 : 1 ≤ r := by omega
    have hr2 : r ≤ r^2 := by
      simpa only [pow_two, one_mul] using Nat.mul_le_mul_right r hr1
    have hLast : 10000*A*(Bs+1) ≤ r := by omega
    exact ⟨by omega, by omega, by omega, hLast.trans hr2⟩
  intro Xm
  let X₂ := max Xm (max N (max (2*U₁+1) ⌈10/η⌉₊))
  have hXm : Xm ≤ X₂ := le_max_left _ _
  have hXN : N ≤ X₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hXU : 2*U₁+1 ≤ X₂ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hXη : 10 ≤ η*(X₂:ℝ) :=
    le_mul_of_ceil_div_le hη
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hDensity : 20*((X₂:ℝ)+N) ≤ η/2*((8*c₁ : ℕ)*X₂) := by
    have hXN' : (N:ℝ) ≤ X₂ := by exact_mod_cast hXN
    have hcη' : (40:ℝ) ≤ 4*(η*c₁) := by linarith only [hcη]
    have hSlope := mul_le_mul_of_nonneg_right hcη' (Nat.cast_nonneg (α := ℝ) X₂)
    push_cast
    nlinarith only [hXN', hSlope]
  let q₂ := X₂+N+2
  have hq₂ : X₂+N+2 ≤ 8*c₁*q₂ := by
    exact Nat.le_mul_of_pos_left _ (by positivity)
  let Q := 2*nH+1
  let P : ℕ := 3^(2*nH)
  let Sc := 4*(N+1) + 8*c₁*(q₂+2*P) + (U₁+o₀)
  let Bc := max (Sc+1) (max ⌈2*(Sc:ℝ)/ρ₂⌉₊ ⌈200000*(c₁:ℝ)*Q*P*X₁⌉₊)
  have hBc : Sc+1 ≤ Bc := le_max_left _ _
  have hBc' : 200000*(c₁:ℝ)*Q*P*X₁ ≤ Bc :=
    Nat.ceil_le.1 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hLoss : (Sc:ℝ)/Bc + 4/ℓ ≤ ρ₂ := by
    have hSc := le_mul_of_ceil_div_le (a := 2*(Sc:ℝ)) hρ
      (le_trans (le_max_left _ _) (le_max_right _ _) : ⌈2*(Sc:ℝ)/ρ₂⌉₊ ≤ Bc)
    have hCoin := le_mul_of_ceil_div_le (a := 8) hρ (le_max_right 3 _)
    have hBc0 : (0:ℝ) < Bc := Nat.cast_pos.2 (by omega)
    have hℓ0 : (0:ℝ) < ℓ := Nat.cast_pos.2 (by omega)
    have hSite : (Sc:ℝ)/Bc ≤ ρ₂/2 := by
      apply (div_le_iff₀ hBc0).2
      linarith only [hSc]
    have hCoin' : (4:ℝ)/ℓ ≤ ρ₂/2 := by
      apply (div_le_iff₀ hℓ0).2
      linarith only [hCoin]
    linarith only [hSite, hCoin']
  refine ⟨X₂, q₂, Sc, Bc, hXm, hq₂, by omega, hXη, hDensity, le_rfl, hBc, ?_⟩
  let B₀ := 20 + ℓ + (N+3) + (U₁+o₀+6) +
    8*(8*c₁*(q₂+50*(Q*(2*P+1))+2)) + 4096000*A + ⌈1/X₁⌉₊
  refine ⟨B₀, ?_⟩
  intro b' T' H hb hT hTo hH nF nP hnF hnP
  dsimp only [B₀] at hb
  have hb20 : 20 ≤ b' := by omega
  have hbℓ : ℓ ≤ b' := by omega
  have hbN : N+3 ≤ b' := by omega
  have hbU : U₁+o₀+6 ≤ b' := by omega
  have hbF : 8*(8*c₁*(q₂+50*(Q*(2*P+1))+2)) ≤ b' := by omega
  have hbA : 4096000*A ≤ b' := by omega
  have hbX : 1 ≤ X₁*b' := le_mul_of_ceil_div_le hX₁ (by omega)
  have hCeil := contact_ceil_le hbX
  let core := 8*c₁*(q₂+50*(nF+Q*((2*nP+2)*P+1))+2)
  have hCore : 4*core ≤ b' := frozen_budget hc hX₁ hBc' hnF hnP hCeil hbF
  let Dm := b'/2
  obtain ⟨NB, hFit, hLink⟩ :=
    choose_NB hBs hCore (show Dm = b'/2 from rfl) hb20
      (collision_budget hX₁ hBs' hbA hCeil)
  let X₃ := 2*Dm+N+1
  have hUb : b' ≤ u*b' := Nat.le_mul_of_pos_left _ hu
  have hH' : 20*(u*b')+2*T' = H := by simpa only [Nat.mul_assoc] using hH
  have hLong := long_contact_budget hρ1 hX₁ hX₁u hbU
  refine ⟨Dm, NB, X₃, le_rfl, ?_, ?_, ?_, hFit, hLink, ?_, hLong, hbℓ,
    ?_, ?_, ?_, ?_, hLoss⟩
  all_goals dsimp only [Dm, X₃]; omega

end LargeTrees.LongChains
