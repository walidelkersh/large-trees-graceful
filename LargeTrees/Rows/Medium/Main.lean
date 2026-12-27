import LargeTrees.Rows.Medium.ExactTiling
import LargeTrees.Rows.Medium.Fit
import LargeTrees.Rows.Medium.LikelyDraw

/-!
# Medium piles: every small edit of a typical draw is tiled
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour
open scoped Classical

/-- `1/W` is small when `W` is a sum of large terms. -/
theorem inv_small {W a : ℝ} (hW : 0 < W) (h : a ≤ W) : 1/W * a ≤ 1 := by
  rw [one_div, inv_mul_le_iff₀ hW, mul_one]; exact h

set_option maxHeartbeats 4000000 in
/-- **Theorem 2.** With high probability every small balanced edit of the draw is tiled exactly. -/
theorem med_rows {κ q K : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) (hK : 0 ≤ K) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ ν : ℝ, 0 < ν ∧ ∀ ε₀ : ℝ, 0 < ε₀ →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ J : ℕ, ξ * m ≤ J → (J:ℝ) ≤ τ^2 * m → ∀ (pd : ℕ → ℝ) (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop),
      Marks m J q τ K pd P sel → ∀ (I C : Type) [Fintype I] [DecidableEq I] [Fintype C] (σ : C → I),
      (∀ i, ((univ.filter fun c => σ c = i).card : ℝ) ≤ ((m+1 : ℕ) : ℝ)^(1-κ)) →
      (Fintype.card C : ℝ) ≤ q * ((m+1 : ℕ) : ℝ) → (1 - τ^2) * (q * ((m+1 : ℕ) : ℝ)) ≤ (Fintype.card C : ℝ) →
      prob (Place.both (product fun _ : I => unif m) (product P)) (fun z => ¬ ∀ (C' : Type) [Fintype C'] (ι : C' → C) (Uc : C → Prop) (X : Finset (Nm m)),
        MEd (fun c => z.1 (σ c)) ι J ρ ν (drawn sel z.2) X Uc → (ME X : Finset (Md C' m)).val ∈ (med fun c' => z.1 (σ (ι c'))).T) ≤ ε₀ := by
  -- path length and weights
  obtain ⟨p', hp'⟩ := exists_nat_ge (6/κ)
  rw [div_le_iff₀ hκ, mul_comm] at hp'
  obtain ⟨l, hl⟩ : ∃ l, l = 2*p' + 3 := ⟨_, rfl⟩
  obtain ⟨β, hβ, m₁, h₁⟩ := size_ex (l:=l) (by omega)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2*l+1 := ⟨_, rfl⟩
  have hl0 : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by omega)
  have hL1 : 1 ≤ L := by rw [hL]; linarith only [hl0]
  have hL0 : 0 < L := by linarith only [hL1]
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = q/(2*L) := ⟨_, rfl⟩
  have hg0 : 0 < g₁ := by rw [hg₁]; positivity
  have hg1 : g₁ ≤ 1 := by rw [hg₁, div_le_one (by positivity)]; linarith only [hq1, hL1]
  have hgL : L * g₁ = q/2 := by rw [hg₁]; field_simp; ring
  obtain ⟨cl, hcl⟩ : ∃ cl, cl = g₁ * (q/2)^5 / 100 := ⟨_, rfl⟩
  have hcl0 : 0 < cl := by rw [hcl]; positivity
  have hcl1 : cl ≤ 1 := by
    have h1 : (q/2)^5 ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [hq1])
    have h2 : g₁ * (q/2)^5 ≤ 1 := mul_le_one₀ hg1 (by positivity) h1
    rw [hcl]; linarith only [h2]
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = (q/2)^(2*l) * (β^(l-1)/2) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c₁ := by rw [hc₁]; positivity
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = 2/g₁ := ⟨_, rfl⟩
  have hT0 : 0 < T₀ := by rw [hT₀]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = 2 + 8*l*T₀/(c₁/2) := ⟨_, rfl⟩
  have hB0 : 0 ≤ 8*l*T₀/(c₁/2) := by positivity
  have hB1 : 2 ≤ B := by rw [hB]; linarith only [hB0]
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = cl/40 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = ((10+B+6)*(2*(10*K+25)) + 2*(22*K+55))/γ * stab (γ^2) (solC γ B) := ⟨_, rfl⟩
  refine ⟨min (1/(10*(K+1))) (1/(4*q^2*|A|+1)), by positivity, fun τ ht hτ => ?_⟩
  have hs : 100*(K+1)^2*τ^2 ≤ 1 := by
    have h1 := hτ.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (τ*(10*(K+1)))^2 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith only [h2, show (τ*(10*(K+1)))^2 = 100*(K+1)^2*τ^2 by ring]
  have hAτ : ((10+B+6)*(2*((10*K+25)*τ^2)) + 2*((22*K+55)*τ^2))/γ * stab (γ^2) (solC γ B) ≤ τ/(4*q^2) := by
    have h1 := hτ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : A * τ ≤ |A| * τ := mul_le_mul_of_nonneg_right (le_abs_self A) ht.le
    have h3 : ((10+B+6)*(2*((10*K+25)*τ^2)) + 2*((22*K+55)*τ^2))/γ * stab (γ^2) (solC γ B) = A*τ*τ := by rw [hA]; ring
    rw [h3, le_div_iff₀ (by positivity)]
    have h4 : A*τ*(4*q^2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 4*q^2 by positivity); linarith only [this, h1, ht]
    calc A*τ*τ*(4*q^2) = A*τ*(4*q^2)*τ := by ring
      _ ≤ 1*τ := mul_le_mul_of_nonneg_right h4 ht.le
      _ = τ := one_mul τ
  have hτ1 := (small_tau hK hs).1
  have hτ2 : τ^2 ≤ 1/100 := by nlinarith only [hτ1, ht]
  have hτ0 : 0 < τ^2 := by positivity
  -- the density of edits
  obtain ⟨V, hV⟩ : ∃ V, V = 4/q^2 + 16/(q^2*τ^3) := ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hV]; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = 2*V/τ^2 + 8/cl + 72*l/(g₁*c₁) := ⟨_, rfl⟩
  have w1 : 0 < 2*V/τ^2 := by positivity
  have w2 : 0 < 8/cl := by positivity
  have w3 : 0 < 72*l/(g₁*c₁) := by positivity
  have hW0 : 0 < W := by rw [hW]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1/W := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have r1 : ρ * V ≤ τ^2/2 := by
    have h1 := inv_small (a:=2*V/τ^2) hW0 (by rw [hW]; linarith only [w2, w3])
    rw [← hρ, mul_div_assoc', div_le_one hτ0] at h1; linarith only [h1]
  have r2 : 8*ρ ≤ cl := by
    have h1 := inv_small (a:=8/cl) hW0 (by rw [hW]; linarith only [w1, w3])
    rw [← hρ, mul_div_assoc', div_le_one hcl0] at h1; linarith only [h1]
  have r3 : 72*l*ρ ≤ g₁*c₁ := by
    have h1 := inv_small (a:=72*l/(g₁*c₁)) hW0 (by rw [hW]; linarith only [w1, w2])
    rw [← hρ, mul_div_assoc', div_le_one (by positivity)] at h1; linarith only [h1]
  refine ⟨ρ, hρ0, fun ξ hξ hξ1 => ?_⟩
  -- the density of rejected copies
  obtain ⟨Bw, hBw⟩ : ∃ Bw, Bw = 2/q^2 + 2/(q^2*τ^3*ξ) := ⟨_, rfl⟩
  have hBw0 : 0 < Bw := by rw [hBw]; positivity
  obtain ⟨W', hW'⟩ : ∃ W', W' = 1/ρ + 4/(cl*ξ) + 8*Bw/τ^2 + 6*L/g₁ := ⟨_, rfl⟩
  have v1 : 0 < 1/ρ := by positivity
  have v2 : 0 < 4/(cl*ξ) := by positivity
  have v3 : 0 < 8*Bw/τ^2 := by positivity
  have v4 : 0 < 6*L/g₁ := by positivity
  have hW'0 : 0 < W' := by rw [hW']; positivity
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 1/W' := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; positivity
  have n1 : ν ≤ ρ := by
    have h1 := inv_small (a:=1/ρ) hW'0 (by rw [hW']; linarith only [v2, v3, v4])
    rw [← hν, mul_one_div, div_le_one hρ0] at h1; exact h1
  have n2 : 4*ν ≤ cl*ξ := by
    have h1 := inv_small (a:=4/(cl*ξ)) hW'0 (by rw [hW']; linarith only [v1, v3, v4])
    rw [← hν, mul_div_assoc', div_le_one (by positivity)] at h1; linarith only [h1]
  have n3 : 8*ν*Bw ≤ τ^2 := by
    have h1 := inv_small (a:=8*Bw/τ^2) hW'0 (by rw [hW']; linarith only [v1, v2, v4])
    rw [← hν, mul_div_assoc', div_le_one hτ0] at h1; linarith only [h1]
  have n4 : 6*L*(ν/g₁) ≤ 1 := by
    have h1 := inv_small (a:=6*L/g₁) hW'0 (by rw [hW']; linarith only [v1, v2, v3])
    rw [← hν] at h1; calc 6*L*(ν/g₁) = ν*(6*L/g₁) := by ring
      _ ≤ 1 := h1
  refine ⟨ν, hν0, fun ε₀ hε => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = cl^2/4 * ξ := ⟨_, rfl⟩
  have hgg : 0 < g := by rw [hg]; positivity
  have hcl2 : cl^2 ≤ cl := by rw [sq]; exact mul_le_of_le_one_left hcl0.le hcl1
  have hgc : g ≤ cl^2/4 := by rw [hg]; exact mul_le_of_le_one_right (by positivity) hξ1
  have hκ3 : 0 < κ/3 := by positivity
  obtain ⟨m₂, h₂⟩ := typ_likely (κ:=κ) (q:=q) (K:=K) (τ:=τ) (ξ:=ξ) (β:=β) (g₁:=g₁) (ε₀:=ε₀) (p':=p') (l:=l-1) hκ hκ1 hq hq1 hK ht hs hξ hξ1 hβ hg0 hg1 hp'
    (by omega) (by omega) hε
  obtain ⟨m₃, h₃⟩ := med_exact (B:=B) (γ:=γ) (B₁:=6) (Bw:=Bw) (r₀:=τ/(4*q^2)) (ξ:=ξ) (ε₁:=(10*K+25)*τ^2) (e₃:=(22*K+55)*τ^2) (c₁:=c₁/2) (g:=g) (κ:=κ/3)
    (D:=4) (T₀:=T₀) (l:=l) (by linarith only [hB1]) hγ0 (by rw [hγ]; linarith only [hcl1]) (by norm_num) hBw0.le (by positivity) hξ hξ1 (by positivity)
    (by positivity) (by positivity) hgg (by linarith only [hgc, hcl2, hcl1]) hκ3 (by linarith only [hκ1]) (by norm_num) hT0.le (by omega)
    (by rw [hB]; linarith only) hAτ
  obtain ⟨m₄, h₄⟩ := small_pow (κ:=κ/3) (a:=τ^2/(32*Bw)) hκ3 (by positivity)
  obtain ⟨m₅, h₅⟩ := small_pow (κ:=κ/3) (a:=c₁/(144*l)) hκ3 (by positivity)
  obtain ⟨m₆, h₆⟩ := small_pow (κ:=κ) (a:=q/(4*L)) hκ (by positivity)
  obtain ⟨m₇, h₇⟩ := large_nat (a:=2/(τ^3)^2) hξ
  obtain ⟨m₈, h₈⟩ := exists_nat_ge (4*Bw/τ^2 + 100)
  refine ⟨m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇ + m₈, fun m hm J hJ hJτ pd 𝒜 _ P sel hM I C _ _ _ σ hσ hC hC' => ?_⟩
  have hm8 : 4*Bw/τ^2 + 100 ≤ m := h₈.trans (Nat.cast_le.2 (by omega))
  have v5 : 0 < 4*Bw/τ^2 := by positivity
  have hm100 : (100:ℝ) ≤ m := by linarith only [hm8, v5]
  have hm0 : (0:ℝ) < m := by linarith only [hm100]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith only [hm100])
  have hBm : Bw/m ≤ τ^2/4 := by
    have h1 : 4*Bw/τ^2 ≤ m := by linarith only [hm8]
    rw [div_le_iff₀ hτ0] at h1; rw [div_le_iff₀ hm0]; linarith only [h1]
  have hCf := hM.cfg hq hq1 hK ht hs hm1 (h₇ m (by omega) J hJ)
  have hJ10 : 10 * J ≤ m := by
    have h1 := mul_le_mul_of_nonneg_right hτ2 hm0.le
    exact_mod_cast (show (10:ℝ) * J ≤ m by linarith only [h1, hJτ, hm0])
  obtain ⟨r, lo, hi, Δ, hr, hS⟩ := h₁ m (by omega)
  have a4 := h₄ m (by omega)
  have a5 := h₅ m (by omega)
  have a6 := h₆ m (by omega)
  have e2 := h₂ m (by omega) J hJ hJτ r lo hi Δ hr
  have e3 := h₃ m (by omega)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((m+1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hNm : N = m + 1 := by rw [hN]; push_cast; rfl
  have hN1 : 1 ≤ N := by rw [hNm]; linarith only [hm0]
  have hN0 : 0 < N := by linarith only [hN1]
  have hN2 : N ≤ 2 * m := by rw [hNm]; linarith only [hm100]
  have hmN : (m:ℝ) ≤ N := by rw [hNm]; linarith only
  rw [show l - 1 + 1 = l by omega] at e2
  rw [← hN] at a4 a5 a6 e2 e3 hσ hC hC'
  -- groups
  obtain ⟨Gs, θ, hG⟩ := groups (σ:=σ) (L:=2*l+1) (g:=g₁*N) (M:=N^(1-κ)) (by positivity) (by positivity) hσ (by
    refine le_trans ?_ hC'
    have h1 : N^(1-κ) = N * N^(-κ) := by rw [sub_eq_add_neg, rpow_add hN0, rpow_one]
    have h2 : L * (N * N^(-κ)) ≤ q/4 * N := by
      have := mul_le_mul_of_nonneg_left a6 (show 0 ≤ L * N by positivity)
      calc L * (N * N^(-κ)) = L * N * N^(-κ) := by ring
        _ ≤ L * N * (q/(4*L)) := this
        _ = q/4 * N := by field_simp; ring
    have h3 : ((2*l+1 : ℕ) : ℝ) = L := by rw [hL]; push_cast; rfl
    have h4 : 0 < q * N := by positivity
    have h5 := mul_le_mul_of_nonneg_right hτ2 h4.le
    have h6 : L * (g₁ * N) = q/2 * N := by rw [← mul_assoc, hgL]
    rw [h3, h1, mul_add, h6]; linarith only [h2, h4, h5])
  have e2' := e2 hS pd 𝒜 P sel hM I C σ hσ hC hC' Gs θ hG
  refine (prob_sub _ fun z hT C' _ ι Uc X hE => ?_).trans e2'
  rw [← hcl, ← hc₁] at hT
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = N^(-(κ/3)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hNδ : N^(1-κ/3) = N * δ := by rw [hδ, sub_eq_add_neg, rpow_add hN0, rpow_one]
  rw [← hδ] at a4 a5 e3 hT
  rw [hNδ] at hT
  have hNδ0 : 0 < N * δ := by positivity
  have hO1 : 1 ≤ (q+1) * (N * δ) := by
    have h1 : 1 ≤ N * δ := by rw [← hNδ]; exact one_le_rpow hN1 (by linarith only [hκ1])
    have h2 := mul_nonneg hq.le hNδ0.le
    linarith only [h1, h2]
  have hO2 : (q+1) * (N * δ) ≤ 2 * (N * δ) := mul_le_mul_of_nonneg_right (by linarith only [hq1]) hNδ0.le
  have hO3 : 2 * ((q+1) * (N * δ)) / m ≤ 8 * δ := by
    rw [div_le_iff₀ hm0]
    have := mul_le_mul_of_nonneg_right hN2 hδ0.le
    linarith only [this, hO2]
  rw [le_div_iff₀ (by positivity)] at a4 a5
  have hρV : 4*ρ/q^2 + 8*ρ*(2/(q^2*τ^3)) ≤ τ^2/2 := by
    refine le_trans (le_of_eq ?_) r1
    rw [hV]; ring
  have hρ1 : 0 ≤ 4*ρ*(2/(q^2*τ^3)) := by positivity
  have hk : kq q τ ρ ν ξ ((q+1) * (N * δ)) m ≤ τ^2 := by
    unfold kq
    rw [← hBw]
    have h1 := mul_le_mul_of_nonneg_right hO3 hBw0.le
    rw [add_mul]
    linarith only [h1, a4, n3, hρV, hρ1]
  have hk' : 2*((2/q^2 + 2/(q^2*τ^3*ξ))/m) + 4*ρ/q^2 + 8*ρ*(2/(q^2*τ^3)) ≤ τ^2 := by
    rw [← hBw]; linarith only [hBm, hρV]
  have hfit := hE.fit (γ:=γ) hT hCf hρ0.le hν0.le hξ hξ1 hJ hJ10 hk hk' hcl0 r2 n2 (by rw [hγ]; linarith only)
  -- weights of copies
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = 1/(g₁*N) := ⟨_, rfl⟩
  have ht0 : 0 < t₀ := by rw [ht₀]; positivity
  have hmt : m * t₀ ≤ 1/g₁ := by
    rw [ht₀, mul_one_div, div_le_div_iff₀ (by positivity) hg0, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hmN hg0.le
  obtain ⟨ν', hν'⟩ : ∃ ν', ν' = ν/g₁ := ⟨_, rfl⟩
  have hν'0 : 0 < ν' := by rw [hν']; positivity
  rw [← hν'] at n4
  have hν'1 : 6 * ν' ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hL1 hν'0.le; linarith only [this, n4]
  have hCm : (Fintype.card C : ℝ) ≤ 2 * m := (hC.trans (mul_le_of_le_one_left hN0.le hq1)).trans hN2
  obtain ⟨c₀', hR⟩ := hE.ready (ν':=ν') (t₀:=t₀) (t:=1/2) (g:=g) hT hm1 hρ0.le hν0.le hξ1 hJ hJ10 hcl0 r2 n2 (by omega) (by omega)
    (fun c => by rw [ht₀]; exact hG.le c) ht0.le (fun c hc => by
      rw [hG.eq _ (by omega) c hc, div_div]
      have h1 : ((cps σ (Gs (2*l))).card : ℝ) ≤ 2 * m := (Nat.cast_le.2 (card_le_univ _)).trans hCm
      exact one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) (hG.big _ (by omega))) h1) (by norm_num)
    (by rw [mul_assoc, hν', div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hmt hν0.le) (by linarith only [hν'1])
    (by
      have h1 := one_add_mul_le_pow (a:=-ν') (by linarith only [hν'1]) (2*l+1)
      rw [← sub_eq_add_neg] at h1
      refine le_trans ?_ h1
      have h3 : ((2*l+1 : ℕ) : ℝ) = L := by rw [hL]; push_cast; rfl
      rw [h3]; linarith only [n4])
    (by
      have h1 : (2*ρ+ν) * (m*t₀) ≤ 3*ρ * (1/g₁) := mul_le_mul (by linarith only [n1]) hmt (by positivity) (by positivity)
      have h2 : 18*l*ρ*(1/g₁) ≤ c₁/4 := by
        rw [mul_one_div, div_le_iff₀ hg0]; linarith only [r3]
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 6*l by positivity)
      linarith only [h2, h3])
    (by linarith only [a5]) (by
      rw [hg]
      have := mul_le_mul_of_nonneg_right (show cl^2/4 ≤ cl/2 by linarith only [hcl2, hcl0]) hξ.le
      exact this) (by linarith only [hgc, hcl2]) (by linarith only [hgc])
  have hinv : (1 - ν')⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith only [hν'1]) (by norm_num)]; linarith only [hν'1]
  have hinv0 : 0 ≤ (1 - ν')⁻¹ := inv_nonneg.2 (by linarith only [hν'1])
  refine e3 C' (fun c => z.1 (σ (ι c))) _ _ p' r J _ c₀' ((q+1) * (N * δ)) lo hi Δ (ME X) (wt m J q τ (1 + (2*K+5)*τ^2) pd) ?_ hO1 (by linarith only [hO2, hNδ0]) (fun a => ?_)
    hR.cen hS (by omega) (mul_nonneg hinv0 (by positivity)) ?_ (fun c => (hR.le c).trans ?_) ME_pc hJ hR.k₀ hR.k₁ hR.long (hBw ▸ hfit)
  · have h1 : (Fintype.card C' : ℝ) ≤ Fintype.card C := Nat.cast_le.2 (Fintype.card_le_of_injective ι hE.kept.inj)
    have h2 := mul_le_mul_of_nonneg_right hB1 hm0.le
    linarith only [h1, hCm, h2]
  · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn ι (fun c hc => ?_) hE.kept.inj.injOn)) (hT.load.occ a)
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hc)).2⟩)
  · have := mul_le_mul_of_nonneg_right hinv (show 0 ≤ 2*δ by positivity)
    linarith only [this]
  · rw [ht₀, hT₀, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hmN (show 0 ≤ 2*g₁ by positivity)
    linarith only [this]

end LargeTrees.Rows
