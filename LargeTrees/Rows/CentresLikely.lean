import LargeTrees.Rows.Centres

/-!
# Uniform positions are good centres
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour Filter
open scoped Classical

variable {C I : Type} [Fintype C] [Fintype I] [DecidableEq I] {m : ℕ}

theorem Centres.weaken {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {L p l r : ℕ} {ε ε' c : ℝ}
    (h : Centres u θ G L p l r ε c) (he : ε ≤ ε') : Centres u θ G L p l r ε' c :=
  { h with pt := fun j hj a => (h.pt j hj a).trans he }

/-- Numerical conditions for large `N`. -/
theorem large_enough {κ B β ε₀ K : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : 0 < B) (hβ : 0 < β) (hε : 0 < ε₀) (l : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 2 * B * ((l+4 : ℕ) * log ((m+1 : ℕ) : ℝ)) ≤ ((m+1 : ℕ) : ℝ)^(κ/3) ∧
      ((m+1 : ℕ) : ℝ)^(-(κ/3)) ≤ min (1/2) (min β (β^l/6)) ∧ K * 2 / ((m+1 : ℕ) : ℝ) ≤ ε₀ ∧
      1 / ((m+1 : ℕ) : ℝ) ≤ ((m+1 : ℕ) : ℝ)^(-(κ/3)) := by
  have hk : 0 < κ/3 := by positivity
  have hN : Tendsto (fun m : ℕ => ((m+1 : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hc : (0:ℝ) < 1 / (2 * B * (l+4 : ℕ)) := by positivity
  have h1 := hN.eventually ((isLittleO_log_rpow_atTop hk).bound hc)
  have h2 := hN.eventually ((tendsto_rpow_neg_atTop hk).eventually_le_const (show (0:ℝ) < min (1/2) (min β (β^l/6)) by positivity))
  have h3 : ∀ᶠ m : ℕ in atTop, K * 2 / ((m+1 : ℕ) : ℝ) ≤ ε₀ := (hN.const_div_atTop (K*2)).eventually_le_const hε
  obtain ⟨m₀, h⟩ := eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨h4, h5, h6⟩ := h m hm
  have hN1 : (1:ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  refine ⟨?_, h5, h6, ?_⟩
  · rw [norm_of_nonneg (log_nonneg hN1), norm_of_nonneg (rpow_nonneg (by linarith) _), div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity)] at h4
    linarith
  · rw [one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- **Uniform positions are good centres** when no site has more than the share `B m^(-κ)` of its group. -/
theorem centres_likely {κ B β ε₀ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : 0 < B) (hβ : 0 < β) (hε : 0 < ε₀) {p l : ℕ}
    (hp : 6 ≤ κ * p) (hl : p ≤ l) (L : ℕ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ r : ℕ, β * (m+1 : ℕ) ≤ r →
      ∀ (I C : Type) [Fintype I] [DecidableEq I] [Fintype C] (θ : C → ℝ) (σ : C → I) (G : ℕ → Finset I), (∀ c, 0 ≤ θ c) →
      (∀ j < L, ∑ i ∈ G j, tw θ σ i = 1) → (∀ i < L, ∀ j < i, Disjoint (G j) (G i)) →
      (∀ j < L, ∀ i ∈ G j, tw θ σ i ≤ B * ((m+1 : ℕ) : ℝ)^(-κ)) →
      prob (product fun _ : I => unif m) (fun a => ¬ (Centres (fun c => a (σ c)) θ (fun j => cps σ (G j)) L p (l+1) r
        (2 * ((m+1 : ℕ) : ℝ)^(-(κ/3))) (β^l/2) ∧ Upp (fun c => a (σ c)) θ (fun j => cps σ (G j)) L p)) ≤ ε₀ := by
  obtain ⟨m₀, h₀⟩ := large_enough (K:=L*L + L*(l+1 : ℕ) + 3*L) hκ hκ1 hB hβ hε l
  refine ⟨m₀, fun m hm r hr I C _ _ _ θ σ G hθ h1 hd hw => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h₀ m hm
  set N : ℝ := ((m+1 : ℕ) : ℝ) with hNd
  have hN1 : (1:ℝ) ≤ N := by rw [hNd]; exact_mod_cast Nat.succ_pos m
  have hN : 0 < N := by linarith
  set δ := N^(-(κ/3))
  have hδ : 0 < δ := rpow_pos_of_pos hN _
  obtain ⟨b1, b2, b3⟩ := (le_min_iff.1 a2).imp_right le_min_iff.1
  let V := B * N^(-κ)
  let Λ := (l+4 : ℕ) * log N
  have hV : 0 < V := mul_pos hB (rpow_pos_of_pos hN _)
  have hΛ : 0 ≤ Λ := mul_nonneg (Nat.cast_nonneg _) (log_nonneg hN1)
  have ht (i) : 0 ≤ tw θ σ i := sum_nonneg fun c _ => by split; exact hθ c; exact le_rfl
  have h2 : ∀ j < L, ∑ i ∈ G j, (tw θ σ i)^2 ≤ V := fun j hj => by
    calc ∑ i ∈ G j, (tw θ σ i)^2 ≤ ∑ i ∈ G j, V * tw θ σ i := sum_le_sum fun i hi => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hw j hj i hi) (ht i)
      _ = V := by rw [← mul_sum, h1 j hj, mul_one]
  -- the deviation is at most `δ`
  have hρ : √(2*V*Λ) ≤ δ := by
    refine sqrt_le_iff.2 ⟨hδ.le, ?_⟩
    have e1 : δ^2 = N^(-κ) * N^(κ/3) := by
      rw [← rpow_natCast δ 2, ← rpow_mul hN.le, ← rpow_add hN]
      congr 1; push_cast; ring
    rw [e1]
    have := mul_le_mul_of_nonneg_left a1 (rpow_nonneg hN.le (-κ))
    refine le_trans (le_of_eq ?_) this
    simp only [V, Λ]
    ring
  have hρ0 := sqrt_nonneg (2*V*Λ)
  have hpw : δ^p ≤ 1/2/N := by
    have h3 : δ^p ≤ 1/N * (1/N) := by
      rw [← rpow_natCast δ p, ← rpow_mul hN.le, one_div, ← rpow_neg_one, ← rpow_add hN]
      exact rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    have h4 := mul_le_mul_of_nonneg_right (a4.trans b1) (one_div_pos.2 hN).le
    exact h3.trans (h4.trans_eq (by ring))
  have hp2 : √(2*V*Λ)^p ≤ 1/2/N := (pow_le_pow_left₀ hρ0 hρ p).trans hpw
  have hp1 : √(2*V*Λ)^p ≤ 1/N := hp2.trans (div_le_div_of_nonneg_right (by norm_num) hN.le)
  have hp0 : 1 ≤ p := Nat.one_le_iff_ne_zero.2 fun h => by rw [h, Nat.cast_zero, mul_zero] at hp; linarith
  refine le_trans ?_ ((prob_tests (m:=m) (L:=L) (l:=l+1) (r:=r) ht hV hΛ h1 h2 hd).trans ?_)
  · simp only [Place.prob_eq]
    refine mono _ fun a => ?_
    split
    next h =>
      rw [if_pos fun h' => h ?_]
      refine ⟨(centres_of (p:=p) (μ:=β) h' hθ h1 hd hρ0 (hρ.trans b1) hp1 hβ.le ?_ ?_).weaken (by linarith), upp_of h' hθ h1 hρ0 (hρ.trans b1) hp0 hp2⟩
      · rw [le_div_iff₀ hN]
        nlinarith
      · have c1 : √(2*V*Λ)^l ≤ 1/N := (pow_le_pow_of_le_one hρ0 (by linarith) hl).trans hp1
        have c2 : √(2*V*Λ)^l + 2/N ≤ 3/N := by
          rw [show 3/N = 1/N + 2/N by ring]; linarith
        refine (mul_le_mul (hρ.trans b3) c2 (by positivity) (by positivity)).trans (le_of_eq ?_)
        ring
    next => split <;> norm_num
  · have e1 : exp (-Λ) = 1 / N^(l+4) := by
      rw [exp_neg, one_div]
      congr 1
      rw [show Λ = log (N^(l+4)) by rw [log_pow], exp_log (by positivity)]
    rw [e1]
    have hNk {j k : ℕ} (h : j ≤ k) : N^j ≤ N^k := pow_le_pow_right₀ hN1 h
    have d1 : L*N*(L*N) ≤ L*L*N^(l+3) := by
      have := mul_le_mul_of_nonneg_left (hNk (show 2 ≤ l+3 by omega)) (show (0:ℝ) ≤ L*L by positivity)
      linarith only [this, show (L:ℝ)*N*(L*N) = L*L*N^2 by ring]
    have d2 : L*N^(l+1+1)*((l+1 : ℕ)*N) = L*(l+1 : ℕ)*N^(l+3) := by ring
    have d3 : (L:ℝ)*(2*m+1 : ℕ) ≤ 2*L*N^(l+3) := by
      have h3 : ((2*m+1 : ℕ):ℝ) ≤ 2*N := by rw [hNd]; push_cast; linarith
      have h4 := hNk (show 1 ≤ l+3 by omega)
      rw [pow_one] at h4
      have h5 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 zero_le_two)) (Nat.cast_nonneg (α:=ℝ) L)
      linarith only [h5]
    have d4 : L*N ≤ L*N^(l+3) := by
      have h4 := hNk (show 1 ≤ l+3 by omega)
      rw [pow_one] at h4
      exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    have d5 : L*N*(L*N) + L*N^(l+1+1)*((l+1 : ℕ)*N) + L*(2*m+1 : ℕ) + L*N ≤ (L*L + L*(l+1 : ℕ) + 3*L)*N^(l+3) := by
      rw [add_mul, add_mul]
      linarith only [d1, d2, d3, d4]
    refine (mul_le_mul_of_nonneg_right d5 (by positivity)).trans (le_trans (le_of_eq ?_) a3)
    rw [show l+4 = (l+3)+1 by ring, pow_succ]
    field_simp
    ring

end LargeTrees.Rows
