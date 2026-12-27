import Mathlib

/-!
# Constants for the tiling of a medium pile
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function

theorem small_pow {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ((m+1 : ℕ) : ℝ)^(-κ) ≤ a := by
  have h1 := (tendsto_rpow_neg_atTop hκ).comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds ha))
  exact ⟨m₀, fun m hm => (h m hm).le⟩

theorem small_log {κ a x : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hx : 1 ≤ x) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ((m+1 : ℕ) : ℝ)^(-κ) * (Real.log (x * ((m+1 : ℕ) : ℝ)) + 1) ≤ a := by
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  obtain ⟨m₀, h⟩ := small_pow (κ:=κ/2) (a:=a/(Real.log x + 1 + 2/κ)) (by positivity) (by positivity)
  refine ⟨m₀, fun m hm => ?_⟩
  have h1 := h m hm
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((m+1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.succ_pos m
  have hN0 : 0 < N := by linarith only [hN1]
  rw [← hN] at h1 ⊢
  have h2 : Real.log N ≤ N^(κ/2) / (κ/2) := Real.log_le_rpow_div hN0.le (by positivity)
  have h3 : N^(-κ) = N^(-(κ/2)) * N^(-(κ/2)) := by rw [← rpow_add hN0]; congr 1; ring
  have h4 : N^(-(κ/2)) * N^(κ/2) = 1 := by rw [← rpow_add hN0, neg_add_cancel, rpow_zero]
  have h5 : N^(-(κ/2)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [hκ])
  have h6 : 0 < N^(-(κ/2)) := by positivity
  rw [Real.log_mul (by linarith only [hx]) hN0.ne', h3, mul_assoc]
  have h7 : N^(-(κ/2)) * (Real.log x + Real.log N + 1) ≤ Real.log x + 1 + 2/κ := by
    have e1 := mul_le_mul_of_nonneg_left h2 h6.le
    have e2 : N^(-(κ/2)) * (N^(κ/2) / (κ/2)) = 2/κ := by rw [← mul_div_assoc, h4]; field_simp
    have e3 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ Real.log x + 1)
    linarith only [e1, e2, e3]
  have h8 : 0 < Real.log x + 1 + 2/κ := by positivity
  calc _ ≤ N^(-(κ/2)) * (Real.log x + 1 + 2/κ) := mul_le_mul_of_nonneg_left h7 h6.le
    _ ≤ a := (le_div_iff₀ h8).1 h1

/-- Sum of the terms in the condition of the reserve. -/
def kR (l : ℕ) (T₀ : ℝ) : ℝ := 20844 * (9*T₀ + 27) + 54 + 6 * (l * (18 + 20844*T₀))

set_option maxHeartbeats 1000000 in
/-- **Choice of constants.** -/
theorem consts {B g c₁ γ ξ ε₁ e₃ Bw T₀ : ℝ} {l : ℕ} (hB : 1 ≤ B) (hg : 0 < g) (hg1 : g ≤ 1) (hc₁ : 0 < c₁) (hγ : 0 < γ) (hξ : 0 < ξ) (hε : 0 < ε₁)
    (he : 0 < e₃) (hBw : 0 ≤ Bw) (hT : 0 ≤ T₀) (hl : 3 ≤ l) :
    ∃ (σ ca c₂ ω z η : ℝ) (ν : Fin 3 → ℝ), (0 < σ ∧ 0 < ca ∧ 0 < c₂ ∧ 0 < ω ∧ 0 < z ∧ 0 < η ∧ (∀ p, 0 ≤ ν p) ∧ ∑ p, ν p ≤ 1) ∧
      (12 * l * σ ≤ c₁ ∧ 2 * σ ≤ γ ∧ σ ≤ γ * ξ ∧ Bw * σ ≤ ε₁ ∧ 2 * B * (Bw * σ) ≤ e₃) ∧
      ((ν 1 * (6*B+4) + η) + (ν 2 * (6*B+4) + η) ≤ ω ∧ 22002 * (ν 1 * (6*B+4) + η) ≤ ν 2 * g - η ∧ c₂ + l * (6*ω) ≤ ν 0 ^ (2*l) * c₁ - η ∧
        ca + ω + ca/2 ≤ ν 0 ^ 2 * g - η ∧ 2 * ca ≤ ν 0 ^ 2 * g - η ∧ z ≤ ν 1 ^ 3 * g - η ∧ z ≤ ν 1 * (6*B+4) + η) ∧
      (5 + 6*l) * (ω * kR l T₀ / (ca * ca * c₂^2)) ≤ 1/4 ∧ (ν 0 * (6*B+4) + η) + ω + 20844 * ω * (5 + 6*l) * (2 + T₀) ≤ σ := by
  have hB0 : 0 < B := by linarith only [hB]
  have hl0 : (3:ℝ) ≤ l := by exact_mod_cast hl
  have hl1 : (0:ℝ) < l := by linarith only [hl0]
  have hkR : 0 < kR l T₀ := by unfold kR; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 6*B+4 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hA1 : 1 ≤ A := by rw [hA]; linarith only [hB]
  rw [← hA]
  -- the budget
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = min (c₁/(12*l)) (min (γ/2) (min (γ*ξ) (min (ε₁/(Bw+1)) (e₃/(2*B*(Bw+1)))))) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have s1 : σ ≤ c₁/(12*l) := by rw [hσ]; exact min_le_left _ _
  have s2 : σ ≤ γ/2 := by rw [hσ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have s3 : σ ≤ γ*ξ := by rw [hσ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have s4 : σ ≤ ε₁/(Bw+1) := by rw [hσ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s5 : σ ≤ e₃/(2*B*(Bw+1)) := by rw [hσ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  clear hσ
  rw [le_div_iff₀ (by positivity)] at s1 s4 s5
  -- the gadgets
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℝ, n₀ = min (1/4) (σ/(8*A)) := ⟨_, rfl⟩
  have n0 : 0 < n₀ := by rw [hn₀]; exact lt_min (by norm_num) (by positivity)
  have n1 : n₀ ≤ 1/4 := by rw [hn₀]; exact min_le_left _ _
  have n2 : n₀ ≤ σ/(8*A) := by rw [hn₀]; exact min_le_right _ _
  clear hn₀
  rw [le_div_iff₀ (by positivity)] at n2
  obtain ⟨ca, hca⟩ : ∃ ca : ℝ, ca = n₀^2*g/4 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = n₀^(2*l)*c₁/4 := ⟨_, rfl⟩
  have ca0 : 0 < ca := by rw [hca]; positivity
  have c20 : 0 < c₂ := by rw [hc₂]; positivity
  -- the reserve
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = min (ca/2) (min (c₂/(6*l)) (min (σ/8) (min (ca*ca*c₂^2/(4*(5+6*l)*kR l T₀)) (σ/(4*20844*(5+6*l)*(2+T₀)))))) := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω]; exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have w1 : ω ≤ ca/2 := by rw [hω]; exact min_le_left _ _
  have w2 : ω ≤ c₂/(6*l) := by rw [hω]; exact (min_le_right _ _).trans (min_le_left _ _)
  have w3 : ω ≤ σ/8 := by rw [hω]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have w4 : ω ≤ ca*ca*c₂^2/(4*(5+6*l)*kR l T₀) := by rw [hω]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have w5 : ω ≤ σ/(4*20844*(5+6*l)*(2+T₀)) := by rw [hω]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  clear hω
  rw [le_div_iff₀ (by positivity)] at w2 w4 w5
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℝ, n₂ = min (1/4) (ω/(4*A)) := ⟨_, rfl⟩
  have p0 : 0 < n₂ := by rw [hn₂]; exact lt_min (by norm_num) (by positivity)
  have p1 : n₂ ≤ 1/4 := by rw [hn₂]; exact min_le_left _ _
  have p2 : n₂ ≤ ω/(4*A) := by rw [hn₂]; exact min_le_right _ _
  clear hn₂
  rw [le_div_iff₀ (by positivity)] at p2
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℝ, n₁ = min n₂ (n₂*g/(88008*A)) := ⟨_, rfl⟩
  have q0 : 0 < n₁ := by rw [hn₁]; exact lt_min p0 (by positivity)
  have q1 : n₁ ≤ n₂ := by rw [hn₁]; exact min_le_left _ _
  have q2 : n₁ ≤ n₂*g/(88008*A) := by rw [hn₁]; exact min_le_right _ _
  clear hn₁
  rw [le_div_iff₀ (by positivity)] at q2
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (ω/4) (min (n₂*g/88012) (min (n₁^3*g/2) (min (2*ca) (2*c₂)))) := ⟨_, rfl⟩
  have e0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have e1 : η ≤ ω/4 := by rw [hη]; exact min_le_left _ _
  have e2 : η ≤ n₂*g/88012 := by rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ n₁^3*g/2 := by rw [hη]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η ≤ 2*ca := by rw [hη]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e5 : η ≤ 2*c₂ := by rw [hη]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  clear hη
  have qA : n₁*A ≤ n₂*A := mul_le_mul_of_nonneg_right q1 hA0.le
  have hσB : 0 ≤ Bw*σ := by positivity
  refine ⟨σ, ca, c₂, ω, n₁^3*g/2, η, ![n₀, n₁, n₂], ⟨hσ0, ca0, c20, ω0, by positivity, e0, fun p => ?_, ?_⟩, ⟨?_, ?_, s3, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · fin_cases p
    · exact n0.le
    · exact q0.le
    · exact p0.le
  · rw [Fin.sum_univ_three]
    show n₀ + n₁ + n₂ ≤ 1
    linarith only [n1, p1, q1]
  · linarith only [s1]
  · linarith only [s2]
  · linarith only [s4, hσ0]
  · linarith only [s5, mul_pos hB0 hσ0]
  · show n₁*A + η + (n₂*A + η) ≤ ω
    linarith only [qA, p2, e1]
  · show 22002*(n₁*A + η) ≤ n₂*g - η
    linarith only [q2, e2, mul_pos p0 hg]
  · show c₂ + l*(6*ω) ≤ n₀^(2*l)*c₁ - η
    linarith only [w2, e5, hc₂]
  · show ca + ω + ca/2 ≤ n₀^2*g - η
    linarith only [w1, e4, hca]
  · show 2*ca ≤ n₀^2*g - η
    linarith only [e4, hca]
  · show n₁^3*g/2 ≤ n₁^3*g - η
    linarith only [e3]
  · show n₁^3*g/2 ≤ n₁*A + η
    have h1 : n₁^3 ≤ n₁ := pow_le_of_le_one q0.le (by linarith only [q1, p1]) (by norm_num)
    have h2 : n₁^3*g ≤ n₁*1 := mul_le_mul h1 hg1 hg.le q0.le
    have h3 : n₁*1 ≤ n₁*A := mul_le_mul_of_nonneg_left hA1 q0.le
    have h4 : 0 < n₁^3*g := by positivity
    linarith only [h2, h3, h4, e0]
  · have hd : 0 < ca*ca*c₂^2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hd]
    linarith only [w4]
  · show n₀*A + η + ω + 20844*ω*(5+6*l)*(2+T₀) ≤ σ
    linarith only [n2, e1, w3, w5, hσ0]

end LargeTrees.Rows
