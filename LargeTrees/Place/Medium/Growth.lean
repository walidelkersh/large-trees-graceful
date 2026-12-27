import Graceful.RegionRank
import Graceful.TreeCodeBranch
import LargeTrees.Place.Medium.PlaceCore
import LargeTrees.Rows.Medium.Constants

/-!
# Growth and counting facts for medium piles
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph Function Real RandomTree RandomTree.Prune RandomTree.Colour LargeTrees.Rows LargeTrees.Place.Med
open scoped Classical

theorem Lc_le (m : ℕ) : 0 ≤ Lc m Bool ∧ Lc m Bool ≤ 2 * (log (1000 * ((m:ℝ)+1)) + 1) := by
  have h1 (S : Finset ℤ) : Fintype.card (Tt Bool (Wy m) Bes S) = 1 + (2 * ((m+1)*(m+2)) + 2 * (4 * (6 * S.card))) := by
    have e1 : Fintype.card {x // x ∈ Bes} = 6 := by rw [Fintype.card_coe]; decide
    have e2 : Fintype.card {x // x ∈ S} = S.card := Fintype.card_coe S
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool, Fintype.card_fin, e1, e2]
  have h3 : (Icc (-(6*(m:ℤ))) (6*(m:ℤ))).card = 12*m+1 := by rw [Int.card_Icc]; omega
  have h0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  unfold Lc
  rw [h1, h3]
  push_cast
  refine ⟨log_nonneg (by nlinarith only [h0]), ?_⟩
  have h2 : log (2 * (1 + (2 * (((m:ℝ)+1)*(m+2)) + 2 * (4 * (6 * (12*m+1)))))) ≤ log ((1000 * ((m:ℝ)+1))^2) := log_le_log (by positivity) (by nlinarith only [h0])
  rw [log_pow] at h2
  push_cast at h2
  linarith only [h2]

theorem Lg_one (m : ℕ) : 1 ≤ log (1000 * ((m:ℝ)+1)) + 1 := by
  have h0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have := log_nonneg (by linarith only [h0] : 1 ≤ 1000 * ((m:ℝ)+1))
  linarith only [this]

theorem med_grow {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ((m+1 : ℕ) : ℝ)^(1-κ) * (log (1000 * ((m:ℝ)+1)) + 1)^3 ≤ a * m := by
  obtain ⟨m₀, h⟩ := small_log (κ:=κ/3) (a:=min 1 (a/2)) (x:=1000) (by positivity) (by positivity) (by norm_num)
  refine ⟨m₀ + 1, fun m hm => ?_⟩
  have h1 := h m (by omega)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hN : ((m+1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; rfl
  rw [hN] at h1 ⊢
  have N0 : (0:ℝ) < (m:ℝ) + 1 := by linarith only [hm1]
  obtain ⟨g, hg⟩ : ∃ g, g = log (1000 * ((m:ℝ)+1)) + 1 := ⟨_, rfl⟩
  have g0 : 1 ≤ g := by rw [hg]; exact Lg_one m
  rw [← hg] at h1 ⊢
  have h2 : ((m:ℝ)+1)^(1-κ) = ((m:ℝ)+1) * (((m:ℝ)+1)^(-(κ/3)))^3 := by
    rw [← rpow_natCast, ← rpow_mul N0.le]
    nth_rw 2 [← rpow_one ((m:ℝ)+1)]
    rw [← rpow_add N0]; congr 1; push_cast; ring
  have p0 : 0 < ((m:ℝ)+1)^(-(κ/3)) * g := by positivity
  have h3 : (((m:ℝ)+1)^(-(κ/3)) * g)^3 ≤ a/2 := by
    have e1 : ((m:ℝ)+1)^(-(κ/3)) * g ≤ 1 := h1.trans (min_le_left _ _)
    calc _ ≤ (((m:ℝ)+1)^(-(κ/3)) * g)^1 := pow_le_pow_of_le_one p0.le e1 (by norm_num)
      _ ≤ a/2 := by rw [pow_one]; exact h1.trans (min_le_right _ _)
  calc _ = ((m:ℝ)+1) * (((m:ℝ)+1)^(-(κ/3)) * g)^3 := by rw [h2]; ring
    _ ≤ ((m:ℝ)+1) * (a/2) := mul_le_mul_of_nonneg_left h3 N0.le
    _ ≤ a * m := by have := mul_le_mul_of_nonneg_left hm1 ha.le; linarith only [this]

theorem gmx_bd {s : ℕ} (hs : 1 ≤ s) (E : ℕ) : (gmx s (2*E) : ℝ) ≤ 3 + 4*E + 4 * 2^E / s := by
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have h1 := ro_cover E
  rw [← mul_sum] at h1
  have h2 : ((∑ h ∈ range (2*E), ro h : ℕ) : ℝ) ≤ 256 * 2^E := by exact_mod_cast (show ∑ h ∈ range (2*E), ro h ≤ 256 * 2^E by omega)
  have h3 : ((∑ i ∈ range (2*E), (2 + ro i / (80*s)) : ℕ) : ℝ) ≤ ∑ i ∈ range (2*E), (2 + (ro i : ℝ) / (80*s)) := by
    push_cast
    refine sum_le_sum fun i _ => add_le_add_left ?_ _
    exact Nat.cast_div_le.trans (by push_cast; exact le_rfl)
  have h3' : ∑ i ∈ range (2*E), (2 + (ro i : ℝ) / (80*s)) = 4*E + (∑ i ∈ range (2*E), (ro i : ℝ)) / (80*s) := by
    rw [sum_add_distrib, sum_const, card_range, ← sum_div, nsmul_eq_mul]; push_cast; ring
  rw [h3'] at h3
  unfold gmx
  have h4 : (∑ i ∈ range (2*E), (ro i : ℝ)) / (80*s) ≤ 4 * 2^E / s := by
    rw [div_le_div_iff₀ (by positivity) hs0]
    push_cast at h2
    have := mul_le_mul_of_nonneg_right h2 hs0.le
    have h5 : (0:ℝ) ≤ 2^E * s := by positivity
    linarith only [this, h5]
  rw [Nat.cast_add]
  push_cast at h3 ⊢
  linarith only [h3, h4]

theorem exp_bd {E m : ℕ} (h : 2^E ≤ m) : (E:ℝ) ≤ 2 * (log (1000 * ((m:ℝ)+1)) + 1) := by
  have h1 : ((2:ℝ)^E) ≤ m := by exact_mod_cast h
  have h2 : (0:ℝ) < 2^E := by positivity
  have h3 : log ((2:ℝ)^E) ≤ log (1000 * ((m:ℝ)+1)) := log_le_log h2 (by linarith only [h1, h2])
  rw [log_pow] at h3
  have h4 : (1/2:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) E)
  linarith only [h3, h5]

/-- One class of four has a quarter of the weight. -/
theorem pick {V : Type} (S : Finset V) (w : V → ℕ) (P Q : V → Prop) : ∃ A ⊆ S, (∀ a ∈ A, ∀ b ∈ A, (P a ↔ P b)) ∧ (∀ a ∈ A, ∀ b ∈ A, (Q a ↔ Q b)) ∧ ∑ a ∈ S, w a ≤ 4 * ∑ a ∈ A, w a := by
  have two (S : Finset V) (P : V → Prop) : ∃ A ⊆ S, (∀ a ∈ A, ∀ b ∈ A, (P a ↔ P b)) ∧ ∑ a ∈ S, w a ≤ 2 * ∑ a ∈ A, w a := by
    have h1 : ∑ a ∈ S.filter P, w a + ∑ a ∈ S.filter (fun a => ¬ P a), w a = ∑ a ∈ S, w a := by convert sum_filter_add_sum_filter_not S P w
    by_cases h : ∑ a ∈ S.filter (fun a => ¬ P a), w a ≤ ∑ a ∈ S.filter P, w a
    · exact ⟨S.filter P, filter_subset _ _, fun a ha b hb => iff_of_true (mem_filter.1 ha).2 (mem_filter.1 hb).2, by omega⟩
    · exact ⟨S.filter fun a => ¬ P a, filter_subset _ _, fun a ha b hb => iff_of_false (mem_filter.1 ha).2 (mem_filter.1 hb).2, by omega⟩
  obtain ⟨A, h1, h2, h3⟩ := two S P
  obtain ⟨A', h4, h5, h6⟩ := two A Q
  exact ⟨A', h4.trans h1, fun a ha b hb => h2 a (h4 ha) b (h4 hb), h5, by omega⟩

theorem tree_col {n : ℕ} {G : SimpleGraph (Fin (n+1))} (ht : G.IsTree) : ∃ col : Fin (n+1) → Bool, ∀ a b, G.Adj a b → col a ≠ col b := by
  obtain ⟨R⟩ := Prune.rooted ht 0
  have key {a b} (h : b ≠ 0) (hp : R.p b = a) : Prune.rank G 0 b = Prune.rank G 0 a + 1 := RandomTree.Shapes.Species.child_depth_eq ht (RandomTree.Shapes.child_iff.2 ⟨h, hp⟩)
  refine ⟨fun a => decide (Prune.rank G 0 a % 2 = 0), fun a b h => ?_⟩
  have h1 : Prune.rank G 0 a = Prune.rank G 0 b + 1 ∨ Prune.rank G 0 b = Prune.rank G 0 a + 1 := by
    rcases R.all h with h2 | h2
    · by_cases h3 : a = 0
      · exact absurd h (by rw [← h2, h3, R.top]; exact G.loopless 0)
      · exact .inl (key h3 h2)
    · by_cases h3 : b = 0
      · exact absurd h (by rw [← h2, h3, R.top]; exact G.loopless 0)
      · exact .inr (key h3 h2)
  intro h2
  have h3 := decide_eq_decide.1 h2
  omega

/-- The spread bound of the core placement is of lower order. -/
theorem Rel_le {W M c₁ K ℓ Lg a φ μ : ℝ} (hW : 1 ≤ W) (hLg : 1 ≤ Lg) (ℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 2 * Lg) (hg : W * Lg^3 ≤ a * μ) (φ0 : 0 < φ) (μ0 : 0 < μ) (hc : φ * μ ≤ c₁) (hM : M ≤ μ) (K0 : 0 ≤ K) :
    Rel W M c₁ K ℓ ≤ (42 + 40/φ) * (a * μ) + 80 * K / φ := by
  have c0 : 0 < c₁ := lt_of_lt_of_le (by positivity) hc
  have h1 : M * (1/c₁) ≤ 1/φ := by rw [mul_one_div, div_le_div_iff₀ c0 φ0]; nlinarith only [mul_le_mul_of_nonneg_right hM φ0.le, hc]
  have g2 : W * Lg^2 ≤ a * μ := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLg (by norm_num)) (by linarith only [hW])) hg
  have g1 : W * Lg ≤ W * Lg^2 := by
    have := mul_le_mul_of_nonneg_left hLg (by positivity : 0 ≤ W * Lg); linarith only [this]
  have g0 : Lg ≤ a * μ := by
    have := mul_le_mul_of_nonneg_right hW (by linarith only [hLg] : 0 ≤ Lg); linarith only [this, g1, g2]
  have h2 : (W + 10 * (W*ℓ + 2*(M*(1/c₁)))) * ℓ ≤ (W + 10 * (W*(2*Lg) + 2*(1/φ))) * (2*Lg) := by
    refine mul_le_mul ?_ hℓ ℓ0 (by positivity)
    have := mul_le_mul_of_nonneg_left hℓ (by linarith only [hW] : 0 ≤ W)
    linarith only [this, h1]
  have h3 : 1/φ * Lg ≤ 1/φ * (a*μ) := mul_le_mul_of_nonneg_left g0 (by positivity)
  have h4 : 8 * (M * (10*K/c₁)) ≤ 80 * K / φ := by
    have e1 : 8 * (M * (10*K/c₁)) = 80 * K * (M * (1/c₁)) := by ring
    have e2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 80 * K)
    rw [e1]; exact e2.trans (le_of_eq (by ring))
  have h5 : (42 + 40/φ) * (a*μ) = 42 * (a*μ) + 40 * (1/φ * (a*μ)) := by ring
  unfold Rel
  rw [h5]
  linarith only [h2, h3, h4, g1, g2]

end LargeTrees.Place
