import LargeTrees.LongChains.Tilts.TiltedVertices

/-! Two tilted packets with two edges each (flanks of tilted leaves against tilted ordinary packets). -/

noncomputable section

namespace LargeTrees.LongChains
open Finset

variable {c : Bool} {N m : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ}

set_option maxHeartbeats 1000000 in
theorem tdef_pair (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (h : Slow N m θ w B ω) {i i' : ℕ} (hi : i ≤ 1) (hi' : i' ≤ 1) {K : ℕ} :
    |tdef c N m θ 1 i w K + tdef c N m θ (-1) i' w K - 2*w K| ≤ B*(6*θ^2 + 40/(2*m+1)) + 16*ω := by
  have hB0 : 0 ≤ B := (h.nn 0).trans (h.le 0)
  have hω0 : 0 ≤ ω := by
    have hs := h.slow 0 0 (Nat.zero_le _) (Nat.zero_le _) (by
      rw [Nat.cast_zero, sub_self, abs_zero]
      have hmin : 0 ≤ min (0 : ℝ) (2 * (N : ℝ) - 0) := le_min le_rfl (by rw [sub_zero]; positivity)
      have hθmin : 0 ≤ θ * min (0 : ℝ) (2 * (N : ℝ) - 0) := mul_nonneg h0 hmin
      have hm_nn : (0 : ℝ) ≤ m := by positivity
      linarith)
    simpa only [sub_self, abs_zero] using hs
  let M : ℝ := 2 * (m : ℝ) + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_ge1 : 1 ≤ M := by dsimp only [M]; linarith [show (0 : ℝ) ≤ m by positivity]
  have h2' : B * (6 * θ ^ 2 + 40 / (2 * m + 1)) + 16 * ω =
      B * (6 * θ ^ 2 + 40 / M) + 16 * ω := by
    rfl
  rw [h2']
  by_cases h_end : K < 11 * (m + 1) ∨ 2 * N - 2 < K + 11 * (m + 1)
  · obtain ⟨hwK, ht1⟩ := tdef_eq_zero_of_end (c := c) hN h0 h1 h (by norm_num : |(1 : ℝ)| = 1) hi h_end
    obtain ⟨_, ht2⟩ := tdef_eq_zero_of_end (c := c) hN h0 h1 h (by norm_num : |(-1 : ℝ)| = 1) hi' h_end
    rw [ht1, ht2, hwK]
    simp only [add_zero, mul_zero, sub_zero, abs_zero]
    positivity
  · have hK1 : 11 * (m + 1) ≤ K := by omega
    have hK2 : K + 11 * (m + 1) ≤ 2 * N - 2 := by omega
    have hN2 : 1 ≤ 2 * N := by omega
    have h02 : 0 ≤ θ / 2 := by linarith
    have h12 : θ / 2 ≤ 1 / 2 := by linarith
    have ha0 : 0 ≤ (K : ℝ) - m := sub_nonneg.2 (Nat.cast_le.2 (by omega : m ≤ K))
    have hb2N : (K : ℝ) + m + 1 ≤ ((2 * N : ℕ) : ℝ) := by
      have : K + m + 1 ≤ 2 * N := by omega
      exact_mod_cast this
    have hba : ((K : ℝ) + m + 1) - ((K : ℝ) - m) = M := by dsimp only [M]; ring
    have hab : (K : ℝ) - m ≤ (K : ℝ) + m + 1 := by
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have ha1 := tdef_approx_win (c := c) hN h0 h1 h (by norm_num : |(1 : ℝ)| = 1) hi hK1 hK2
    have ha2 := tdef_approx_win (c := c) hN h0 h1 h (by norm_num : |(-1 : ℝ)| = 1) hi' hK1 hK2
    dsimp only at ha1 ha2
    have hwl := win_labels (c := c) (N := 2 * N) (θ := θ / 2) hN2 h02 h12 hab ha0 hb2N
    rw [hba] at hwl
    let W₁ := win c (2 * N) (θ / 2) 1 ((K : ℝ) - m) ((K : ℝ) + m + 1)
    let W₂ := win c (2 * N) (θ / 2) (-1) ((K : ℝ) - m) ((K : ℝ) + m + 1)
    change |M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K| ≤ 2 * B + (W₁.card : ℝ) * ω at ha1
    change |M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K| ≤ 2 * B + (W₂.card : ℝ) * ω at ha2
    change |((W₁.card : ℝ) + (W₂.card : ℝ)) - 2 * M| ≤ 6 * (θ / 2) ^ 2 * M + 2 at hwl
    have hW_card_le : (W₁.card : ℝ) + (W₂.card : ℝ) ≤ 6 * M := by
      have hwl_u := (abs_le.1 hwl).2
      have hθ2 : (θ / 2) ^ 2 ≤ 1 / 16 := by
        calc (θ / 2) ^ 2 = (θ / 2) * (θ / 2) := sq (θ / 2)
          _ ≤ (1 / 4) * (1 / 4) := mul_le_mul (by linarith) (by linarith) h02 (by norm_num)
          _ = 1 / 16 := by norm_num
      have h6 : 6 * (θ / 2) ^ 2 * M ≤ (3 / 8 : ℝ) * M :=
        mul_le_mul_of_nonneg_right (by linarith) hM_pos.le
      generalize (W₁.card : ℝ) + (W₂.card : ℝ) = C at hwl_u ⊢
      generalize 6 * (θ / 2) ^ 2 * M = E at hwl_u h6
      clear * - hwl_u h6 hM_ge1
      clear_value M
      linarith
    have hE_nn : 0 ≤ 6 * (θ / 2) ^ 2 * M + 2 := by positivity
    have hstep1 : |M * (tdef c N m θ 1 i w K + tdef c N m θ (-1) i' w K) - M * (2 * w K)| ≤
        6 * B + 6 * (θ / 2) ^ 2 * M * B + 16 * M * ω := by
      have heq : M * (tdef c N m θ 1 i w K + tdef c N m θ (-1) i' w K) - M * (2 * w K) =
          (M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K) +
          (M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K) +
          ((W₁.card : ℝ) + (W₂.card : ℝ) - 2 * M) * w K := by
        ring
      have htri : |(M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K) +
          (M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K) +
          ((W₁.card : ℝ) + (W₂.card : ℝ) - 2 * M) * w K| ≤
          |M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K| +
          |M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K| +
          |(W₁.card : ℝ) + (W₂.card : ℝ) - 2 * M| * w K := by
        have h_a1 := abs_add
          ((M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K) +
            (M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K))
          (((W₁.card : ℝ) + (W₂.card : ℝ) - 2 * M) * w K)
        have h_a2 := abs_add
          (M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K)
          (M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K)
        rw [abs_mul, abs_of_nonneg (h.nn K)] at h_a1
        exact h_a1.trans (add_le_add_right h_a2 _)
      have hwl_w : |(W₁.card : ℝ) + (W₂.card : ℝ) - 2 * M| * w K ≤
          (6 * (θ / 2) ^ 2 * M + 2) * B :=
        mul_le_mul hwl (h.le K) (h.nn K) hE_nn
      have hω_le : ((W₁.card : ℝ) + (W₂.card : ℝ)) * ω ≤ 16 * M * ω := by
        have h16 : (W₁.card : ℝ) + (W₂.card : ℝ) ≤ 16 * M :=
          hW_card_le.trans (mul_le_mul_of_nonneg_right (by norm_num) hM_pos.le)
        exact mul_le_mul_of_nonneg_right h16 hω0
      calc |M * (tdef c N m θ 1 i w K + tdef c N m θ (-1) i' w K) - M * (2 * w K)|
          = |(M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K) +
              (M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K) +
              ((W₁.card : ℝ) + (W₂.card : ℝ) - 2 * M) * w K| := by rw [heq]
        _ ≤ |M * tdef c N m θ 1 i w K - (W₁.card : ℝ) * w K| +
              |M * tdef c N m θ (-1) i' w K - (W₂.card : ℝ) * w K| +
              |(W₁.card : ℝ) + (W₂.card : ℝ) - 2 * M| * w K := htri
        _ ≤ (2 * B + (W₁.card : ℝ) * ω) + (2 * B + (W₂.card : ℝ) * ω) +
              (6 * (θ / 2) ^ 2 * M + 2) * B := add_le_add (add_le_add ha1 ha2) hwl_w
        _ = 6 * B + 6 * (θ / 2) ^ 2 * M * B + ((W₁.card : ℝ) + (W₂.card : ℝ)) * ω := by ring
        _ ≤ 6 * B + 6 * (θ / 2) ^ 2 * M * B + 16 * M * ω := add_le_add_left hω_le _
    have hcomb : M * |tdef c N m θ 1 i w K + tdef c N m θ (-1) i' w K - 2 * w K| ≤
        M * (B * (6 * θ ^ 2 + 40 / M) + 16 * ω) := by
      have heq : M * (tdef c N m θ 1 i w K + tdef c N m θ (-1) i' w K - 2 * w K) =
          M * (tdef c N m θ 1 i w K + tdef c N m θ (-1) i' w K) - M * (2 * w K) := by ring
      have habs : M * |tdef c N m θ 1 i w K + tdef c N m θ (-1) i' w K - 2 * w K| =
          |M * (tdef c N m θ 1 i w K + tdef c N m θ (-1) i' w K - 2 * w K)| := by
        rw [abs_mul, abs_of_pos hM_pos]
      have ha_sq : 6 * (θ / 2) ^ 2 * M * B ≤ M * B * (6 * θ ^ 2) := by
        rw [show 6 * (θ / 2) ^ 2 * M * B = M * B * ((3 / 2 : ℝ) * θ ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg θ))
          (mul_nonneg hM_pos.le hB0)
      have ha_c : 6 * B ≤ M * B * (40 / M) := by
        have he2 : M * B * (40 / M) = 40 * B := by field_simp [hM_pos.ne']; ring
        rw [he2]
        exact mul_le_mul_of_nonneg_right (by norm_num) hB0
      have hrhs : M * (B * (6 * θ ^ 2 + 40 / M) + 16 * ω) =
          M * B * (6 * θ ^ 2) + M * B * (40 / M) + 16 * M * ω := by ring
      rw [habs, heq, hrhs]
      refine hstep1.trans ?_
      calc 6 * B + 6 * (θ / 2) ^ 2 * M * B + 16 * M * ω
          ≤ M * B * (40 / M) + M * B * (6 * θ ^ 2) + 16 * M * ω :=
            add_le_add_right (add_le_add ha_c ha_sq) _
        _ = M * B * (6 * θ ^ 2) + M * B * (40 / M) + 16 * M * ω := by ring
    exact (mul_le_mul_left hM_pos).1 hcomb

end LargeTrees.LongChains
