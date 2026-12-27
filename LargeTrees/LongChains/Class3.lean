import LargeTrees.LongChains.Class3.Finish
import LargeTrees.LongChains.Class3.LayoutLabelling
import LargeTrees.LongChains.Start.EverySequence
import LargeTrees.LongChains.Tree.LightCut

/-!
# Class 3: proof of `class3_holds`

Exact 20-step constant order:
`lay3` (`U₁`) → `K = fkb 1000`, `L, n₁, Zb, T_u, X_st, K₁, k₀` → `exists_units` (`C₀, W₀`) →
`start_exists` (`φ₁, f_st, ε₀`) → `fork_supply` (`Δ_sp, R_fk, c_sp`) → `ε` → `N₁` →
`s, kB` → `lay3` (`u, ρ, β, ρ₂, X₀, X₁, η`) → `δ_J, J` → `β_cut, M_cut` → `η_st` →
`v₀, W_row, r, c_row` → `lay3` (`zt, j₀, B_lay`) → `δ_dm, B_dm` → large `j`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset Filter SimpleGraph
open scoped Classical

set_option maxHeartbeats 1600000 in
/-- **Class 3 holds**: no sequence of failure trees lies in Class 3. -/
theorem class3_holds : ∀ S, Failures S → ¬ Class3 S := by
  intro S hF hC3
  have hT : ∀ j, (S.G j).IsTree := fun j => (hF.1 j).1
  have hNG : ∀ j, ¬ Graceful (S.G j) := fun j => (hF.1 j).2
  have hg : Growing S := hC3.1
  have hu : UnifInt S (fun _ => ∅) := hC3.2
  -- `U₁` from `lay3`
  obtain ⟨U₁, hU₁, hlay3⟩ := lay3
  -- Fixed bundle & unit-length constants
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 108000 * 1022 := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = 500 + 14 + 14 * L := ⟨_, rfl⟩
  obtain ⟨Zb, hZb⟩ : ∃ Zb : ℕ, Zb = ZbC U₁ := ⟨_, rfl⟩
  obtain ⟨T_u, hTu⟩ : ∃ T_u : ℕ, T_u = 10^5 * Zb + 2 * n₁ + 10^12 + (fkb 1000).n + 2 * U₁ + 2000 := ⟨_, rfl⟩
  have hTu1 : 1 ≤ T_u := by rw [hTu]; omega
  obtain ⟨X_st, hXst⟩ : ∃ X_st : ℕ, X_st = 10^60 * (3 * U₁ + 1) + U₁ + 10 := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, K₁ = T_u + 2 := ⟨_, rfl⟩
  let k₀ : ℕ := 40000
  -- `exists_units`
  obtain ⟨C₀, W₀, hunits⟩ := exists_units (T := T_u) hTu1
  obtain ⟨C₀', hC₀'⟩ : ∃ C₀' : ℕ, C₀' = max C₀ (200 * T_u) := ⟨_, rfl⟩
  have hC₀'_pos : (0 : ℝ) < C₀' := by exact_mod_cast (show 0 < C₀' by rw [hC₀']; omega)
  have hTu_pos : (0 : ℝ) < T_u := by exact_mod_cast (show 0 < T_u by omega)
  -- `start_exists`
  obtain ⟨φ₁, hφ₁, f_st, hf_st, ε₀, hε₀, hstart⟩ := start_exists (S := S) hT hg U₁ X_st K₁ k₀
  have hT₁ : ∀ j, ((S.comp φ₁).G j).IsTree := fun j => hT (φ₁ j)
  have hg₁ : Growing (S.comp φ₁) := hg.comp hφ₁.tendsto_atTop
  have hu₁ : UnifInt (S.comp φ₁) (fun _ => ∅) := fun δ hδ =>
    let ⟨B, hB⟩ := hu δ hδ; ⟨B, hφ₁.tendsto_atTop.eventually hB⟩
  -- `fork_supply`
  obtain ⟨Δ_sp, R_fk, hΔ_sp, hR_fk, c_sp, hc_sp, hforks⟩ := fork_supply (S := S.comp φ₁) hT₁ hg₁ hu₁
  have hΔ_pos : (0 : ℝ) < Δ_sp := by exact_mod_cast (show 0 < Δ_sp by omega)
  -- Scale `ε` and start size `N₁`
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = min ε₀ (min 1 (1 / (10^6 * (C₀' : ℝ) * T_u))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε_def]; exact lt_min hε₀ (lt_min one_pos (div_pos one_pos (mul_pos (mul_pos (by norm_num) hC₀'_pos) hTu_pos)))
  have hε_le0 : ε ≤ ε₀ := by rw [hε_def]; exact min_le_left _ _
  have hε1 : ε ≤ 1 := by rw [hε_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε_bd : ε ≤ 1 / (10^6 * (C₀' : ℝ) * T_u) := by rw [hε_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₁, hstartN⟩ := hstart ε hε0 hε_le0
  -- Scale `s` and `kB`, then `lay3`
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = min 1 (min (ε * c_sp) (min ε (min c_sp (1 / (10^6 * (Δ_sp : ℝ)^2 * C₀' * T_u))))) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs_def]
    exact lt_min one_pos (lt_min (mul_pos hε0 hc_sp) (lt_min hε0 (lt_min hc_sp
      (div_pos one_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hΔ_pos 2)) hC₀'_pos) hTu_pos)))))
  have hs1 : s ≤ 1 := by rw [hs_def]; exact min_le_left _ _
  have hs_εc : s ≤ ε * c_sp := by rw [hs_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hs_ε : s ≤ ε := by rw [hs_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs_c : s ≤ c_sp := by rw [hs_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs_bd : s ≤ 1 / (10^6 * (Δ_sp : ℝ)^2 * C₀' * T_u) := by
    rw [hs_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨kB, hkB⟩ : ∃ kB : ℕ, kB = max 1 Δ_sp := ⟨_, rfl⟩
  obtain ⟨u, ρ, β, ρ₂, X₀, X₁, η, hu_pos, hρ, hβ, hρ₂, hη, hsβ, hρ₂β, hbu, hρ₂_sq, hβρ, hρ₂1, hX0, hX1, hu1, hlay_rc⟩ :=
    hlay3 hs0 hs1 (kB := kB) (by rw [hkB]; exact le_max_left 1 Δ_sp)
  have huR : (0 : ℝ) < u := by exact_mod_cast hu_pos
  have hη1 : 0 < min η 1 := lt_min hη one_pos
  -- `δ_J` and `J` from `UnifInt`
  obtain ⟨δ_J, hδJ_def⟩ : ∃ δ_J : ℝ, δ_J = min (ε / 1000) (min (β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u))
    (min (min η 1 / (10^6 * u)) (ρ₂ / (10^14 * u)))) := ⟨_, rfl⟩
  have hδJ0 : 0 < δ_J := by
    rw [hδJ_def]
    exact lt_min (div_pos hε0 (by norm_num))
      (lt_min (div_pos hβ (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hΔ_pos 2)) hC₀'_pos) hTu_pos))
        (lt_min (div_pos hη1 (mul_pos (by norm_num) huR)) (div_pos hρ₂ (mul_pos (by norm_num) huR))))
  obtain ⟨J₀, hJ₀⟩ := hu₁ δ_J hδJ0
  obtain ⟨J, hJ_def⟩ : ∃ J : ℕ, J = max 2 J₀ := ⟨_, rfl⟩
  have hJ2 : 2 ≤ J := by rw [hJ_def]; exact le_max_left _ _
  have htail_ev : ∀ᶠ j in atTop, (tailMass ((S.comp φ₁).G j) ∅ J : ℝ) ≤ δ_J * m ((S.comp φ₁).G j) := by
    filter_upwards [hJ₀] with j hj
    exact (Nat.cast_le.2 (tailMass_anti _ _ (by rw [hJ_def]; exact le_max_right 2 J₀))).trans hj
  -- `β_cut`, `M_cut` from `cut_close`, and `η_st`
  obtain ⟨β_cut, hβcut_def⟩ : ∃ β_cut : ℝ, β_cut = min (ε / (1000 * (J + 1 : ℝ))) (min (β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u * (J + 1 : ℝ)))
    (min (min η 1 / (10^6 * u * (J + 1 : ℝ))) (ρ₂ / (10^14 * u * (J + 1 : ℝ))))) := ⟨_, rfl⟩
  have hJ1R : (0 : ℝ) < (J : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have hβcut0 : 0 < β_cut := by
    rw [hβcut_def]
    exact lt_min (div_pos hε0 (mul_pos (by norm_num) hJ1R))
      (lt_min (div_pos hβ (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hΔ_pos 2)) hC₀'_pos) hTu_pos) hJ1R))
        (lt_min (div_pos hη1 (mul_pos (mul_pos (by norm_num) huR) hJ1R))
          (div_pos hρ₂ (mul_pos (mul_pos (by norm_num) huR) hJ1R))))
  obtain ⟨M_cut, hcut⟩ := cut_close hβcut0
  obtain ⟨η_st, hηst⟩ : ∃ η_st : ℝ, η_st = β_cut := ⟨_, rfl⟩
  have hstart_ev := hstartN η_st (by rw [hηst]; exact hβcut0)
  -- `v₀`, `W_row`, `r`, `c_row`, then `zt, j₀, B_lay` from `lay3`
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℕ, v₀ = max 1000000 (max ⌈10^20 / s⌉₊ (max (10 * M_cut * (M_cut + 1)^4 + 10)
    (max ⌈10^4 * (M_cut * (M_cut + 1)^4 + 1 : ℝ) / s⌉₊
      ⌈10^10 * (T_u : ℝ) * (M_cut * 2 * (M_cut + 1)^4 + nBN) / β⌉₊))) := ⟨_, rfl⟩
  obtain ⟨W_row, hWr⟩ : ∃ W_row : ℕ, W_row = max (3 * Fintype.card (fkb 1000).J) (2 * v₀ * (3 * T_u + 8)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = max (max (10^7) (160 * u))
    (2 * W_row + 9 * W_row^2 + (4 * v₀) * (Fintype.card (SV 500 L) + (Fintype.card (SL 500 L) + 1))) := ⟨_, rfl⟩
  obtain ⟨c_row, hcr⟩ : ∃ c_row : ℝ, c_row = max (2 * 10^23) (max (2000 / ρ₂) (10 * (2 * 2^L)^(4 * v₀))) := ⟨_, rfl⟩
  have hc_pos : 0 < c_row := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 * 10^23) (by rw [hcr]; exact le_max_left _ _)
  have hc_ρ : 2 ≤ c_row * (ρ₂ / 1000) := by
    have h1 : 2000 / ρ₂ ≤ c_row := by rw [hcr]; exact (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 2000 ≤ c_row * ρ₂ := (div_le_iff₀ hρ₂).1 h1
    linarith
  obtain ⟨zt, hzt, j₀, B_lay, hlay_b⟩ := hlay_rc r W_row c_row
    (by rw [hr]; exact (le_max_left _ _).trans (le_max_left _ _))
    (by rw [hr]; exact (le_max_right _ _).trans (le_max_left _ _))
    (by rw [hcr]; exact le_max_left _ _) hc_ρ
  -- `δ_dm` and `B_dm` from `max_deg_small`
  obtain ⟨δ_dm, hδdm_def⟩ : ∃ δ_dm : ℝ, δ_dm = min β_cut (zt / (1000 * (u : ℝ) * c_row^2)) := ⟨_, rfl⟩
  have hδdm0 : 0 < δ_dm := by rw [hδdm_def]; exact lt_min hβcut0 (div_pos hzt (mul_pos (mul_pos (by norm_num) huR) (pow_pos hc_pos 2)))
  obtain ⟨B_dm, hdeg_ev⟩ := max_deg_small (S := S.comp φ₁) hu₁ hδdm0
  -- Thresholds for `Q`, `W`, `m`, `n`
  obtain ⟨Q_min, hQmin⟩ : ∃ Q_min : ℕ, Q_min = max (4 * N₁ + 100) (max (2 * ((20 * u + 5) * (B_lay + 20 * u + 5 + 4 * U₁ + 100)))
    (max (6 * (N₁ + 2 * U₁ + 2) + 2 * X_st + 101)
      (max (40 * (N₁ + 2 * U₁ + 2) + 100)
        (max ⌈10^10 * (u : ℝ) * T_u * v₀ / (β * ρ₂)⌉₊
          ⌈10^14 * (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀' * (M_cut + 1 : ℝ)^5 * (J + 1 : ℝ) *
            (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) / (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm)⌉₊)))) := ⟨_, rfl⟩
  obtain ⟨W_min, hWmin⟩ : ∃ W_min : ℕ, W_min = max W₀ (max (10^11) (10^9 * v₀ * T_u)) := ⟨_, rfl⟩
  have hev_Q : ∀ᶠ j in atTop, ε * (Q_min + 1 : ℝ) ≤ m ((S.comp φ₁).G j) := by
    filter_upwards [(hg₁.1).eventually_ge_atTop ⌈ε * (Q_min + 1 : ℝ)⌉₊] with j hj
    exact (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hev_A : ∀ᶠ j in atTop, (2 * (2 * W_min + 1) + 16 * f_st + 1 : ℝ) / ε ≤ meanLength ((S.comp φ₁).G j) :=
    hg₁.2.eventually_ge_atTop _
  have hev_n : ∀ᶠ j in atTop, 2 ≤ (S.comp φ₁).N j :=
    (hF.2.comp hφ₁.tendsto_atTop).eventually_ge_atTop 2
  have hev_all := hev_Q.and (hev_A.and (hev_n.and (hforks.and (htail_ev.and (hstart_ev.and hdeg_ev)))))
  obtain ⟨j, hjQ, hjA, hjn, ⟨Y_sp, hY_card, hY_deg, hY_ball, hY_sep, hY_fk⟩, htail, hstj, hdeg⟩ := hev_all.exists
  -- Build `Scaled` and verify `W ≥ W_min`, `Q ≥ Q_min`
  have hjA' : 2 * (2 * W_min + 1) + 16 * f_st + 1 ≤ ε * meanLength ((S.comp φ₁).G j) := by
    have := (div_le_iff₀ hε0).1 hjA; linarith
  obtain ⟨W, Q, E, hSc⟩ := scaled_of (ε := ε) ((S.comp φ₁).G j) hf_st (by linarith)
  have hW_big : W_min ≤ W := by
    have hlo := hSc.lo
    have h1 : (2 * W_min + 1 : ℝ) ≤ 2 * W + 1 := by linarith
    have h2 : (W_min : ℝ) ≤ W := by linarith
    exact_mod_cast h2
  have hm_pos : 0 < m ((S.comp φ₁).G j) := by
    have h1 : (0 : ℝ) < ε * (Q_min + 1 : ℝ) := mul_pos hε0 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
    have h2 : (0 : ℝ) < m ((S.comp φ₁).G j) := h1.trans_le hjQ
    exact_mod_cast h2
  have hQ_big : Q_min ≤ Q := hSc.q_large hε0 hm_pos hjQ
  obtain ⟨e, b, hsh, ⟨he_le, hb_le⟩, hSt⟩ := hstj W Q E hSc
  -- the tree is a `Class3Pack`
  have hδJ_eq : δ_J ≤ min (ε / 1000) (min (β / (10^10 * (Δ_sp : ℝ)^2 * max (C₀ : ℝ) (200 * T_u) * T_u))
      (min (min η 1 / (10^6 * u)) (ρ₂ / (10^14 * u)))) := by
    rw [hδJ_def, hC₀', Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
  have hβcut_eq : β_cut ≤ min (ε / (1000 * (J + 1 : ℝ))) (min (β / (10^10 * (Δ_sp : ℝ)^2 * max (C₀ : ℝ) (200 * T_u) * T_u * (J + 1 : ℝ)))
      (min (min η 1 / (10^6 * u * (J + 1 : ℝ))) (ρ₂ / (10^14 * u * (J + 1 : ℝ))))) := by
    rw [hβcut_def, hC₀', Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
  have hQ_big' : max (4 * N₁ + 100) (max (2 * ((20 * u + 5) * (B_lay + 20 * u + 5 + 4 * U₁ + 100)))
    (max (6 * (N₁ + 2 * U₁ + 2) + 2 * (10^60 * (3 * U₁ + 1) + U₁ + 10) + 101)
      (max (40 * (N₁ + 2 * U₁ + 2) + 100)
        (max ⌈10^10 * (u : ℝ) * T_u * v₀ / (β * ρ₂)⌉₊
          ⌈10^14 * (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * max (C₀ : ℝ) (200 * T_u) * (M_cut + 1 : ℝ)^5 * (J + 1 : ℝ) *
            (N₁ + U₁ + Δ_sp + B_dm + (max C₀ (200 * T_u) : ℕ) + 10 : ℝ) / (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm)⌉₊)))) ≤ Q := by
    have h := hQ_big
    rw [hQmin, hXst, hC₀'] at h
    convert h using 1
    simp only [Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
  have hW_big' : max W₀ (max (10^11) (10^9 * v₀ * T_u)) ≤ W := by
    rw [← hWmin]; exact hW_big
  have hSt' : StartG ((S.comp φ₁).G j) U₁ (10^60 * (3 * U₁ + 1) + U₁ + 10) N₁ ((T_u + 2) * (2 * W + 1)) Q ⌊η_st * m ((S.comp φ₁).G j)⌋₊ W e b := by
    have h := hSt; rw [hXst, hK₁] at h; exact h
  have hv0_4 : 10^4 * (M_cut * (M_cut + 1)^4 + 1 : ℝ) / s ≤ (v₀ : ℝ) := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
    rw [hv₀]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hv0_5 : 10^10 * (T_u : ℝ) * (M_cut * 2 * (M_cut + 1)^4 + nBN) / β ≤ (v₀ : ℝ) := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
    rw [hv₀]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hpack : Nonempty (Class3Pack ((S.comp φ₁).G j) U₁ T_u L n₁ Zb kB v₀ W_row u s ρ β ρ₂ X₀ X₁ η j₀ B_lay c_row zt N₁ Δ_sp) :=
    class3_layout (hT₁ j) hU₁ hL hn₁ hZb hTu (fun W' hW' => hunits W' hW') hΔ_sp hR_fk hc_sp
      hY_card hY_deg hY_sep hY_fk hε0 hε1
      (by rw [hC₀'] at hε_bd; simpa only [Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat] using hε_bd)
      hs0 hs1 hs_εc hs_ε hs_c
      (by rw [hC₀'] at hs_bd; simpa only [Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat] using hs_bd) hkB
      hu_pos hρ hβ hρ₂ hη hsβ hρ₂β hbu hρ₂_sq hβρ hρ₂1 hX0 hX1 hu1 hJ2 hδJ0 hδJ_eq htail
      hβcut0 hβcut_eq hcut hηst
      (by rw [hv₀]; exact le_max_left _ _)
      ((Nat.le_ceil _).trans (Nat.cast_le.2 (by rw [hv₀]; exact (le_max_left _ _).trans (le_max_right _ _))))
      (by rw [hv₀]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      hv0_4 hv0_5
      hWr hδdm0 (by rw [hδdm_def]; exact min_le_left _ _) (by rw [hδdm_def]; exact min_le_right _ _) hdeg hc_pos hzt hSc hsh he_le hb_le
      hSt' hjn hQ_big' hW_big'
  obtain ⟨pack⟩ := hpack
  have hWr_pos : 0 < W_row := lt_of_lt_of_le (show 0 < 2 * v₀ * (3 * T_u + 8) by
    have hv : 0 < v₀ := lt_of_lt_of_le (by norm_num : 0 < 1000000) (by rw [hv₀]; exact le_max_left _ _)
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hv) (by omega)) (by rw [hWr]; exact le_max_right _ _)
  have hgr := class3_finish (hT₁ j) hU₁ hL hn₁ hu_pos hs1 hβ hsβ hρ₂ hρ₂β hbu
    (by rw [hr]; exact (le_max_right _ _).trans (le_max_left _ _))
    (by rw [hWr]; exact le_max_left _ _) hWr_pos
    (by rw [hr]; exact le_max_right _ _) (by rw [hcr]; exact (le_max_right _ _).trans (le_max_right _ _)) hlay_b pack
  exact hNG (φ₁ j) hgr

end LargeTrees.LongChains
