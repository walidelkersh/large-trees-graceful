import LargeTrees.ManyLeaves.CommonScale
import LargeTrees.ManyLeaves.LargeSiteConstants
import LargeTrees.ManyLeaves.SitesOfTree

/-!
# Class 2, large sites: trees with a given share of inner vertices

**`large_case`**: constants, tree data, sections and `graceful_of_scale` put together.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

namespace LargeTrees.ManyLeaves

set_option maxHeartbeats 4000000 in
theorem large_case {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) (hβ1 : β ≤ 1 - c) : ∃ (ε : ℝ) (n₀ : ℕ), 0 < ε ∧ ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)),
    G.IsTree → ∀ (y₁ : ℕ) (Lg : Finset (Fin n)) (b a₀ : Fin n), y₁ ^ 60 ≤ n → n < (y₁ + 1) ^ 60 → b ∈ Lg → a₀ ∈ Lg → a₀ ≠ b → Lg.card ≤ 4 * y₁ ^ 2 →
      (∀ m ∈ Lg, y₁ ^ 58 ≤ pile G m) → (∀ m, m ≠ b → (pile G m : ℝ) ≤ ε * n) → ((leafParents G).card : ℝ) ≤ ε * n →
      ((∑ x ∈ univ \ Lg, pile G x : ℕ) : ℝ) ≤ ε * n → c * n ≤ (∑ x ∈ Lg.erase b, pile G x : ℕ) →
      β * n - ε * n ≤ n - leafCount G → (n : ℝ) - leafCount G ≤ β * n + ε * n → Graceful G := by
  obtain ⟨q, L₁, D2, τ, R1, Z1, R, Z, A, Q, ε₁, H⟩ := exists_consts hc hβ hβ1
  have e0 := H.e0
  have e1 := H.e1
  have hc1 : c ≤ 1 := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = scaleC q L₁ Q := ⟨_, rfl⟩
  have K1 : 2 ^ 100 ≤ K := by
    rw [hK]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have Kr : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (by norm_num) K1
  obtain ⟨d, hd⟩ : ∃ d, d = 7 * D2.card + 4 := ⟨_, rfl⟩
  have dr : (4 : ℝ) ≤ d := by exact_mod_cast (by omega : 4 ≤ d)
  -- the tolerance for the rest of the core
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ε₁ / (400 * K) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρK : K * ρ = ε₁ / 400 := by rw [hρ]; field_simp; ring
  obtain ⟨Λ, hΛ⟩ := exists_large 1 ρ0
  obtain ⟨w, ε', n₁, hw, w5, wΛ, ε'0, hsec⟩ := exists_secs H Λ ρ0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 2 * w + 20 := ⟨_, rfl⟩
  have lr : (ℓ : ℝ) = 2 * w + 20 := by rw [hℓ]; push_cast; ring
  have l0 : (0 : ℝ) < ℓ := by rw [lr]; positivity
  -- the tolerance of the tree
  obtain ⟨ε, he⟩ : ∃ ε, ε = min (min (ε' / (20 * ℓ)) (ρ / 20)) (c / (1000 * (18 + d))) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [he]; exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have ε1 : 20 * (ℓ * ε) ≤ ε' := by
    have h : ε ≤ ε' / (20 * ℓ) := by rw [he]; exact (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have ε2 : 20 * ε ≤ ρ := by
    have h : ε ≤ ρ / 20 := by rw [he]; exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have ε3 : 1000 * ((18 + d) * ε) ≤ c := by
    have h : ε ≤ c / (1000 * (18 + d)) := by rw [he]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h; linarith
  -- one power of the scale is negligible
  obtain ⟨T, hT⟩ : ∃ T, T = 32 * L₁ * 32767 * Q * q := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := exists_large (100 * (K + T + ℓ * 10 + ℓ)) (lt_min ε0 (show 0 < ε₁ / 1000 by positivity))
  refine ⟨ε, n₁ + (K + k + T + 64 + 1) ^ 60, ε0, fun n hn G ht y₁ Lg b a₀ hy hny hb ha hab hLg hpile hB hLP hrest hsum hs1 hs2 => ?_⟩
  have yk : K + k + T + 64 ≤ y₁ := by
    by_contra h; push_neg at h
    have := Nat.pow_le_pow_left (show y₁ + 1 ≤ K + k + T + 64 + 1 by omega) 60
    omega
  have y1 : 1 ≤ y₁ := by omega
  have hn60 : n ≤ 2 ^ 60 * y₁ ^ 60 := by
    rw [← mul_pow]; exact hny.le.trans (Nat.pow_le_pow_left (by omega) 60)
  clear hny
  have nr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- small terms
  have hk' := hk y₁ (by omega)
  have p59 : (y₁ : ℝ) * y₁ ^ 59 ≤ n := by rw [← pow_succ']; exact_mod_cast hy
  have p1 : (1 : ℝ) ≤ y₁ ^ 59 := by exact_mod_cast Nat.one_le_pow _ _ y1
  have sm : 100 * (K + T + ℓ * 10 + ℓ) * (y₁ : ℝ) ^ 59 ≤ min ε (ε₁ / 1000) * n := by
    have h1 := mul_le_mul_of_nonneg_right hk' (show (0 : ℝ) ≤ y₁ ^ 59 by positivity)
    have h2 := mul_le_mul_of_nonneg_left p59 (le_min ε0.le (show 0 ≤ ε₁ / 1000 by positivity))
    linarith
  have smε := sm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) nr)
  have sme := sm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) nr)
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have Ky : 0 ≤ (K : ℝ) * y₁ ^ 59 := by positivity
  have Ty : (T : ℝ) ≤ T * y₁ ^ 59 := le_mul_of_one_le_right T0 p1
  have ly : (0 : ℝ) ≤ ℓ * y₁ ^ 59 := by positivity
  have ll : (ℓ : ℝ) ≤ ℓ * y₁ ^ 59 := le_mul_of_one_le_right l0.le p1
  have K59 : (y₁ : ℝ) ^ 59 ≤ K * y₁ ^ 59 := le_mul_of_one_le_left (by positivity) Kr
  -- the largest pile but one
  obtain ⟨B, hBdef⟩ : ∃ B, B = ⌊ε * n⌋₊ := ⟨_, rfl⟩
  have Br : (B : ℝ) ≤ ε * n := by rw [hBdef]; exact Nat.floor_le (by positivity)
  have n2 : 2 ≤ n := le_trans (le_trans (by omega) (Nat.le_self_pow (n := 60) (by omega) y₁)) hy
  rcases exists_tree_data n2 ht hb ha hab (B := B) (y₁ := y₁) (by omega) hLg hpile (fun m hm => by rw [hBdef]; exact Nat.le_floor (hB m hm))
    (ℓ := 2 * w + 20) (by omega) with h | ⟨u, v, T₀, C, X₀, X, N, y, ⟨t1, t2, t3, t4, t5, t6⟩, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22⟩
  · exact h
  rw [← hℓ] at t21 t22
  have p15 : y₁ ^ 15 ≤ y₁ ^ 59 := Nat.pow_le_pow_right y1 (by omega)
  have p2 : y₁ ^ 2 ≤ y₁ ^ 59 := Nat.pow_le_pow_right y1 (by omega)
  have p58 : y₁ ^ 58 ≤ y₁ ^ 59 := Nat.pow_le_pow_right y1 (by omega)
  have p15r : (y₁ : ℝ) ^ 15 ≤ y₁ ^ 59 := by exact_mod_cast p15
  have p2r : (y₁ : ℝ) ^ 2 ≤ y₁ ^ 59 := by exact_mod_cast p2
  have p58r : (y₁ : ℝ) ^ 58 ≤ y₁ ^ 59 := by exact_mod_cast p58
  -- the losses in real numbers
  have J : ((5 * B + 8 * (leafParents G).card + y₁ ^ 15 : ℕ) : ℝ) ≤ 14 * (ε * n) := by push_cast; linarith
  have t19' : (C.card : ℝ) + leafCount G ≤ n + (∑ x ∈ univ \ Lg, pile G x : ℕ) + (5 * B + 8 * (leafParents G).card + y₁ ^ 15 : ℕ) := by exact_mod_cast t19
  have t20' : ((∑ x ∈ Lg.erase b, pile G x : ℕ) : ℝ) ≤ (∑ m ∈ X, demand T₀.p C m : ℕ) + (5 * B + 8 * (leafParents G).card + y₁ ^ 15 : ℕ) := by exact_mod_cast t20
  have lc : leafCount G ≤ n := by omega
  obtain ⟨nl, hnl⟩ : ∃ nl, nl = n - leafCount G := ⟨_, rfl⟩
  have nlr : (nl : ℝ) = n - leafCount G := by rw [hnl, Nat.cast_sub lc]
  rw [← nlr] at hs1 hs2
  have εn : ε * n ≤ ε' * n := by
    refine mul_le_mul_of_nonneg_right ?_ nr
    have : ε ≤ ℓ * ε := le_mul_of_one_le_left ε0.le (by rw [lr]; have : (0 : ℝ) ≤ w := Nat.cast_nonneg w; linarith)
    linarith [mul_pos l0 ε0]
  have t21' : (nl : ℝ) ≤ ((2 * w + 20) * N : ℕ) + ε' * n := by
    rw [← hℓ]
    have h1 : (n : ℝ) ≤ leafCount G + ℓ * N + ℓ * (4 * y₁ ^ 2 + 5 + 3 * (leafParents G).card) + 1 := by exact_mod_cast t21
    have h2 : (ℓ : ℝ) * (4 * y₁ ^ 2 + 5 + 3 * (leafParents G).card) + 1 ≤ ℓ * (10 * y₁ ^ 59 + 3 * (ε * n)) := by
      have h3 : (1 : ℝ) ≤ ℓ * y₁ ^ 59 := by
        have : (1 : ℝ) ≤ ℓ := by rw [lr]; have : (0 : ℝ) ≤ w := Nat.cast_nonneg w; linarith
        linarith
      have h4 : (4 * y₁ ^ 2 + 5 + 3 * (leafParents G).card : ℝ) ≤ 9 * y₁ ^ 59 + 3 * (ε * n) := by linarith
      have := mul_le_mul_of_nonneg_left h4 l0.le
      linarith
    have h5 := mul_le_mul_of_nonneg_right ε1 nr
    have h6 : 0 ≤ ε * n := mul_nonneg ε0.le nr
    have h7 : ε * n ≤ ℓ * ε * n := by
      refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ε0.le ?_) nr
      rw [lr]; have : (0 : ℝ) ≤ w := Nat.cast_nonneg w; linarith
    push_cast; linarith
  -- the length `P`
  have q16 := H.md.q16
  have L0 := H.md.L0
  have Q9 := H.Q9
  have D0 : 0 < 4 * (L₁ * q) := by positivity
  have DT : 4 * (L₁ * q) ≤ T := by
    rw [hT]
    calc 4 * (L₁ * q) = 4 * (L₁ * q) * 1 := by ring
      _ ≤ 4 * (L₁ * q) * (262136 * Q) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have Tn : 100 * T ≤ n := by
    have h1 := mul_le_mul_of_nonneg_right e1 nr
    have : (100 * T : ℝ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P, P = 4 * (L₁ * q) * ((n - T - 1) / (4 * (L₁ * q))) := ⟨_, rfl⟩
  have P1 : P ≤ n - T - 1 := by rw [hP]; exact Nat.mul_div_le _ _
  have P2 : n - T - 1 < P + 4 * (L₁ * q) := by
    have := Nat.lt_mul_div_succ (n - T - 1) D0; rw [Nat.mul_succ, ← hP] at this; exact this
  have P3 : n ≤ P + 2 * T := by omega
  have P3r : (n : ℝ) ≤ P + 2 * T := by exact_mod_cast P3
  have P4 : (1 - ε₁ / 16) * n ≤ P := by linarith
  obtain ⟨M, r, E, s1, s2, ⟨a, Zn, Ed, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, s4, s5, s6, s7, s8, s9⟩ :=
    hsec n (by omega) N P nl (by rw [← hℓ]; omega) (by omega) t21' (by linarith) (by linarith) P4 (by omega)
  -- the rest of the core
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = C.card - r * (2 * w + 18) := ⟨_, rfl⟩
  have rl : (ℓ * r : ℝ) ≤ n := by
    have h1 := Nat.mul_le_mul_left ℓ s4
    exact_mod_cast (by omega : ℓ * r ≤ n)
  have r1 : (r : ℝ) ≤ ρ * n := by
    have h1 := hΛ ℓ (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) r)
    have h3 := mul_le_mul_of_nonneg_left rl ρ0.le
    linarith
  have s0r : (s₀ : ℝ) ≤ 4 * (ρ * n) := by
    have h0 : (C.card : ℝ) ≤ ℓ * r + 2 * (ρ * n) := by
      have h1 := mul_le_mul_of_nonneg_right ε2 nr
      rw [← hℓ] at s9; push_cast at s9
      linarith
    have h1 : C.card ≤ s₀ + r * (2 * w + 18) := by omega
    rcases Nat.eq_zero_or_pos s₀ with h | h
    · rw [h, Nat.cast_zero]; positivity
    · have h2 : (s₀ : ℝ) + r * (2 * w + 18) = C.card := by exact_mod_cast (by omega : s₀ + r * (2 * w + 18) = C.card)
      rw [lr] at h0; linarith
  obtain ⟨Wd, hWd⟩ : ∃ Wd, Wd = K * (s₀ + r + y₁ ^ 59) := ⟨_, rfl⟩
  have Wr : (Wd : ℝ) ≤ ε₁ / 50 * n := by
    rw [hWd]; push_cast
    have h1 := mul_le_mul_of_nonneg_left (add_le_add s0r r1) (zero_le_one.trans Kr)
    have h2 : (K : ℝ) * (4 * (ρ * n) + ρ * n) = 5 * (ε₁ / 400) * n := by rw [← ρK]; ring
    rw [h2] at h1
    have h3 : 0 ≤ ε₁ * n := mul_nonneg e0.le nr
    linarith
  have en : ε₁ * n ≤ n / 1000 := by have := mul_le_mul_of_nonneg_right e1 nr; linarith
  have en0 : 0 ≤ ε₁ * n := mul_nonneg e0.le nr
  -- leaves at the sites
  have SX : c * n - 14 * (ε * n) ≤ ((∑ m ∈ X, demand T₀.p C m : ℕ) : ℝ) := by linarith
  have cB : 1000 * ((18 + d) * (B : ℝ)) ≤ c * n := by
    have h1 := mul_le_mul_of_nonneg_left Br (show (0 : ℝ) ≤ 18 + d by positivity)
    have h2 := mul_le_mul_of_nonneg_right ε3 nr
    linarith
  have cε : 22000 * (ε * n) ≤ c * n := by
    have h1 : 22 * ε ≤ (18 + d) * ε := mul_le_mul_of_nonneg_right (by linarith) ε0.le
    have h2 := mul_le_mul_of_nonneg_right (show 22000 * ε ≤ c by linarith) nr
    linarith
  have cn0 : 0 ≤ c * n := by positivity
  have A1 : (1 : ℝ) ≤ A := by exact_mod_cast H.md.A1
  refine graceful_of_scale T₀ t1 t2 t3 t4 t5 t6 t7 t8 t9 H.md Q9 H.MQ (y₁ := y₁) (by rw [← hK]; omega) hn60 hd t10 t11 t12 t13 t14 ?_ s1 s2 hw w5 a1 a2 a3 a4 y
    (fun i hi => t15 i (by omega)) (fun i hi k hk i' hi' => t16 i (by omega) k hk i' (by omega)) (fun i hi => t17 i (by omega)) (fun i hi => t18 i (by omega))
    s5 a5 a6 a7 a8 a9 (s₀ := s₀) (Wd := Wd) (by omega) ?_ (by rw [← hK]; exact hWd.ge) (hP ▸ Dvd.intro _ rfl) (by rw [← hT]; omega) (by rw [← hT]; exact P3) ?_ ?_ ?_ ?_
  · have B0 : 4 * (B : ℝ) ≤ d * B := mul_le_mul_of_nonneg_right dr (Nat.cast_nonneg B)
    have h : ((3 * ((18 + d) * B) + 90 * B + y₁ ^ 58 : ℕ) : ℝ) ≤ (∑ m ∈ X, demand T₀.p C m : ℕ) := by push_cast at SX ⊢; linarith
    exact_mod_cast h
  · have h1 : C.card ≤ n := by have := card_le_univ C; rwa [Fintype.card_fin] at this
    omega
  · have h : (8 * Wd : ℝ) < P := by
      have : (100 * 2 ^ 100 : ℝ) ≤ n := by
        have h1 : 2 ^ 100 ≤ y₁ ^ 59 := (K1.trans (by omega : K ≤ y₁)).trans (Nat.le_self_pow (by omega) _)
        have h2 : 100 * y₁ ^ 59 ≤ y₁ ^ 60 := by rw [pow_succ' y₁ 59]; exact Nat.mul_le_mul_right _ (by norm_num at K1; omega)
        exact_mod_cast (by omega : 100 * 2 ^ 100 ≤ n)
      norm_num at this
      linarith
    exact_mod_cast h
  · have h : (((w + 9) * M + L₁ * q * (400 * (r + 1)) + 2 * Wd : ℕ) : ℝ) ≤ P := by push_cast at s7 ⊢; linarith
    exact_mod_cast h
  · have h : ((2 * Wd + L₁ * q * (400 * (r + 1)) : ℕ) : ℝ) ≤ ((w + 1) * M : ℕ) := by push_cast at s8 ⊢; linarith
    exact_mod_cast h
  · have bal := H.bal
    rw [← hd] at bal
    have h1 : (24 * d * (2 * A * E + P) : ℝ) ≤ A * (c / 4) * n := by
      have h2 : (2 * A * E + P : ℝ) ≤ (8 * A * ε₁ + 1) * n := by
        have h3 := mul_le_mul_of_nonneg_left s6 (show (0 : ℝ) ≤ 2 * A by linarith)
        have h4 : (P : ℝ) ≤ n := by exact_mod_cast (by omega : P ≤ n)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 24 * d by positivity)
      have h4 := mul_le_mul_of_nonneg_right bal nr
      linarith
    have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h5 : c / 4 * n + 3 * ((18 + d) * B) < ((∑ m ∈ X, demand T₀.p C m : ℕ) : ℝ) := by
      have : 0 < c * n := mul_pos hc n0
      linarith
    have h6 := mul_lt_mul_of_pos_left h5 (show (0 : ℝ) < A by linarith)
    have h7 : (24 * d * (2 * A * E + P) + A * (3 * ((18 + d) * B)) : ℝ) < A * (∑ m ∈ X, demand T₀.p C m : ℕ) := by linarith
    exact_mod_cast h7

end LargeTrees.ManyLeaves
