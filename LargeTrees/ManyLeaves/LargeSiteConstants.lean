import LargeTrees.ManyLeaves.SectionNumbers

/-!
# Class 2, large sites: the constants for a share `β` of inner vertices

`Consts c β ...`: moduli, multiplier and tolerance `ε₁`. **`exists_consts`**, **`exists_secs`**: sections for all large `n`.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

/-- Moduli for the share `β`; `c`: share of the leaves at the sites. -/
structure Consts (c β : ℝ) (q L₁ : ℕ) (D2 : Finset (ZMod q)) (τ : ZMod q → ZMod q) (R1 Z1 : Finset (ZMod L₁)) (R Z : Finset (ZMod (L₁ * q))) (A : ℤ)
    (Q : ℕ) (ε₁ : ℝ) : Prop where
  md : Mods q L₁ D2 τ R1 Z1 R Z A
  odd : Odd (L₁ * q)
  Q9 : 9 < Q
  MQ : ((8 * L₁ * 32767 * Q : ℕ) : ZMod q) = 1
  e0 : 0 < ε₁
  e1 : ε₁ ≤ 1 / 1000
  bal : 24 * ((7 * D2.card + 4 : ℕ) : ℝ) * (8 * A * ε₁ + 1) ≤ A * (c / 4)
  share : (β = 0 ∧ Z1 = ∅) ∨ (0 < β ∧ (∃ m, 0 < m ∧ (2 : ZMod L₁) ^ m = 1) ∧ (∀ z ∈ Z1, 2 * z ∈ Z1) ∧
    β * (1 + ε₁) * (L₁ * q : ℕ) ≤ (Z1.card * (q - 1) : ℕ) ∧ ((Z1.card * (q - 1) : ℕ) : ℝ) ≤ β * (1 + 2 * ε₁) * (L₁ * q : ℕ))

set_option maxHeartbeats 1000000 in
theorem exists_consts {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) (hβ1 : β ≤ 1 - c) : ∃ (q L₁ : ℕ) (D2 : Finset (ZMod q)) (τ : ZMod q → ZMod q)
    (R1 Z1 : Finset (ZMod L₁)) (R Z : Finset (ZMod (L₁ * q))) (A : ℤ) (Q : ℕ) (ε₁ : ℝ), Consts c β q L₁ D2 τ R1 Z1 R Z A Q ε₁ := by
  classical
  have c1 : c ≤ 1 := by linarith
  obtain ⟨q, D2, τ, H, hD, hq⟩ := exists_qmods (δ := c / 100000) (by positivity) (by linarith)
  have hq' : 100000 ≤ c * q := by linarith
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have q16 := H.q16
  have qbig : (100000 : ℝ) ≤ q := by have := mul_le_mul_of_nonneg_right c1 q0; linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((7 * D2.card + 4 : ℕ) : ℝ) := ⟨_, rfl⟩
  have d4 : 4 ≤ d := by rw [hd]; push_cast; have : (0 : ℝ) ≤ D2.card := Nat.cast_nonneg _; linarith
  have dq : 2000 * d ≤ c * q := by rw [hd]; push_cast; nlinarith
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = ⌈200 * d / c⌉ := ⟨_, rfl⟩
  have A2 : 200 * d ≤ A * c := by have := Int.le_ceil (200 * d / c); rw [← hA, div_le_iff₀ hc] at this; exact this
  have A3 : A * c ≤ 200 * d + c := by
    have := (Int.ceil_lt_add_one (200 * d / c)).le
    rw [← hA] at this
    have h1 := mul_le_mul_of_nonneg_right this hc.le
    rwa [add_mul, div_mul_cancel₀ _ hc.ne', one_mul] at h1
  have A1 : (1 : ℝ) ≤ A := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_right h.le hc.le; linarith
  have A1' : 1 ≤ A := by exact_mod_cast A1
  have m3 : 8 * A ≤ q := by
    have h1 : (8 * A : ℝ) * c ≤ q * c := by nlinarith
    have := le_of_mul_le_mul_right h1 hc
    exact_mod_cast this
  obtain ⟨ε₁, he⟩ : ∃ ε₁, ε₁ = c / (2000 * d) := ⟨_, rfl⟩
  have e0 : 0 < ε₁ := by rw [he]; positivity
  have ed : ε₁ * (2000 * d) = c := by rw [he]; exact div_mul_cancel₀ _ (by positivity)
  have e1 : ε₁ * 8000 ≤ c := by nlinarith
  have bal : 24 * d * (8 * A * ε₁ + 1) ≤ A * (c / 4) := by
    have h1 : 24 * d * (8 * A * ε₁) = A * (0.096 * (ε₁ * (2000 * d))) := by ring
    rw [mul_add, h1, ed]; linarith
  -- the second modulus, for a given density
  obtain ⟨δ, hδ, hδA, hδβ⟩ : ∃ δ : ℝ, 0 < δ ∧ 8 * A * δ ≤ 1 ∧ (0 < β → 2 * δ ≤ β * ε₁) := by
    have A8 : (0 : ℝ) < 8 * A := by linarith
    by_cases h : 0 < β
    · refine ⟨β * ε₁ / (8 * A), by positivity, ?_, fun _ => ?_⟩
      · rw [mul_div_cancel₀ _ A8.ne']; nlinarith
      · rw [← mul_div_assoc, div_le_iff₀ A8]
        have : 0 < β * ε₁ := mul_pos h e0
        nlinarith
    · exact ⟨1 / (8 * A), by positivity, by rw [mul_div_cancel₀ _ A8.ne'], fun h' => absurd h' h⟩
  obtain ⟨L₁, m, R1, L0, Lo, m0, m2, ms, cR, r2, rn, hZ⟩ := exists_mods H A1' m3 hδ hδA
  have Lr : (0 : ℝ) < L₁ := by exact_mod_cast L0
  have odq : Odd q := by
    rcases Nat.even_or_odd q with h | h
    · have := Nat.dvd_gcd (show 2 ∣ 8 by norm_num) h.two_dvd
      rw [H.c8] at this; omega
    · exact h
  have fin : ∀ Z1 : Finset (ZMod L₁), Disjoint (insert 0 R1) Z1 → (∀ z ∈ Z1, 2 * z ∈ Z1) → (∀ z ∈ Z1, -z ∈ Z1) →
      ((β = 0 ∧ Z1 = ∅) ∨ (0 < β ∧ (∃ m, 0 < m ∧ (2 : ZMod L₁) ^ m = 1) ∧ (∀ z ∈ Z1, 2 * z ∈ Z1) ∧
        β * (1 + ε₁) * (L₁ * q : ℕ) ≤ (Z1.card * (q - 1) : ℕ) ∧ ((Z1.card * (q - 1) : ℕ) : ℝ) ≤ β * (1 + 2 * ε₁) * (L₁ * q : ℕ))) →
      ∃ (q L₁ : ℕ) (D2 : Finset (ZMod q)) (τ : ZMod q → ZMod q) (R1 Z1 : Finset (ZMod L₁)) (R Z : Finset (ZMod (L₁ * q))) (A : ℤ) (Q : ℕ) (ε₁ : ℝ),
        Consts c β q L₁ D2 τ R1 Z1 R Z A Q ε₁ := fun Z1 z1 z2 z3 hs => by
    obtain ⟨R, Z, M⟩ := hZ Z1 z1 z2 z3
    have cop : Nat.Coprime (8 * L₁ * 32767) q := M.c8q.mul H.cqY.symm
    haveI : NeZero q := ⟨by omega⟩
    refine ⟨q, L₁, D2, τ, R1, Z1, R, Z, A, (((8 * L₁ * 32767 : ℕ) : ZMod q)⁻¹).val + 10 * q, ε₁, M, Lo.mul odq, by omega, ?_, e0, by linarith,
      by rw [← hd]; exact bal, hs⟩
    rw [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_mul 10 q, ZMod.natCast_self, mul_zero, add_zero]
    exact ZMod.coe_mul_inv_eq_one _ cop
  by_cases hb : 0 < β
  swap
  · exact fin ∅ (disjoint_empty_right _) (by simp) (by simp) (Or.inl ⟨le_antisymm (not_lt.1 hb) hβ, rfl⟩)
  have hδb := hδβ hb
  have q1r : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have q10 : (0 : ℝ) < q - 1 := by linarith
  obtain ⟨zs, hzs⟩ : ∃ zs : ℝ, zs = β * (1 + 2 * ε₁) * q / (q - 1) := ⟨_, rfl⟩
  have zs1 : zs * (q - 1) = β * (1 + 2 * ε₁) * q := by rw [hzs]; exact div_mul_cancel₀ _ q10.ne'
  have zs0 : 0 ≤ zs := by rw [hzs]; positivity
  have zs2 : zs ≤ 1 - c / 2 := by
    rw [hzs, div_le_iff₀ q10]
    have h1 : β * (1 + 2 * ε₁) ≤ 1 - c + c / 1000 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 q0
    nlinarith
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = ⌊zs * L₁ / 2⌋₊ := ⟨_, rfl⟩
  have f1 : 2 * (r₀ : ℝ) ≤ zs * L₁ := by
    have := Nat.floor_le (show 0 ≤ zs * L₁ / 2 by positivity); rw [← hr₀] at this; linarith
  have f2 : zs * L₁ ≤ 2 * r₀ + 2 := by
    have := (Nat.lt_floor_add_one (zs * L₁ / 2)).le; rw [← hr₀] at this; linarith
  have δs : δ ≤ c / 2 := by nlinarith
  have hr : 2 * r₀ + (insert 0 R1).card ≤ L₁ := by
    have h1 := mul_le_mul_of_nonneg_right zs2 Lr.le
    have h2 := mul_le_mul_of_nonneg_right δs Lr.le
    have : (2 * r₀ + (insert 0 R1).card : ℝ) ≤ L₁ := by linarith
    exact_mod_cast this
  obtain ⟨Z1, z1, z2, z3, z4, z5⟩ := exists_share Lo m0 m2 (insert 0 R1) (mem_insert_self _ _) r2 rn r₀ hr
  have z4' : (Z1.card : ℝ) ≤ 2 * r₀ := by exact_mod_cast z4
  have z5' : (2 * r₀ : ℝ) ≤ Z1.card + 2 * m := by exact_mod_cast z5
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  refine fin Z1 z1 z2 z3 (Or.inr ⟨hb, ⟨m, m0, m2⟩, z2, ?_, ?_⟩)
  · rw [Nat.cast_mul, Nat.cast_mul, q1r]
    have h1 : (zs - 2 * δ) * L₁ ≤ Z1.card := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 q10.le
    have h3 : (zs - 2 * δ) * L₁ * (q - 1) = (zs * (q - 1)) * L₁ - 2 * δ * (L₁ * (q - 1)) := by ring
    rw [h3, zs1] at h2
    have h4 : 2 * δ * (L₁ * (q - 1)) ≤ β * ε₁ * (L₁ * q) := mul_le_mul hδb (mul_le_mul_of_nonneg_left (by linarith) Lr.le) (by positivity) (by positivity)
    linarith
  · rw [Nat.cast_mul, Nat.cast_mul, q1r]
    have h2 := mul_le_mul_of_nonneg_right (z4'.trans f1) q10.le
    have h3 : zs * L₁ * (q - 1) = (zs * (q - 1)) * L₁ := by ring
    rw [h3, zs1] at h2; linarith

set_option maxHeartbeats 1000000 in
theorem exists_secs {c β : ℝ} {q L₁ : ℕ} {D2 : Finset (ZMod q)} {τ : ZMod q → ZMod q} {R1 Z1 : Finset (ZMod L₁)} {R Z : Finset (ZMod (L₁ * q))}
    {A : ℤ} {Q : ℕ} {ε₁ : ℝ} (H : Consts c β q L₁ D2 τ R1 Z1 R Z A Q ε₁) (Λ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (w : ℕ) (ε : ℝ) (n₀ : ℕ), Even w ∧ 5 ≤ w ∧ Λ ≤ w ∧ 0 < ε ∧ ∀ n ≥ n₀, ∀ N P nl : ℕ, (2 * w + 20) * N ≤ nl → nl ≤ n →
      (nl : ℝ) ≤ ((2 * w + 20) * N : ℕ) + ε * n → β * n - ε * n ≤ nl → (nl : ℝ) ≤ β * n + ε * n → (1 - ε₁ / 16) * n ≤ P → P ≤ n →
      ∃ (M r : ℕ) (E : ℤ), L₁ * q ∣ M ∧ Odd M ∧ SecOK Z1 Z w M r P E ∧ r ≤ N ∧ 0 ≤ E ∧ (E : ℝ) ≤ 4 * ε₁ * n ∧
        (((w + 9) * M + L₁ * q * (400 * (r + 1)) : ℕ) : ℝ) ≤ (1 - ε₁ / 4) * n ∧
        ε₁ / 8 * n + (L₁ * q * (400 * (r + 1)) : ℕ) ≤ ((w + 1) * M : ℕ) ∧ (nl : ℝ) ≤ ((2 * w + 20) * r : ℕ) + ρ * n := by
  have D0 : 0 < L₁ * q := Nat.mul_pos H.md.L0 (lt_of_lt_of_le (by norm_num) H.md.q16)
  have e0 := H.e0
  have e1 := H.e1
  obtain ⟨D, hD⟩ : ∃ D, D = L₁ * q := ⟨_, rfl⟩
  have Dr : (1 : ℝ) ≤ D := by exact_mod_cast (hD ▸ D0 : 0 < D)
  rcases H.share with ⟨rfl, rfl⟩ | ⟨hb, ⟨m, m0, m2⟩, z2, s1, s2⟩
  · -- no sections
    obtain ⟨w, hw⟩ : ∃ w, w = 2 * (Λ + 3) := ⟨_, rfl⟩
    obtain ⟨n₀, hn₀⟩ := exists_large (100000 * ((w + 9) * D)) one_pos
    refine ⟨w, ρ, n₀, ⟨Λ + 3, by omega⟩, by omega, by omega, hρ, fun n hn N P nl _ _ _ _ h1 _ _ => ?_⟩
    have hn' := hn₀ n hn
    rw [one_mul] at hn'
    have w0 : (0 : ℝ) < w + 9 := by positivity
    have wD : (D : ℝ) ≤ (w + 9) * D := by nlinarith
    obtain ⟨j, j1, j2, j3⟩ := exists_odd_multiple D0 (W := (w : ℝ) + 9) (x := n / 2) w0 (by rw [← hD]; linarith)
    refine ⟨L₁ * q * j, 0, 0, Dvd.intro j rfl, H.odd.mul j1, secs_zero Z w _ P, Nat.zero_le _, le_rfl, by push_cast; positivity, ?_, ?_, ?_⟩
    · rw [← hD] at j2 ⊢; push_cast at j2 ⊢
      have := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg (α := ℝ) n); linarith
    · rw [← hD] at j3 ⊢; push_cast at j3 ⊢
      have h2 := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg (α := ℝ) n)
      have h3 : 0 ≤ (w : ℝ) * (D * j) := by positivity
      linarith
    · push_cast; linarith
  · obtain ⟨z, hz⟩ : ∃ z, z = Z1.card * (q - 1) := ⟨_, rfl⟩
    rw [← hz, ← hD] at s1 s2
    have be : 0 < β * ε₁ := mul_pos hb e0
    have z0 : 0 < z := by
      have : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) s1
      exact_mod_cast this
    have zD : z ≤ D := by
      rw [hz, hD]
      haveI : NeZero L₁ := ⟨H.md.L0.ne'⟩
      exact Nat.mul_le_mul (by have := card_le_univ Z1; rwa [ZMod.card] at this) (Nat.sub_le _ _)
    obtain ⟨k₁, hk₁⟩ := exists_large (6400 * D) e0
    obtain ⟨k₂, hk₂⟩ := exists_large 160 be
    obtain ⟨w, hw⟩ : ∃ w, w = 2 * (Λ + 3 + k₁ + k₂) := ⟨_, rfl⟩
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 2 * w + 20 := ⟨_, rfl⟩
    have l1 := hk₁ ℓ (by omega)
    have l2 := hk₂ ℓ (by omega)
    have lr : (ℓ : ℝ) = 2 * w + 20 := by rw [hℓ]; push_cast; ring
    obtain ⟨n₁, hn₁⟩ := exists_large (ℓ * D) (show 0 < β * ε₁ / 8 by positivity)
    obtain ⟨n₂, hn₂⟩ := exists_large (ℓ * D) (half_pos hρ)
    obtain ⟨n₃, hn₃⟩ := exists_large (400 * D) (show 0 < ε₁ / 16 by positivity)
    refine ⟨w, min (β * ε₁ / 16) (ρ / 2), n₁ + n₂ + n₃, ⟨Λ + 3 + k₁ + k₂, by omega⟩, by omega, by omega, lt_min (by positivity) (half_pos hρ),
      fun n hn N P nl h1 h2 h3 h4 h5 h6 h7 => ?_⟩
    have nr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have u1 := hn₁ n (by omega)
    have u2 := hn₂ n (by omega)
    have u3 := hn₃ n (by omega)
    have ea := mul_le_mul_of_nonneg_right (min_le_left (β * ε₁ / 16) (ρ / 2)) nr
    have eb := mul_le_mul_of_nonneg_right (min_le_right (β * ε₁ / 16) (ρ / 2)) nr
    rw [← hℓ] at h1 h3 ⊢
    have h1' : (ℓ * N : ℝ) ≤ nl := by exact_mod_cast h1
    have h2' : (nl : ℝ) ≤ n := by exact_mod_cast h2
    have h7' : (P : ℝ) ≤ n := by exact_mod_cast h7
    push_cast at h3
    have l0 : (0 : ℝ) < ℓ := by rw [lr]; positivity
    have zDr : (z : ℝ) ≤ D := by exact_mod_cast zD
    have lz : (ℓ * z : ℝ) ≤ ℓ * D := mul_le_mul_of_nonneg_left zDr l0.le
    have ben : β * ε₁ * n ≤ β * n / 1000 := by
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg hb.le nr); linarith
    have zN : (z : ℝ) ≤ N := by
      have : (ℓ * z : ℝ) ≤ ℓ * N := by linarith
      exact le_of_mul_le_mul_left this l0
    obtain ⟨j, j1, j2, j3⟩ := exists_odd_multiple z0 (W := 1) (x := 2 * N) one_pos (by linarith)
    obtain ⟨r, hr⟩ : ∃ r, r = (reps (L₁ * q * j) Z).card := ⟨_, rfl⟩
    have oM : Odd (L₁ * q * j) := H.odd.mul j1
    have r2 : 2 * r = j * z := by rw [hr, hz]; exact two_reps H.md oM
    have r2' : (2 * r : ℝ) = j * z := by exact_mod_cast r2
    have rN : (r : ℝ) ≤ N := by linarith
    have rN2 : (N : ℝ) ≤ r + z := by linarith
    obtain ⟨M, hM⟩ : ∃ M, M = L₁ * q * j := ⟨_, rfl⟩
    have Mr : (M : ℝ) = D * j := by rw [hM, ← hD]; push_cast; ring
    have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have lrN : (ℓ * r : ℝ) ≤ ℓ * N := mul_le_mul_of_nonneg_left rN l0.le
    have lrN2 : (ℓ * N : ℝ) ≤ ℓ * r + ℓ * z := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left rN2 l0.le
    have m1 : β * (1 + ε₁) * M ≤ 2 * r := by
      rw [Mr, r2']; have := mul_le_mul_of_nonneg_right s1 (Nat.cast_nonneg (α := ℝ) j); linarith
    have m2' : 2 * r ≤ β * (1 + 2 * ε₁) * M := by
      rw [Mr, r2']; have := mul_le_mul_of_nonneg_right s2 (Nat.cast_nonneg (α := ℝ) j); linarith
    -- upper bound
    have up : (w + 9) * (M : ℝ) ≤ (1 - ε₁ / 2) * n := by
      have h8 := mul_le_mul_of_nonneg_right m1 (show 0 ≤ (w : ℝ) + 9 by positivity)
      have h9 : 2 * r * ((w : ℝ) + 9) ≤ ℓ * r := by rw [lr]; linarith
      have h10 : β * ((1 + ε₁) * ((w + 9) * M)) ≤ β * ((1 + ε₁ / 16) * n) := by linarith
      have h11 := le_of_mul_le_mul_left h10 hb
      have h12 : (1 + ε₁ / 16) * n ≤ (1 + ε₁) * ((1 - ε₁ / 2) * n) := by
        have : 0 ≤ ε₁ * n := mul_nonneg e0.le nr
        have := mul_le_mul_of_nonneg_left e1 this; linarith
      exact le_of_mul_le_mul_left (h11.trans h12) (by linarith)
    have rl : (ℓ * r : ℝ) ≤ n := by linarith
    have r20 : 160 * (r : ℝ) ≤ β * ε₁ * n := by
      have h8 := mul_le_mul_of_nonneg_right l2 r0
      have h9 := mul_le_mul_of_nonneg_left rl be.le
      linarith
    have low : (1 - 3 * ε₁) * n ≤ w * (M : ℝ) := by
      have h8 := mul_le_mul_of_nonneg_right m2' w0
      have h9 : 2 * r * (w : ℝ) = ℓ * r - 20 * r := by rw [lr]; ring
      rw [h9] at h8
      have h10 : β * ((1 - ε₁ / 2) * n) ≤ β * ((1 + 2 * ε₁) * (w * M)) := by linarith
      have h11 := le_of_mul_le_mul_left h10 hb
      have h12 : (1 + 2 * ε₁) * ((1 - 3 * ε₁) * n) ≤ (1 - ε₁ / 2) * n := by
        have h13 : 0 ≤ ε₁ * n := mul_nonneg e0.le nr
        have := mul_nonneg e0.le h13; linarith
      exact le_of_mul_le_mul_left (h12.trans h11) (by linarith)
    have en : ε₁ * n ≤ n / 1000 := by have := mul_le_mul_of_nonneg_right e1 nr; linarith
    have en0 : 0 ≤ ε₁ * n := mul_nonneg e0.le nr
    have sm : ((L₁ * q * (400 * (r + 1)) : ℕ) : ℝ) ≤ ε₁ / 8 * n := by
      rw [← hD]; push_cast
      have h8 := mul_le_mul_of_nonneg_right l1 r0
      have h9 := mul_le_mul_of_nonneg_left rl e0.le
      linarith
    have wM : (w * M : ℝ) ≤ (w + 9) * M := by linarith
    refine ⟨M, r, P - w * M, hM ▸ Dvd.intro j rfl, hM ▸ oM, ?_, by exact_mod_cast rN, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr, ← hM]
      refine secs_pos H.md m0 m2 z2 ⟨Λ + 3 + k₁ + k₂, by omega⟩ (hM ▸ oM) (hM ▸ Dvd.intro j rfl) ?_
      have : (P : ℝ) ≤ 2 * (w * M) := by linarith
      exact_mod_cast this
    · have : (0 : ℝ) ≤ P - w * M := by linarith
      exact_mod_cast this
    · push_cast; linarith
    · rw [Nat.cast_add]; push_cast at sm ⊢; linarith
    · push_cast at sm ⊢; linarith
    · push_cast; linarith

end LargeTrees.ManyLeaves
