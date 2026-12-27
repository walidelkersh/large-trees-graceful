import Mathlib

/-! A sparse reserve closed under doubling and negation that serves every six-edge connection.

The source samples the reserve at random. Here it is explicit: the nonzero residues `2 ^ i * z`
modulo `L = 2 ^ m - 1` with `|z| < 2 ^ (m - K)`, `K = m / 6`. All five labels have the form `a - Y`
up to doubling and negation, and nested arcs give a `Y` that works for five values of `a`. -/

namespace LargeTrees.ManyLeaves
open Finset Filter

/-- Nested arcs: a whole interval of `Y` puts `a j - Y` in the dilated short arc for all `j < n`. -/
theorem exists_arc {L K m : ℕ} (hL : 2 ^ m = L + 1) (hpos : 0 < L) (a : ℕ → ZMod L) {W : ℤ}
    (hW : W * 2 ^ K = 2 ^ m) : ∀ n r : ℕ, n * K + r = m → ∃ N : ℤ, ∀ Y : ℤ, N ≤ Y → Y < N + 2 ^ r →
      ∀ j < n, ∃ i : ℕ, ∃ z : ℤ, |z| < W ∧ a j - Y = 2 ^ i * z := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨0, fun _ _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro r hr
    obtain ⟨N, hN⟩ := ih (r + K) (by rw [← hr]; ring)
    obtain ⟨β, hβ⟩ := ZMod.intCast_surjective ((2 : ZMod L) ^ (n * K) * a n)
    have h2 : (2 : ZMod L) ^ m = 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod L) hL
      simpa using this
    have hK : (0 : ℤ) < 2 ^ K := by positivity
    have hMW : (2 : ℤ) ^ (n * K) * 2 ^ r = W := by
      apply mul_right_cancel₀ hK.ne'
      rw [hW, ← hr]; ring
    have hW0 : 0 < W := hMW ▸ by positivity
    have hLZ : (2 : ℤ) ^ m = L + 1 := by exact_mod_cast hL
    set M : ℤ := 2 ^ (n * K) with hM
    set d : ℤ := (β - M * N) % L with hd
    have hd0 : 0 ≤ d := Int.emod_nonneg _ (by omega)
    have hdL : d < L := Int.emod_lt_of_pos _ (by omega)
    set t : ℤ := d / W with ht
    have ht0 : 0 ≤ t := Int.ediv_nonneg hd0 hW0.le
    have ht1 : t * W ≤ d := Int.ediv_mul_le _ hW0.ne'
    have ht2 : d < (t + 1) * W := Int.lt_ediv_add_one_mul_self _ hW0
    have htK : t + 1 ≤ 2 ^ K := by
      have : t < 2 ^ K := Int.ediv_lt_of_lt_mul hW0 (by linarith)
      omega
    have hr0 : (0 : ℤ) < 2 ^ r := by positivity
    refine ⟨N + t * 2 ^ r, fun Y h1 h3 j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · refine hN Y (by nlinarith) ?_ j hj
      have := mul_le_mul_of_nonneg_right htK hr0.le
      rw [pow_add]; linarith
    · refine ⟨r + K, d - M * (Y - N), ?_, ?_⟩
      · have hM0 : 0 < M := by positivity
        have e : M * (Y - N) = t * W + M * (Y - (N + t * 2 ^ r)) := by rw [← hMW]; ring
        have l1 : 0 ≤ M * (Y - (N + t * 2 ^ r)) := mul_nonneg hM0.le (by linarith)
        have l2 : M * (Y - (N + t * 2 ^ r)) < W := by
          rw [← hMW]; exact mul_lt_mul_of_pos_left (by linarith) hM0
        rw [abs_lt]; constructor <;> linarith
      · have hc : (d : ZMod L) = β - M * N := by
          rw [hd, ZMod.intCast_mod]; push_cast; ring
        have h1' : (2 : ZMod L) ^ (r + K) * 2 ^ (j * K) = 1 := by
          rw [← pow_add, ← h2, ← hr]; congr 1; ring
        push_cast
        rw [hc, hβ, hM]
        push_cast
        linear_combination (Y - a j) * h1'

/-- The dilated short arc, without zero. -/
noncomputable def reserve (L : ℕ) [NeZero L] (W : ℤ) : Finset (ZMod L) := by
  classical
  exact univ.filter fun x => x ≠ 0 ∧ ∃ i : ℕ, ∃ z : ℤ, |z| < W ∧ x = 2 ^ i * z

theorem mem_reserve {L : ℕ} [NeZero L] {W : ℤ} {x : ZMod L} :
    x ∈ reserve L W ↔ x ≠ 0 ∧ ∃ i : ℕ, ∃ z : ℤ, |z| < W ∧ x = 2 ^ i * z := by
  simp [reserve]

theorem card_reserve_le {L m : ℕ} [NeZero L] (hm : 0 < m) (h2 : (2 : ZMod L) ^ m = 1) (W : ℕ) :
    (reserve L W).card ≤ m * (2 * W) := by
  classical
  have hs : reserve L W ⊆ (range m ×ˢ Ioo (-(W : ℤ)) W).image fun p => 2 ^ p.1 * (p.2 : ZMod L) := by
    intro x hx
    obtain ⟨-, i, z, hz, rfl⟩ := mem_reserve.mp hx
    exact mem_image.mpr ⟨(i % m, z), by simpa [Nat.mod_lt _ hm] using abs_lt.mp hz,
      by simp [← pow_eq_pow_mod i h2]⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_product, card_range, Int.card_Ioo]
  exact Nat.mul_le_mul_left _ (by omega)

theorem exists_reserve (δ : ℝ) (hδ : 0 < δ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ R : Finset (ZMod (2 ^ m - 1)),
    0 ∉ R ∧ (∀ x ∈ R, 2 * x ∈ R) ∧ (∀ x ∈ R, -x ∈ R) ∧ (R.card : ℝ) ≤ δ * (2 ^ m - 1 : ℕ) ∧
    ∀ V S : ZMod (2 ^ m - 1), ∃ Y : ZMod (2 ^ m - 1),
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R := by
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))).eventually_le_const
    (show (0 : ℝ) < δ / 48 by positivity)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hlim
  refine ⟨6 * K₀ + 18, fun m hm => ?_⟩
  obtain ⟨K, r, hr, hr3, hK, hmK⟩ : ∃ K r, 5 * K + r = m ∧ 3 ≤ r ∧ K₀ ≤ K ∧ m ≤ 12 * K :=
    ⟨m / 6, m - 5 * (m / 6), by omega, by omega, by omega, by omega⟩
  have hL : 2 ^ m = (2 ^ m - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have h8 : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (by omega)
  have hWK : 2 ^ (m - K) * 2 ^ K = 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hden : 4 * (m : ℝ) ≤ δ * 2 ^ K := by
    have h := hK₀ K hK
    rw [pow_one, div_le_iff₀ (by positivity)] at h
    have : (m : ℝ) ≤ 12 * K := by exact_mod_cast hmK
    linarith
  generalize 2 ^ m - 1 = L at *
  have : NeZero L := ⟨by omega⟩
  have h2 : (2 : ZMod L) ^ m = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod L) hL
    simpa using this
  have h2' : (2 : ZMod L) * 2 ^ (m - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), h2]
  have hdbl : ∀ x ∈ reserve L (2 ^ (m - K) : ℕ), 2 * x ∈ reserve L (2 ^ (m - K) : ℕ) := by
    intro x hx
    obtain ⟨h0, i, z, hz, rfl⟩ := mem_reserve.mp hx
    refine mem_reserve.mpr ⟨fun h => h0 ?_, i + 1, z, hz, by ring⟩
    linear_combination (2 : ZMod L) ^ (m - 1) * h - 2 ^ i * (z : ZMod L) * h2'
  have hneg : ∀ x ∈ reserve L (2 ^ (m - K) : ℕ), -x ∈ reserve L (2 ^ (m - K) : ℕ) := by
    intro x hx
    obtain ⟨h0, i, z, hz, rfl⟩ := mem_reserve.mp hx
    exact mem_reserve.mpr ⟨neg_ne_zero.mpr h0, i, -z, by rwa [abs_neg], by push_cast; ring⟩
  refine ⟨reserve L (2 ^ (m - K) : ℕ), fun h => (mem_reserve.mp h).1 rfl, hdbl, hneg, ?_, ?_⟩
  · have hc : ((reserve L (2 ^ (m - K) : ℕ)).card : ℝ) ≤ m * (2 * 2 ^ (m - K)) := by
      exact_mod_cast card_reserve_le (by omega) h2 (2 ^ (m - K))
    have hWK' : (2 : ℝ) ^ (m - K) * 2 ^ K = L + 1 := by exact_mod_cast hWK.trans hL
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have h := mul_le_mul_of_nonneg_right hden (show (0 : ℝ) ≤ 2 ^ (m - K) by positivity)
    have h' : δ * 2 ^ K * 2 ^ (m - K) = δ * (L + 1) := by rw [← hWK']; ring
    have := mul_le_mul_of_nonneg_left hL1 hδ.le
    linarith
  · intro V S
    classical
    let a : ℕ → ZMod L := fun j => match j with
      | 0 => 0 | 1 => V + 2 * S | 2 => 2 ^ (m - 1) * (V + 2 * S) | 3 => S | _ => V + S
    obtain ⟨N, hN⟩ := exists_arc hL (by omega) a (W := (2 ^ (m - K) : ℕ))
      (by exact_mod_cast hWK) 5 r hr
    -- six consecutive candidates, at most five of them make a label zero
    obtain ⟨y, hy, hya⟩ : ∃ y ∈ (range 6).image fun e : ℕ => ((N + e : ℤ) : ZMod L),
        y ∉ (range 5).image a := by
      apply exists_mem_not_mem_of_card_lt_card
      rw [card_image_of_injOn (s := range 6), card_range]
      · exact card_image_le.trans_lt (by simp)
      · intro e he f hf h
        simp only [coe_range, Set.mem_Iio] at he hf
        push_cast at h
        have := congrArg ZMod.val (add_left_cancel h)
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    have h8r : (2 : ℤ) ^ 3 ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr3
    have he6 := mem_range.mp he
    have key : ∀ j < 5, a j - ((N + e : ℤ) : ZMod L) ∈ reserve L (2 ^ (m - K) : ℕ) := fun j hj =>
      mem_reserve.mpr ⟨fun h => hya (mem_image.mpr ⟨j, mem_range.mpr hj, sub_eq_zero.mp h⟩),
        hN _ (by omega) (by omega) j hj⟩
    refine ⟨((N + e : ℤ) : ZMod L), ?_, key 1 (by norm_num), ?_, key 3 (by norm_num),
      key 4 (by norm_num)⟩
    · simpa [a] using hneg _ (key 0 (by norm_num))
    · convert hdbl _ (key 2 (by norm_num)) using 1
      change _ = 2 * (2 ^ (m - 1) * (V + 2 * S) - _)
      linear_combination -(V + 2 * S) * h2'

end LargeTrees.ManyLeaves
