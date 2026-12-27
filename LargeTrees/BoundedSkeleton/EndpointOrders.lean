import Mathlib

/-!
# Endpoint orders (Younso, `alpha_tail_merge.tex`, "Endpoint orders used throughout")

Two classes of sizes `b + δ` and `b` (`δ ∈ {0, 1}`), indexed from zero. An *endpoint order* lists all
`2b + δ` vertices alternately, first class first, so that the consecutive index sums are exactly
`0, …, 2b + δ - 2`, starting at index `e` of the first class and ending at index `b + δ - 1 - e`.
With actual ranks `b + i` (first class) and `b - 1 - j` (second class) a sum `s` becomes the difference
`s + 1`, so an endpoint order is an alpha labelling of the path `P_{2b+δ}` with prescribed ends.

Here an order is a function `v : ℕ → ℕ` read at positions `0, …, 2b + δ - 1`: even positions belong to
the first class, odd positions to the second.

Main result `exists_isEO`: an endpoint order exists iff `e < b + δ` and not `δ = 1 ∧ 0 < b ∧ 2e = b`
(the "if" direction, which is what the construction uses). The proof follows the paper's induction:
zigzag for `e = 0`, reflection of both classes, the even base case `b = 2e + 1`, and concatenation with
a block of width `p = e + 1` (or `e + 2` when `δ = 1` and `b = 3e + 1`).
Replayed by computer before formalization (brute force for `b ≤ 6`, construction for `b ≤ 120`).
-/

namespace LargeTrees.BoundedSkeleton

open Set

/-- `f` maps `{0, …, n-1}` injectively into itself (hence bijectively). -/
def PermOn (f : ℕ → ℕ) (n : ℕ) : Prop := MapsTo f (Iio n) (Iio n) ∧ InjOn f (Iio n)

/-- An endpoint order of widths `(b + δ, b)` from `e`. -/
structure IsEO (b δ e : ℕ) (v : ℕ → ℕ) : Prop where
  start : v 0 = e
  stop : v (2 * b + δ - 1) = b + δ - 1 - e
  evens : PermOn (fun k => v (2 * k)) (b + δ)
  odds : PermOn (fun k => v (2 * k + 1)) b
  sums : PermOn (fun k => v k + v (k + 1)) (2 * b + δ - 1)

/-- Values at positions of an endpoint order lie in their class. -/
theorem IsEO.bound {b δ e : ℕ} {v : ℕ → ℕ} (h : IsEO b δ e v) (hδ : δ ≤ 1) {k : ℕ}
    (hk : k < 2 * b + δ) : v k < if k % 2 = 0 then b + δ else b := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have := h.evens.1 (show j ∈ Iio (b + δ) from mem_Iio.2 (by omega))
    simp only [mem_Iio] at this
    simp only [Nat.mul_mod_right, if_true]; exact this
  · have := h.odds.1 (show j ∈ Iio b from mem_Iio.2 (by omega))
    simp only [mem_Iio] at this
    have h2 : (2 * j + 1) % 2 = 1 := by omega
    simp only [h2, one_ne_zero, if_false]; exact this

/-! ### Zigzag: `e = 0` -/

theorem isEO_zigzag (b δ : ℕ) (hδ : δ ≤ 1) (hb : 0 < b + δ) : IsEO b δ 0 (fun k => k / 2) where
  start := by simp
  stop := by omega
  evens := ⟨fun k hk => by simp only [mem_Iio] at hk ⊢; omega,
    fun k _ k' _ h => by simp only at h; omega⟩
  odds := ⟨fun k hk => by simp only [mem_Iio] at hk ⊢; omega,
    fun k _ k' _ h => by simp only at h; omega⟩
  sums := ⟨fun k hk => by simp only [mem_Iio] at hk ⊢; omega,
    fun k _ k' _ h => by simp only at h; omega⟩

/-! ### The even base case `b = 2e + 1`, `δ = 0` -/

/-- The two lists `e - ⌈i/2⌉` and `2e - ⌊i/2⌋` (`0 ≤ i ≤ 2e`), concatenated. -/
def evenBase (e : ℕ) : ℕ → ℕ := fun i =>
  if i ≤ 2 * e then e - (i + 1) / 2 else 2 * e - (i - (2 * e + 1)) / 2

theorem isEO_evenBase (e : ℕ) : IsEO (2 * e + 1) 0 e (evenBase e) where
  start := by simp [evenBase]
  stop := by simp only [evenBase]; split_ifs <;> omega
  evens := ⟨fun k hk => by simp only [mem_Iio, evenBase] at hk ⊢; split_ifs <;> omega,
    fun k hk k' hk' h => by
      simp only [mem_Iio, evenBase] at hk hk' h; split_ifs at h <;> omega⟩
  odds := ⟨fun k hk => by simp only [mem_Iio, evenBase] at hk ⊢; split_ifs <;> omega,
    fun k hk k' hk' h => by
      simp only [mem_Iio, evenBase] at hk hk' h; split_ifs at h <;> omega⟩
  sums := ⟨fun k hk => by simp only [mem_Iio, evenBase] at hk ⊢; split_ifs <;> omega,
    fun k hk k' hk' h => by
      simp only [mem_Iio, evenBase] at hk hk' h; split_ifs at h <;> omega⟩

/-! ### Reflecting both classes -/

/-- Reflect both classes: `i ↦ b + δ - 1 - i` on the first, `j ↦ b - 1 - j` on the second. -/
def reflect (b δ : ℕ) (v : ℕ → ℕ) : ℕ → ℕ := fun k =>
  if k % 2 = 0 then b + δ - 1 - v k else b - 1 - v k

theorem IsEO.reflect {b δ e : ℕ} {v : ℕ → ℕ} (h : IsEO b δ e v) (hδ : δ ≤ 1) (he : e < b + δ) :
    IsEO b δ (b + δ - 1 - e) (reflect b δ v) where
  start := by simp only [LargeTrees.BoundedSkeleton.reflect, Nat.zero_mod, if_true, h.start]
  stop := by
    have hs := h.stop
    simp only [LargeTrees.BoundedSkeleton.reflect]
    split_ifs <;> omega
  evens := by
    refine ⟨fun k hk => ?_, fun k hk k' hk' hkk => ?_⟩
    · have := h.evens.1 hk
      simp only [mem_Iio, LargeTrees.BoundedSkeleton.reflect, Nat.mul_mod_right, if_true] at this ⊢; omega
    · have h1 := h.evens.1 hk
      have h2 := h.evens.1 hk'
      simp only [mem_Iio, LargeTrees.BoundedSkeleton.reflect, Nat.mul_mod_right, if_true] at h1 h2 hkk
      exact h.evens.2 hk hk' (by simp only; omega)
  odds := by
    have hm : ∀ k, (2 * k + 1) % 2 = 1 := fun k => by omega
    refine ⟨fun k hk => ?_, fun k hk k' hk' hkk => ?_⟩
    · have := h.odds.1 hk
      simp only [mem_Iio, LargeTrees.BoundedSkeleton.reflect, hm, one_ne_zero, if_false] at this ⊢; omega
    · have h1 := h.odds.1 hk
      have h2 := h.odds.1 hk'
      simp only [mem_Iio, LargeTrees.BoundedSkeleton.reflect, hm, one_ne_zero, if_false] at h1 h2 hkk
      exact h.odds.2 hk hk' (by simp only; omega)
  sums := by
    -- each reflected sum is `2b + δ - 2 - s` for the original sum `s`
    have key : ∀ k, k < 2 * b + δ - 1 →
        LargeTrees.BoundedSkeleton.reflect b δ v k + LargeTrees.BoundedSkeleton.reflect b δ v (k + 1) =
          2 * b + δ - 2 - (v k + v (k + 1)) ∧ v k + v (k + 1) ≤ 2 * b + δ - 2 := by
      intro k hk
      have b1 := h.bound hδ (show k < 2 * b + δ by omega)
      have b2 := h.bound hδ (show k + 1 < 2 * b + δ by omega)
      simp only [LargeTrees.BoundedSkeleton.reflect]
      split_ifs at b1 b2 ⊢ <;> omega
    refine ⟨fun k hk => ?_, fun k hk k' hk' hkk => ?_⟩
    · have := h.sums.1 hk
      simp only [mem_Iio] at hk this ⊢
      have := key k hk
      omega
    · have a1 := key k (mem_Iio.1 hk)
      have a2 := key k' (mem_Iio.1 hk')
      simp only at hkk
      exact h.sums.2 hk hk' (by simp only; omega)

/-! ### Concatenation with a block of width `p` -/

/-- A block `v` of widths `(p, p)` followed by `w` with all indices raised by `p`. -/
def concat (p : ℕ) (v w : ℕ → ℕ) : ℕ → ℕ := fun k => if k < 2 * p then v k else w (k - 2 * p) + p

theorem IsEO.concat {p c δ e : ℕ} {v w : ℕ → ℕ} (hδ : δ ≤ 1) (hp : 0 < p)
    (hv : IsEO p 0 e v) (hw : IsEO c δ e w) (he : e < c + δ) :
    IsEO (p + c) δ e (LargeTrees.BoundedSkeleton.concat p v w) where
  start := by simp [LargeTrees.BoundedSkeleton.concat, hp, hv.start]
  stop := by
    have hs := hw.stop
    simp only [LargeTrees.BoundedSkeleton.concat]
    rw [if_neg (by omega), show 2 * (p + c) + δ - 1 - 2 * p = 2 * c + δ - 1 by omega, hs]
    omega
  evens := by
    have V : ∀ k, k < p → v (2 * k) < p := fun k hk => by
      simpa using hv.evens.1 (show k ∈ Iio (p + 0) from mem_Iio.2 (by omega))
    have W : ∀ k, p ≤ k → k < p + c + δ → w (2 * k - 2 * p) < c + δ := fun k h1 h2 => by
      rw [show 2 * k - 2 * p = 2 * (k - p) by omega]
      simpa using hw.evens.1 (show k - p ∈ Iio (c + δ) from mem_Iio.2 (by omega))
    refine ⟨fun k hk => ?_, fun k hk k' hk' hkk => ?_⟩
    · simp only [mem_Iio, LargeTrees.BoundedSkeleton.concat] at hk ⊢
      split_ifs with h1
      · have := V k (by omega); omega
      · have := W k (by omega) (by omega); omega
    · simp only [mem_Iio, LargeTrees.BoundedSkeleton.concat] at hk hk' hkk
      split_ifs at hkk with h1 h2 h2
      · exact hv.evens.2 (show k ∈ Iio (p + 0) from mem_Iio.2 (by omega))
          (show k' ∈ Iio (p + 0) from mem_Iio.2 (by omega)) hkk
      · have := V k (by omega); omega
      · have := V k' (by omega); omega
      · have e1 : w (2 * (k - p)) = w (2 * (k' - p)) := by
          rw [show 2 * (k - p) = 2 * k - 2 * p by omega, show 2 * (k' - p) = 2 * k' - 2 * p by omega]
          omega
        have := hw.evens.2 (show k - p ∈ Iio (c + δ) from mem_Iio.2 (by omega))
          (show k' - p ∈ Iio (c + δ) from mem_Iio.2 (by omega)) e1
        omega
  odds := by
    have V : ∀ k, k < p → v (2 * k + 1) < p := fun k hk => by
      simpa using hv.odds.1 (show k ∈ Iio p from mem_Iio.2 hk)
    have W : ∀ k, p ≤ k → k < p + c → w (2 * k + 1 - 2 * p) < c := fun k h1 h2 => by
      rw [show 2 * k + 1 - 2 * p = 2 * (k - p) + 1 by omega]
      simpa using hw.odds.1 (show k - p ∈ Iio c from mem_Iio.2 (by omega))
    refine ⟨fun k hk => ?_, fun k hk k' hk' hkk => ?_⟩
    · simp only [mem_Iio, LargeTrees.BoundedSkeleton.concat] at hk ⊢
      split_ifs with h1
      · have := V k (by omega); omega
      · have := W k (by omega) (by omega); omega
    · simp only [mem_Iio, LargeTrees.BoundedSkeleton.concat] at hk hk' hkk
      split_ifs at hkk with h1 h2 h2
      · exact hv.odds.2 (show k ∈ Iio p from mem_Iio.2 (by omega))
          (show k' ∈ Iio p from mem_Iio.2 (by omega)) hkk
      · have := V k (by omega); omega
      · have := V k' (by omega); omega
      · have e1 : w (2 * (k - p) + 1) = w (2 * (k' - p) + 1) := by
          rw [show 2 * (k - p) + 1 = 2 * k + 1 - 2 * p by omega,
            show 2 * (k' - p) + 1 = 2 * k' + 1 - 2 * p by omega]
          omega
        have := hw.odds.2 (show k - p ∈ Iio c from mem_Iio.2 (by omega))
          (show k' - p ∈ Iio c from mem_Iio.2 (by omega)) e1
        omega
  sums := by
    have hvs := hv.stop
    have hws := hw.start
    simp only [add_zero] at hvs
    have hep : e < p := by
      have := hv.evens.1 (show 0 ∈ Iio (p + 0) from mem_Iio.2 (by omega))
      simpa [hv.start] using this
    -- the value of the concatenated sum at `k`, by position
    have val : ∀ k, k < 2 * (p + c) + δ - 1 →
        (k < 2 * p - 1 → LargeTrees.BoundedSkeleton.concat p v w k + LargeTrees.BoundedSkeleton.concat p v w (k + 1) =
          v k + v (k + 1)) ∧
        (k = 2 * p - 1 → LargeTrees.BoundedSkeleton.concat p v w k + LargeTrees.BoundedSkeleton.concat p v w (k + 1) =
          2 * p - 1) ∧
        (2 * p ≤ k → LargeTrees.BoundedSkeleton.concat p v w k + LargeTrees.BoundedSkeleton.concat p v w (k + 1) =
          w (k - 2 * p) + w (k - 2 * p + 1) + 2 * p) := by
      intro k _
      refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
      · simp only [LargeTrees.BoundedSkeleton.concat]; rw [if_pos (by omega), if_pos (by omega)]
      · subst h1
        simp only [LargeTrees.BoundedSkeleton.concat]
        rw [if_pos (by omega), if_neg (by omega), show 2 * p - 1 + 1 - 2 * p = 0 by omega, hws, hvs]
        omega
      · simp only [LargeTrees.BoundedSkeleton.concat]
        rw [if_neg (by omega), if_neg (by omega), show k + 1 - 2 * p = k - 2 * p + 1 by omega]
        omega
    have V : ∀ k, k < 2 * p - 1 → v k + v (k + 1) < 2 * p - 1 := fun k hk => by
      simpa using hv.sums.1 (show k ∈ Iio (2 * p + 0 - 1) from mem_Iio.2 (by omega))
    have W : ∀ k, 2 * p ≤ k → k < 2 * (p + c) + δ - 1 →
        w (k - 2 * p) + w (k - 2 * p + 1) < 2 * c + δ - 1 := fun k h1 h2 => by
      simpa using hw.sums.1 (show k - 2 * p ∈ Iio (2 * c + δ - 1) from mem_Iio.2 (by omega))
    refine ⟨fun k hk => ?_, fun k hk k' hk' hkk => ?_⟩
    · simp only [mem_Iio] at hk ⊢
      obtain ⟨a1, a2, a3⟩ := val k hk
      rcases lt_trichotomy k (2 * p - 1) with h1 | h1 | h1
      · rw [a1 h1]; have := V k h1; omega
      · rw [a2 h1]; omega
      · rw [a3 (by omega)]; have := W k (by omega) hk; omega
    · simp only [mem_Iio] at hk hk'
      simp only at hkk
      obtain ⟨a1, a2, a3⟩ := val k hk
      obtain ⟨b1, b2, b3⟩ := val k' hk'
      rcases lt_trichotomy k (2 * p - 1) with h1 | h1 | h1 <;>
        rcases lt_trichotomy k' (2 * p - 1) with h2 | h2 | h2
      · rw [a1 h1, b1 h2] at hkk
        exact hv.sums.2 (show k ∈ Iio (2 * p + 0 - 1) from mem_Iio.2 (by omega))
          (show k' ∈ Iio (2 * p + 0 - 1) from mem_Iio.2 (by omega)) hkk
      · rw [a1 h1, b2 h2] at hkk; have := V k h1; omega
      · rw [a1 h1, b3 (by omega)] at hkk; have := V k h1; omega
      · rw [a2 h1, b1 h2] at hkk; have := V k' h2; omega
      · omega
      · rw [a2 h1, b3 (by omega)] at hkk; omega
      · rw [a3 (by omega), b1 h2] at hkk; have := V k' h2; omega
      · rw [a3 (by omega), b2 h2] at hkk; omega
      · rw [a3 (by omega), b3 (by omega)] at hkk
        have e1 : w (k - 2 * p) + w (k - 2 * p + 1) = w (k' - 2 * p) + w (k' - 2 * p + 1) := by omega
        have := hw.sums.2 (show k - 2 * p ∈ Iio (2 * c + δ - 1) from mem_Iio.2 (by omega))
          (show k' - 2 * p ∈ Iio (2 * c + δ - 1) from mem_Iio.2 (by omega)) e1
        omega

/-! ### Existence -/

/-- **AT.1.** An endpoint order of widths `(b + δ, b)` from `e` exists whenever `e < b + δ`, except for
`δ = 1`, `b > 0`, `2e = b` (where the two ends would coincide). -/
theorem exists_isEO : ∀ b δ e : ℕ, δ ≤ 1 → e < b + δ → ¬ (δ = 1 ∧ 0 < b ∧ 2 * e = b) →
    ∃ v, IsEO b δ e v := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  have small : ∀ δ e, δ ≤ 1 → e < b + δ → ¬ (δ = 1 ∧ 0 < b ∧ 2 * e = b) → 2 * e ≤ b + δ - 1 →
      ∃ v, IsEO b δ e v := by
    intro δ e hδ he hx hs
    rcases Nat.eq_zero_or_pos e with rfl | he0
    · exact ⟨_, isEO_zigzag b δ hδ (by omega)⟩
    by_cases hbase : δ = 0 ∧ b = 2 * e + 1
    · obtain ⟨rfl, rfl⟩ := hbase
      exact ⟨_, isEO_evenBase e⟩
    have step : ∀ p, 0 < p → p < b → e < p → e < b - p + δ →
        ¬ (δ = 1 ∧ 0 < b - p ∧ 2 * e = b - p) → ∃ v, IsEO b δ e v := by
      intro p hp0 hpb hep hep' hx'
      obtain ⟨v, hv⟩ := ih p hpb 0 e (by omega) (by omega) (by omega)
      obtain ⟨w, hw⟩ := ih (b - p) (by omega) δ e hδ hep' hx'
      have := hv.concat hδ hp0 hw hep'
      rw [show p + (b - p) = b by omega] at this
      exact ⟨_, this⟩
    by_cases hq : δ = 1 ∧ b = 3 * e + 1
    · exact step (e + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact step (e + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  intro δ e hδ he hx
  by_cases hs : 2 * e ≤ b + δ - 1
  · exact small δ e hδ he hx hs
  · obtain ⟨v, hv⟩ := small δ (b + δ - 1 - e) hδ (by omega) (by omega) (by omega)
    have := hv.reflect hδ (by omega)
    rw [show b + δ - 1 - (b + δ - 1 - e) = e by omega] at this
    exact ⟨_, this⟩

end LargeTrees.BoundedSkeleton
