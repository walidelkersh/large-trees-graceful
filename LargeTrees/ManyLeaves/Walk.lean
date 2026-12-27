import Mathlib

/-!
# Class 2, large sites: the walk from a large label to zero

**`exists_down`**: with scales `h 0 = 1`, `h (i+1) ≤ c * h i`, every `N < c * h r` goes down to `0` in at most `c (r+1)` steps
`h j`, `j ≤ r`. **`walk_steps`**: such a descent of `abs p / M₀`, an offset site `o` and sites `b 0`, `b (j+1) = b 0 + M₀ h j` give the
walk used in `walk_bal`; its values are `p`, `s M₀ t - o`, `M₀ t' - o - b 0`, then `0`.
-/

open Finset

namespace LargeTrees.ManyLeaves

/-- A descent from `N` to `0` in `n` steps `h (j i)`, `j i ≤ r`. -/
def Down (h : ℕ → ℕ) (r n N : ℕ) : Prop :=
  ∃ t j : ℕ → ℕ, t 0 = N ∧ t n = 0 ∧ ∀ i < n, j i ≤ r ∧ t i = t (i + 1) + h (j i)

theorem Down.cons {h : ℕ → ℕ} {r n N j₀ : ℕ} (H : Down h r n N) (hj : j₀ ≤ r) : Down h r (n + 1) (N + h j₀) := by
  obtain ⟨t, j, h0, h1, h2⟩ := H
  refine ⟨fun i => if i = 0 then N + h j₀ else t (i - 1), fun i => if i = 0 then j₀ else j (i - 1), rfl, by simpa using h1,
    fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hp
  · simp [hj, h0]
  · have e : i - 1 + 1 = i := Nat.sub_add_cancel hp
    have := h2 (i - 1) (by omega)
    rw [e] at this
    simpa [hp.ne'] using this

theorem Down.mono {h : ℕ → ℕ} {r r' n N : ℕ} (H : Down h r n N) (hr : r ≤ r') : Down h r' n N := by
  obtain ⟨t, j, h0, h1, h2⟩ := H
  exact ⟨t, j, h0, h1, fun i hi => ⟨(h2 i hi).1.trans hr, (h2 i hi).2⟩⟩

theorem exists_down {h : ℕ → ℕ} {c : ℕ} (h0 : h 0 = 1) (hpos : ∀ i, 0 < h i) (hc : ∀ i, h (i + 1) ≤ c * h i) (r : ℕ) :
    ∀ N < c * h r, ∃ n ≤ c * (r + 1), Down h r n N := by
  have rep : ∀ {r n N : ℕ} (k : ℕ), Down h r n N → Down h r (n + k) (N + k * h r) := by
    intro r n N k H
    induction k with
    | zero => simpa using H
    | succ k ih =>
      have := ih.cons (le_refl r)
      rwa [add_assoc, add_assoc, ← Nat.succ_mul] at this
  have zero : ∀ r, Down h r 0 0 := fun r => ⟨fun _ => 0, fun _ => 0, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  induction r with
  | zero =>
    intro N hN
    rw [h0, mul_one] at hN
    refine ⟨N, by omega, ?_⟩
    have := rep N (zero 0)
    rwa [h0, mul_one, zero_add] at this
  | succ r ih =>
    intro N hN
    obtain ⟨n, hn, H⟩ := ih (N % h (r + 1)) ((Nat.mod_lt _ (hpos _)).trans_le (hc r))
    refine ⟨n + N / h (r + 1), ?_, ?_⟩
    · have : N / h (r + 1) < c := (Nat.div_lt_iff_lt_mul (hpos _)).2 hN
      rw [Nat.mul_succ c (r + 1)]; omega
    · have := rep (N / h (r + 1)) (H.mono (Nat.le_succ r))
      rwa [mul_comm, Nat.mod_add_div] at this

/-- The walk. `s = 1` for `p > 0`, `s = -1` for `p < 0`; `q i` is the converter used first in the `i`-th double step. -/
theorem walk_steps {h : ℕ → ℕ} {r n N : ℕ} {t j : ℕ → ℕ} (ht0 : t 0 = N) (htn : t n = 0)
    (hstep : ∀ i < n, j i ≤ r ∧ t i = t (i + 1) + h (j i)) {M₀ p s : ℤ} (hs : s = 1 ∨ s = -1) (hp : p = s * M₀ * N) (o : ℤ)
    (b : ℕ → ℤ) (hb : ∀ i ≤ r, b (i + 1) = b 0 + M₀ * h i) :
    ∃ (π e : ℕ → ℤ) (w : ℕ → Option ℕ), π 0 = p ∧ π (2 * n + 2) = 0 ∧
      (∀ i < 2 * n + 2, (e i = 1 ∨ e i = -1) ∧ (∀ q, w i = some q → q ≤ r + 1) ∧
        π (i + 1) = π i + e i * (w i).elim o b) ∧
      (∀ i ≤ n, π (2 * i + 1) = s * M₀ * t i - o) ∧
      ∀ i < n, π (2 * i + 2) = M₀ * (if s = 1 then (t (i + 1) : ℤ) else -t i) - o - b 0 := by
  obtain ⟨f, g, hf, hg, hfg, hu⟩ : ∃ f g : ℕ → ℕ, (∀ i < n, f i ≤ r + 1) ∧ (∀ i < n, g i ≤ r + 1) ∧
      (∀ i < n, b (f i) - b (g i) = s * M₀ * h (j i)) ∧
      ∀ i < n, s * M₀ * t i - o - b (f i) = M₀ * (if s = 1 then (t (i + 1) : ℤ) else -t i) - o - b 0 := by
    rcases hs with rfl | rfl
    · exact ⟨fun i => j i + 1, fun _ => 0, fun i hi => Nat.succ_le_succ (hstep i hi).1, fun _ _ => Nat.zero_le _,
        fun i hi => by simp only; rw [hb _ (hstep i hi).1]; ring, fun i hi => by
          have h2 : (t i : ℤ) = t (i + 1) + h (j i) := by exact_mod_cast (hstep i hi).2
          simp only [if_true]; rw [hb _ (hstep i hi).1, h2]; ring⟩
    · exact ⟨fun _ => 0, fun i => j i + 1, fun _ _ => Nat.zero_le _, fun i hi => Nat.succ_le_succ (hstep i hi).1,
        fun i hi => by simp only; rw [hb _ (hstep i hi).1]; ring, fun i hi => by
          simp only; rw [if_neg (by norm_num)]; ring⟩
  -- value, sign and site at time `i`
  obtain ⟨π, π0, πo, πe, πl⟩ : ∃ π : ℕ → ℤ, π 0 = p ∧ (∀ i, π (2 * i + 1) = s * M₀ * t i - o) ∧
      (∀ i < n, π (2 * i + 2) = s * M₀ * t i - o - b (f i)) ∧ π (2 * n + 2) = 0 := by
    refine ⟨fun k => if k = 0 then p else if k = 2 * n + 2 then 0 else if k % 2 = 1 then s * M₀ * t (k / 2) - o
      else s * M₀ * t (k / 2 - 1) - o - b (f (k / 2 - 1)), rfl, fun i => ?_, fun i hi => ?_, by simp⟩
    · simp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (2 * i + 1) / 2 = i by omega]
    · simp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (2 * i + 2) / 2 - 1 = i by omega]
  refine ⟨π, fun k => if k = 0 then -1 else if k % 2 = 1 ∧ k ≠ 2 * n + 1 then -1 else 1,
    fun k => if k = 0 ∨ k = 2 * n + 1 then none else if k % 2 = 1 then some (f (k / 2)) else some (g (k / 2 - 1)),
    π0, πl, fun k hk => ⟨?_, fun q hq => ?_, ?_⟩, fun i _ => πo i, fun i hi => (πe i hi).trans (hu i hi)⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only at hq
    split_ifs at hq with h1 h2
    · rw [← Option.some.inj hq]; exact hf _ (by omega)
    · rw [← Option.some.inj hq]; exact hg _ (by omega)
  · dsimp only
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have := πo 0
      rw [ht0, ← hp] at this
      simp only [mul_zero, zero_add] at this ⊢
      rw [this, π0]; simp; ring
    · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
      · -- from `2 i` to `2 i + 1`, `i ≥ 1`
        obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have hi : i < n := by omega
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          show 2 * (i + 1) / 2 - 1 = i by omega, πo (i + 1), show 2 * (i + 1) = 2 * i + 2 by ring, πe i hi]
        have h1 := hfg i hi
        have h2 : (t i : ℤ) = t (i + 1) + h (j i) := by exact_mod_cast (hstep i hi).2
        simp only [Option.elim]
        rw [h2]; linear_combination h1
      · by_cases hl : i = n
        · subst hl
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), πo i, htn, show 2 * i + 1 + 1 = 2 * i + 2 by ring, πl]
          simp
        · have hi : i < n := by omega
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), show (2 * i + 1) / 2 = i by omega,
            πo i, show 2 * i + 1 + 1 = 2 * i + 2 by ring, πe i hi]
          simp only [Option.elim]; ring

end LargeTrees.ManyLeaves
