import LargeTrees.ManyLeaves.Walk

/-!
# Class 2, large sites: the walk with two offsets

The walk of `walk_steps` between two further steps with a label `a`. `kq n k` is the number of site labels that the value at time `k`
contains besides the site itself, `cq` its constant part; both are fixed before the site labels are chosen.
**`walk_two`**: the walk; **`cq_inj`**: `kq` and `cq` determine the time.
-/

open Finset

namespace LargeTrees.ManyLeaves

def kq (n k : ℕ) : ℕ := if k = 0 then 0 else if k = 1 ∨ k = 2 * n + 3 then 1 else if k % 2 = 0 then 2 else 3

def cq (n : ℕ) (t : ℕ → ℕ) (M₀ p s : ℤ) (k : ℕ) : ℤ :=
  if k ≤ 1 then p else if k = 2 * n + 3 then 0 else if k % 2 = 0 then s * M₀ * t (k / 2 - 1)
    else M₀ * (if s = 1 then (t (k / 2) : ℤ) else -t (k / 2 - 1))

theorem kq_le (n k : ℕ) : kq n k ≤ 3 := by unfold kq; split_ifs <;> omega

theorem kq_zero {n k : ℕ} (h : kq n k = 0) : k = 0 := by unfold kq at h; split_ifs at h with h1; exact h1

theorem kq_even {n i : ℕ} (h : 1 ≤ i) : kq n (2 * i) = 2 := by
  unfold kq; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem kq_odd {n i : ℕ} (h : 1 ≤ i) (h' : i ≤ n) : kq n (2 * i + 1) = 3 := by
  unfold kq; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem cq_even {n i : ℕ} {t : ℕ → ℕ} {M₀ p s : ℤ} (h : 1 ≤ i) : cq n t M₀ p s (2 * i) = s * M₀ * t (i - 1) := by
  unfold cq; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 2 * i / 2 - 1 = i - 1 by omega]

theorem cq_odd {n i : ℕ} {t : ℕ → ℕ} {M₀ p s : ℤ} (h : 1 ≤ i) (h' : i ≤ n) :
    cq n t M₀ p s (2 * i + 1) = M₀ * (if s = 1 then (t i : ℤ) else -t (i - 1)) := by
  unfold cq
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (2 * i + 1) / 2 = i by omega]

/-- Digits of a multiple of `M₀`. -/
theorem exists_digits {h : ℕ → ℕ} {c : ℕ} (h0 : h 0 = 1) (hpos : ∀ i, 0 < h i) (hc : ∀ i, h (i + 1) ≤ c * h i) (r : ℕ) {M₀ p : ℤ}
    (hM : 0 < M₀) (hd : M₀ ∣ p) (hp : |p| < M₀ * (c * h r)) : ∃ (n : ℕ) (t j : ℕ → ℕ) (s : ℤ), n ≤ c * (r + 1) ∧ (s = 1 ∨ s = -1) ∧
      p = s * M₀ * t 0 ∧ t n = 0 ∧ ∀ i < n, j i ≤ r ∧ t i = t (i + 1) + h (j i) := by
  obtain ⟨q, rfl⟩ := hd
  rw [abs_mul, abs_of_pos hM] at hp
  have h1 : q.natAbs < c * h r := by
    have := lt_of_mul_lt_mul_left hp hM.le
    rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  obtain ⟨n, hn, t, j, t0, tn, H⟩ := exists_down h0 hpos hc r _ h1
  rcases Int.natAbs_eq q with e | e
  · exact ⟨n, t, j, 1, hn, Or.inl rfl, by rw [t0, one_mul, ← e], tn, H⟩
  · exact ⟨n, t, j, -1, hn, Or.inr rfl, by rw [t0]; nth_rewrite 1 [e]; ring, tn, H⟩

variable {h : ℕ → ℕ} {r n : ℕ} {t j : ℕ → ℕ} {M₀ p s : ℤ}

theorem walk_two (htn : t n = 0) (hstep : ∀ i < n, j i ≤ r ∧ t i = t (i + 1) + h (j i)) (hs : s = 1 ∨ s = -1) (hp : p = s * M₀ * t 0)
    (a o : ℤ) (b : ℕ → ℤ) (hb : ∀ i ≤ r, b (i + 1) = b 0 + M₀ * h i) :
    ∃ (π e : ℕ → ℤ) (w : ℕ → Option (Option ℕ)), π 0 = p ∧ π (2 * n + 4) = 0 ∧
      (∀ i < 2 * n + 4, (e i = 1 ∨ e i = -1) ∧ (∀ q, w i = some (some q) → q ≤ r + 1) ∧
        π (i + 1) = π i + e i * (w i).elim a fun y => y.elim o b) ∧
      ∀ k < 2 * n + 4, π k = cq n t M₀ p s k - (if 1 ≤ kq n k then a else 0) - (if 2 ≤ kq n k then o else 0) -
        if 3 ≤ kq n k then b 0 else 0 := by
  obtain ⟨π, e, w, w1, w2, w3, w4, w5⟩ := walk_steps rfl htn hstep hs hp o b hb
  refine ⟨fun k => if k = 0 then p else if k = 2 * n + 4 then 0 else π (k - 1) - a,
    fun k => if k = 0 then -1 else if k = 2 * n + 3 then 1 else e (k - 1),
    fun k => if k = 0 ∨ k = 2 * n + 3 then none else some (w (k - 1)), if_pos rfl, by simp, fun i hi => ?_, fun k hk => ?_⟩
  · simp only
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · refine ⟨by simp, fun q hq => by simp at hq, ?_⟩
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl, if_pos (Or.inl rfl)]
      simp only [Option.elim, zero_add, Nat.sub_self]; rw [w1]; ring
    by_cases h1 : i = 2 * n + 3
    · refine ⟨by simp [h1], fun q hq => by simp [h1] at hq, ?_⟩
      rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1, if_pos (Or.inr h1),
        show i - 1 = 2 * n + 2 by omega, w2]
      simp only [Option.elim]; ring
    · obtain ⟨c1, c2, c3⟩ := w3 (i - 1) (by omega)
      rw [if_neg (by omega), if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      refine ⟨c1, fun q hq => c2 q (Option.some.inj hq), ?_⟩
      rw [show i + 1 - 1 = i - 1 + 1 by omega, c3]
      simp only [Option.elim_some]; ring
  · simp only
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp [kq, cq]
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases h1 : k = 1
    · subst h1; simp [kq, cq, w1]
    by_cases h2 : k = 2 * n + 3
    · rw [show k - 1 = 2 * n + 2 by omega, w2, h2]; simp [kq, cq]
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have := w4 (i - 1) (by omega)
      rw [show 2 * (i - 1) + 1 = 2 * i - 1 by omega] at this
      rw [kq_even (by omega), cq_even (by omega), this]; norm_num; ring
    · have := w5 (i - 1) (by omega)
      rw [show 2 * (i - 1) + 2 = 2 * i + 1 - 1 by omega, show i - 1 + 1 = i by omega] at this
      rw [kq_odd (by omega) (by omega), cq_odd (by omega) (by omega), this]; norm_num; ring

theorem cq_inj (hM : 0 < M₀) (hpos : ∀ i, 0 < h i) (hstep : ∀ i < n, j i ≤ r ∧ t i = t (i + 1) + h (j i)) (hs : s = 1 ∨ s = -1) (hp : p ≠ 0)
    {k k' : ℕ} (hk : k < 2 * n + 4) (hk' : k' < 2 * n + 4) (e : kq n k = kq n k') (e' : cq n t M₀ p s k = cq n t M₀ p s k') : k = k' := by
  have dec' : ∀ d i, i + d + 1 ≤ n → t (i + d + 1) < t i := fun d i => by
    induction d with
    | zero => intro h2; have h3 := (hstep i (by omega)).2; have := hpos (j i); rw [add_zero]; omega
    | succ d ih => intro h2; have h3 := ih (by omega); have h4 := (hstep (i + d + 1) (by omega)).2; rw [← add_assoc]; omega
  have dec : ∀ i i', i < i' → i' ≤ n → t i' < t i := fun i i' h1 h2 => by
    have := dec' (i' - i - 1) i (by omega); rwa [show i + (i' - i - 1) + 1 = i' by omega] at this
  have inj : ∀ i i', i ≤ n → i' ≤ n → t i = t i' → i = i' := fun i i' h1 h2 e => by
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd e (dec _ _ h h2).ne'
    · exact h
    · exact absurd e (dec _ _ h h1).ne
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  -- the four kinds of times
  have cases4 : ∀ k < 2 * n + 4, k = 0 ∨ k = 1 ∨ k = 2 * n + 3 ∨ (∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ k = 2 * i) ∨ ∃ i, 1 ≤ i ∧ i ≤ n ∧ k = 2 * i + 1 :=
    fun k hk => by
      rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
      · by_cases h : i = 0
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, by omega, by omega, rfl⟩)))
      · by_cases h : i = 0
        · exact Or.inr (Or.inl (by omega))
        by_cases h' : i = n + 1
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by omega, by omega, rfl⟩)))
  have v0 : kq n 0 = 0 := by simp [kq]
  have v1 : kq n 1 = 1 ∧ cq n t M₀ p s 1 = p := by simp [kq, cq]
  have v2 : kq n (2 * n + 3) = 1 ∧ cq n t M₀ p s (2 * n + 3) = 0 := by simp [kq, cq]
  rcases cases4 k hk with rfl | rfl | rfl | ⟨i, i1, i2, rfl⟩ | ⟨i, i1, i2, rfl⟩ <;>
    rcases cases4 k' hk' with rfl | rfl | rfl | ⟨i', i1', i2', rfl⟩ | ⟨i', i1', i2', rfl⟩ <;>
    first
    | rfl
    | (exfalso; simp only [v0, v1.1, v2.1, kq_even i1, kq_even i1', kq_odd i1 i2, kq_odd i1' i2'] at e; omega)
    | (exfalso; simp only [v0, v1.1, v2.1, kq_even i1, kq_odd i1 i2] at e; omega)
    | (exfalso; simp only [v0, v1.1, v2.1, kq_even i1', kq_odd i1' i2'] at e; omega)
    | (exfalso; simp only [v0, v1.1, v2.1] at e; omega)
    | skip
  · rw [cq_even i1, cq_even i1'] at e'
    have := inj (i - 1) (i' - 1) (by omega) (by omega) (by exact_mod_cast mul_left_cancel₀ (mul_ne_zero s0 hM.ne') e')
    omega
  · rw [cq_odd i1 i2, cq_odd i1' i2'] at e'
    have e2 := mul_left_cancel₀ hM.ne' e'
    split_ifs at e2 with h1
    · have := inj i i' (by omega) (by omega) (by exact_mod_cast e2); omega
    · have := inj (i - 1) (i' - 1) (by omega) (by omega) (by exact_mod_cast neg_injective e2); omega

theorem cq_one {k : ℕ} (h : kq n k = 1) : cq n t M₀ p s k = p ∨ cq n t M₀ p s k = 0 := by
  unfold kq at h
  split_ifs at h with h1 h2 h3
  · rcases h2 with rfl | rfl
    · left; simp [cq]
    · right; simp [cq]
  · omega
  · omega

theorem cq_dvd {Y : ℤ} (h1 : Y ∣ M₀) (h2 : Y ∣ p) (k : ℕ) : Y ∣ cq n t M₀ p s k := by
  unfold cq; split_ifs
  · exact h2
  · exact dvd_zero _
  · exact (h1.mul_left _).mul_right _
  · exact h1.mul_right _
  · exact h1.mul_right _

theorem cq_abs (hM : 0 < M₀) (hstep : ∀ i < n, j i ≤ r ∧ t i = t (i + 1) + h (j i)) (hs : s = 1 ∨ s = -1) (hp : p = s * M₀ * t 0) {k : ℕ}
    (hk : k < 2 * n + 4) : |cq n t M₀ p s k| ≤ |p| := by
  have le : ∀ i ≤ n, t i ≤ t 0 := fun i => by
    induction i with
    | zero => intro _; exact le_refl _
    | succ i ih => intro h1; have := ih (by omega); have := hstep i (by omega); omega
  have e : |p| = M₀ * t 0 := by
    rw [hp, abs_mul, abs_mul, abs_of_pos hM, Nat.abs_cast]; rcases hs with rfl | rfl <;> simp
  have key : ∀ i ≤ n, M₀ * (t i : ℤ) ≤ M₀ * t 0 := fun i hi => mul_le_mul_of_nonneg_left (by exact_mod_cast le i hi) hM.le
  unfold cq; split_ifs with h1 h2 h3 h4
  · exact le_refl _
  · rw [abs_zero]; exact abs_nonneg _
  · rw [e, abs_mul, abs_mul, abs_of_pos hM, Nat.abs_cast, show |s| = 1 by rcases hs with rfl | rfl <;> simp, one_mul]
    exact key _ (by omega)
  · rw [e, abs_mul, abs_of_pos hM, Nat.abs_cast]; exact key _ (by omega)
  · rw [e, abs_mul, abs_of_pos hM, abs_neg, Nat.abs_cast]; exact key _ (by omega)

end LargeTrees.ManyLeaves
