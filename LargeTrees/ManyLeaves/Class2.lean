import LargeTrees.ManyLeaves.LargeSites
import LargeTrees.ManyLeaves.Remaining
import LargeTrees.Sequences

/-!
# Class 2

**`class2_holds`**: no sequence of failures has positive leaf density.
-/

open Finset Filter Topology RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

namespace LargeTrees.ManyLeaves

theorem exists_scale (n : ℕ) : ∃ y : ℕ, y ^ 60 ≤ n ∧ n < (y + 1) ^ 60 := by
  have h : ∃ y : ℕ, n < (y + 1) ^ 60 := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by omega) _)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0]; simp
  · have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    rw [Nat.sub_add_cancel h0, not_lt] at this; exact this

theorem scale_rpow {n y : ℕ} (h : y ^ 60 ≤ n) : (y : ℝ) ^ 59 ≤ (n : ℝ) ^ (1 - 1 / 60 : ℝ) := by
  have h1 : ((y : ℝ) ^ 60) ^ (1 - 1 / 60 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / 60 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  refine le_trans (le_of_eq ?_) h1
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg y)]
  norm_num

/-- One tree far out in a sequence of failures. -/
theorem class2_step {c₀ c ε : ℝ} {n y : ℕ} {G : SimpleGraph (Fin n)} (hc : 0 < c) (hc0 : 2 * c ≤ c₀)
    (H : ∀ (y₁ : ℕ) (Lg : Finset (Fin n)) (b a₀ : Fin n), y₁ ^ 60 ≤ n → n < (y₁ + 1) ^ 60 → b ∈ Lg → a₀ ∈ Lg → a₀ ≠ b → Lg.card ≤ 4 * y₁ ^ 2 →
      (∀ m ∈ Lg, y₁ ^ 58 ≤ pile G m) → (∀ m, m ≠ b → (pile G m : ℝ) ≤ ε * n) → ((∑ x ∈ univ \ Lg, pile G x : ℕ) : ℝ) ≤ ε * n →
      c * n ≤ (∑ x ∈ Lg.erase b, pile G x : ℕ) → Graceful G)
    (hy1 : y ^ 60 ≤ n) (hy2 : n < (y + 1) ^ 60) (hy : 2 ^ 60 ≤ y) {b : Fin n} (hb : ∀ v, v ≠ b → (pile G v : ℝ) ≤ min (ε / 2) c * n)
    (hl : c₀ * n ≤ ((∑ v ∈ univ.filter (fun v => v ≠ b ∧ (n : ℝ) ^ (1 - 1 / 60 : ℝ) < pile G v), pile G v : ℕ) : ℝ))
    (hm : ((∑ v ∈ univ.filter (fun v => v ≠ b ∧ (pile G v : ℝ) ≤ (n : ℝ) ^ (1 - 1 / 60 : ℝ)), pile G v : ℕ) : ℝ) ≤ ε / 2 * n) : Graceful G := by
  have y1 : 1 ≤ y := le_trans Nat.one_le_two_pow hy
  have n1 : 0 < n := lt_of_lt_of_le (Nat.pow_pos y1) hy1
  have nr : (0 : ℝ) < n := by exact_mod_cast n1
  have mε := mul_le_mul_of_nonneg_right (min_le_left (ε / 2) c) nr.le
  have mc := mul_le_mul_of_nonneg_right (min_le_right (ε / 2) c) nr.le
  obtain ⟨Lg, hLg⟩ : ∃ Lg : Finset (Fin n), Lg = univ.filter fun v => (n : ℝ) ^ (1 - 1 / 60 : ℝ) < pile G v := ⟨_, rfl⟩
  have mL : ∀ v, v ∈ Lg ↔ (n : ℝ) ^ (1 - 1 / 60 : ℝ) < pile G v := fun v => by rw [hLg, mem_filter]; exact and_iff_right (mem_univ v)
  have big : ∀ m ∈ Lg, y ^ 59 ≤ pile G m := fun m hm => by
    have := (scale_rpow hy1).trans ((mL m).1 hm).le; exact_mod_cast this
  have e1 : univ.filter (fun v => v ≠ b ∧ (n : ℝ) ^ (1 - 1 / 60 : ℝ) < pile G v) = Lg.erase b := by
    ext v; rw [mem_filter, mem_erase, mL]; exact and_iff_right (mem_univ v)
  rw [e1] at hl
  have cn : 0 < c * n := mul_pos hc nr
  have c0n := mul_le_mul_of_nonneg_right hc0 nr.le
  -- the largest pile
  obtain ⟨b', -, hb'⟩ := exists_max_image univ (pile G) ⟨b, mem_univ b⟩
  have hpos : (Lg.erase b).Nonempty := nonempty_iff_ne_empty.2 fun h => by rw [h, sum_empty, Nat.cast_zero] at hl; linarith
  obtain ⟨v₁, hv₁⟩ := hpos
  have b'L : b' ∈ Lg := (mL b').2 (lt_of_lt_of_le ((mL v₁).1 (mem_erase.1 hv₁).2) (by exact_mod_cast hb' v₁ (mem_univ _)))
  have small : ∀ m, m ≠ b' → (pile G m : ℝ) ≤ min (ε / 2) c * n := fun m hm => by
    by_cases h : m = b
    · have h1 : (pile G m : ℝ) ≤ pile G b' := by exact_mod_cast hb' m (mem_univ _)
      exact h1.trans (hb b' fun e => hm (h.trans e.symm))
    · exact hb m h
  have hsum : c * n ≤ ((∑ x ∈ Lg.erase b', pile G x : ℕ) : ℝ) := by
    by_cases h : b' = b
    · rw [h]; linarith
    · have h1 : ∑ x ∈ Lg.erase b, pile G x ≤ ∑ x ∈ Lg.erase b', pile G x + pile G b' := by
        rw [sum_erase_add _ _ b'L]; exact sum_le_sum_of_subset (erase_subset _ _)
      have h2 : ((∑ x ∈ Lg.erase b, pile G x : ℕ) : ℝ) ≤ (∑ x ∈ Lg.erase b', pile G x : ℕ) + pile G b' := by exact_mod_cast h1
      have := hb b' h
      linarith
  obtain ⟨a₀, ha₀⟩ : (Lg.erase b').Nonempty := nonempty_iff_ne_empty.2 fun h => by rw [h, sum_empty, Nat.cast_zero] at hsum; linarith
  refine H y Lg b' a₀ hy1 hy2 b'L (mem_erase.1 ha₀).2 (mem_erase.1 ha₀).1 ?_ (fun m hm => (Nat.pow_le_pow_right y1 (by omega)).trans (big m hm))
    (fun m hm => by have := small m hm; have : 0 ≤ (pile G m : ℝ) := Nat.cast_nonneg _; linarith) ?_ hsum
  · have h1 := card_nsmul_le_sum Lg (pile G) (y ^ 59) big
    have h2 : ∑ x ∈ Lg, pile G x ≤ n := by
      refine (sum_le_sum_of_subset (subset_univ Lg)).trans ?_
      rw [sum_pile]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
    have h3 : (y + 1) ^ 60 ≤ y ^ 2 * y ^ 59 := by
      calc (y + 1) ^ 60 ≤ (2 * y) ^ 60 := Nat.pow_le_pow_left (by omega) 60
        _ = 2 ^ 60 * y ^ 60 := mul_pow _ _ _
        _ ≤ y * y ^ 60 := Nat.mul_le_mul_right _ hy
        _ = _ := by ring
    rw [smul_eq_mul] at h1
    have h4 : Lg.card ≤ y ^ 2 := le_of_mul_le_mul_right ((h1.trans h2).trans (hy2.le.trans h3)) (Nat.pow_pos y1)
    omega
  · have h1 : univ \ Lg ⊆ (univ.filter fun v => v ≠ b ∧ (pile G v : ℝ) ≤ (n : ℝ) ^ (1 - 1 / 60 : ℝ)) ∪ (univ \ Lg).filter fun v => v = b := fun x hx => by
      have h2 := (mem_sdiff.1 hx).2
      rw [mL, not_lt] at h2
      by_cases h3 : x = b
      · exact mem_union_right _ (mem_filter.2 ⟨hx, h3⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ x, h3, h2⟩)
    have h2 := (sum_le_sum_of_subset (f := pile G) h1).trans (le_of_add_le_left (sum_union_inter (f := pile G)).le)
    have h3 : ((∑ x ∈ (univ \ Lg).filter (fun v => v = b), pile G x : ℕ) : ℝ) ≤ ε / 2 * n := by
      by_cases h4 : b ∈ Lg
      · rw [filter_eq_empty_iff.2 fun x hx e => (mem_sdiff.1 hx).2 (e ▸ h4), sum_empty, Nat.cast_zero]
        have := hb b'
        have h5 : (0 : ℝ) ≤ ((∑ v ∈ univ.filter (fun v => v ≠ b ∧ (pile G v : ℝ) ≤ (n : ℝ) ^ (1 - 1 / 60 : ℝ)), pile G v : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · have h5 : (univ \ Lg).filter (fun v => v = b) = {b} := by
          ext x; simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ h4, h⟩⟩
        rw [h5, sum_singleton]
        exact (small b fun e => h4 (e ▸ b'L)).trans mε
    have h4 : ((∑ x ∈ univ \ Lg, pile G x : ℕ) : ℝ) ≤ (∑ v ∈ univ.filter (fun v => v ≠ b ∧ (pile G v : ℝ) ≤ (n : ℝ) ^ (1 - 1 / 60 : ℝ)), pile G v : ℕ) +
        (∑ x ∈ (univ \ Lg).filter (fun v => v = b), pile G x : ℕ) := by exact_mod_cast h2
    linarith

theorem class2_holds : ∀ S, Failures S → ¬ Class2 S := by
  rintro S₀ hF₀ ⟨η, hη, h2₀⟩
  have lcN : ∀ j, leafCount (S₀.G j) ≤ S₀.N j := fun j => (card_le_univ _).trans (by rw [Fintype.card_fin])
  -- the share of the inner vertices converges along a subsequence
  obtain ⟨β, hβ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun j => ((S₀.N j : ℝ) - leafCount (S₀.G j)) / S₀.N j) (s := Set.Icc (0 : ℝ) 1) fun j => by
    have h1 : (leafCount (S₀.G j) : ℝ) ≤ S₀.N j := by exact_mod_cast lcN j
    exact ⟨div_nonneg (by linarith) (Nat.cast_nonneg _), div_le_one_of_le₀ (by have : (0 : ℝ) ≤ leafCount (S₀.G j) := Nat.cast_nonneg _; linarith) (Nat.cast_nonneg _)⟩
  obtain ⟨S, hS⟩ : ∃ S, S = S₀.comp φ := ⟨_, rfl⟩
  have hF : Failures S := hS ▸ hF₀.comp hφ.tendsto_atTop
  have h2 : ∀ j, η * S.N j ≤ leafCount (S.G j) := by subst hS; exact fun j => h2₀ (φ j)
  have hlim' : Tendsto (fun j => ((S.N j : ℝ) - leafCount (S.G j)) / S.N j) atTop (𝓝 β) := by subst hS; exact hlim
  have Npos : ∀ᶠ j in atTop, 0 < S.N j := hF.2.eventually_gt_atTop 0
  obtain ⟨b, c₀, hc₀, hs, hl⟩ := class2_large_sites hF ⟨η, hη, h2⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = min (c₀ / 2) η := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hcd]; exact lt_min (half_pos hc₀) hη
  have cc : 2 * c ≤ c₀ := by have := min_le_left (c₀ / 2) η; rw [← hcd] at this; linarith
  have cη : c ≤ η := by rw [hcd]; exact min_le_right _ _
  have β1 : β ≤ 1 - c := by
    refine le_of_tendsto hlim' (Npos.mono fun j hj => ?_)
    have hj' : (0 : ℝ) < S.N j := by exact_mod_cast hj
    rw [div_le_iff₀ hj']
    have := h2 j; have := mul_le_mul_of_nonneg_right cη hj'.le; linarith
  obtain ⟨ε, n₀, ε0, H⟩ := large_case c0 hβ.1 β1
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 ^ 60 := ⟨_, rfl⟩
  have ev1 : ∀ᶠ j in atTop, n₀ + (W + 1) ^ 60 ≤ S.N j := hF.2.eventually_ge_atTop _
  have ev2 := hs (min (ε / 2) c) (lt_min (half_pos ε0) c0)
  have ev3 := hl (1 / 60) (by norm_num) (by norm_num)
  have ev4 := failures_few_medium_but_one hF b hs (κ := 1 / 60) (η := ε / 2) (by norm_num) (by norm_num) (half_pos ε0)
  have ev5 : ∀ᶠ j in atTop, ((leafParents (S.G j)).card : ℝ) / S.N j < ε := (failures_few_parents hF).eventually_lt_const ε0
  have ev6 := hlim'.eventually_lt_const (show β < β + ε by linarith)
  have ev7 := hlim'.eventually_const_lt (show β - ε < β by linarith)
  obtain ⟨j, j0, j1, j2, j3, j4, j5, j6, j7⟩ := (Npos.and (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and (ev6.and ev7))))))).exists
  have Nr : (0 : ℝ) < S.N j := by exact_mod_cast j0
  rw [div_lt_iff₀ Nr] at j5 j6
  rw [lt_div_iff₀ Nr] at j7
  obtain ⟨y, y1, y2⟩ := exists_scale (S.N j)
  have yW : W ≤ y := by
    by_contra h
    have h := not_le.1 h
    have := Nat.pow_le_pow_left (show y + 1 ≤ W + 1 by omega) 60
    omega
  exact (hF.1 j).2 (class2_step c0 cc
    (fun y₁ Lg b a₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => H (S.N j) (by omega) (S.G j) (hF.1 j).1 y₁ Lg b a₀ h1 h2 h3 h4 h5 h6 h7 h8 j5.le h9 h10
      (by linarith) (by linarith)) y1 y2 (hW ▸ yW) j2 j3 j4)

end LargeTrees.ManyLeaves
