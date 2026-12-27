import LargeTrees.ManyLeaves.Anchor.Setup

/-!
# Anchor with holes: ordering and segments

* `sort_weight_bad`: order the paths by weight with a set `P` of at most half of them last; prefix
  averages lose only a factor `2`.
* `Sel.bad`, `Sel.card_bad_le`: the paths whose block meets a protected set `Q`, at most `|Q|`.
* `Sel.segment`: a bare downward segment of `43` vertices contains a whole selected path.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

/-- Sorting by weight with the indices in `P` (at most half of all) last. -/
theorem sort_weight_bad (R : ℕ) (w : ℕ → ℕ) (P : Finset ℕ)
    (h2 : 2 * P.card ≤ R) :
    ∃ π : ℕ → ℕ, (∀ j < R, π j < R) ∧ (∀ j < R, ∀ j' < R, π j = π j' → j = j') ∧
      (∀ y < R, ∃ j < R, π j = y) ∧ (∀ j < R, π j ∈ P → R ≤ 2 * (j + 1)) ∧
      ∀ i ≤ R, R * ∑ j ∈ range i, w (π j) ≤ i * (2 * ∑ j ∈ range R, w j) := by
  classical
  set T := ∑ j ∈ range R, w j + 1 with hT
  have hwT : ∀ y < R, w y < T := fun y hy =>
    Nat.lt_succ_of_le (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_range.2 hy))
  obtain ⟨π, p1, p2, p3, p4, -⟩ := sort_weight R fun y => w y + if y ∈ P then T else 0
  have mono : ∀ j k, j ≤ k → k < R →
      (w (π j) + if π j ∈ P then T else 0) ≤ w (π k) + if π k ∈ P then T else 0 := by
    intro j k hjk
    induction hjk with
    | refl => intro _; exact le_rfl
    | step _ ih => intro hk; exact (ih (by omega)).trans (p4 _ hk)
  -- the good indices are an initial segment
  have good_lt : ∀ j < R, π j ∈ P → ∀ k < R, π k ∉ P → k < j := by
    intro j hj hjP k hk hkP
    by_contra h
    have := mono j k (by omega) hk
    rw [if_pos hjP, if_neg hkP] at this
    have := hwT _ (p1 k hk)
    omega
  set gd := (range R).filter fun j => π j ∉ P with hgd
  have hbad : ((range R).filter fun j => π j ∈ P).card ≤ P.card :=
    card_le_card_of_injOn π (fun j hj => (mem_filter.1 hj).2) fun j hj k hk h =>
      p2 j (mem_range.1 (mem_filter.1 hj).1) k (mem_range.1 (mem_filter.1 hk).1) h
  have hsum : ((range R).filter fun j => π j ∈ P).card + gd.card = R := by
    simpa using filter_card_add_filter_neg_card_eq_card (s := range R) (fun j => π j ∈ P)
  have hle : ∀ j < R, π j ∈ P → gd.card ≤ j := fun j hj hjP => by
    have : gd ⊆ range j := fun k hk =>
      mem_range.2 (good_lt j hj hjP k (mem_range.1 (mem_filter.1 hk).1) (mem_filter.1 hk).2)
    simpa using card_le_card this
  have htot : ∀ i ≤ R, ∑ j ∈ range i, w (π j) ≤ ∑ j ∈ range R, w j := fun i hi => by
    rw [← sum_image (f := w) (s := range i) (g := π) fun j hj k hk h =>
      p2 j ((mem_range.1 hj).trans_le hi) k ((mem_range.1 hk).trans_le hi) h]
    exact sum_le_sum_of_subset fun y hy => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      exact mem_range.2 (p1 j ((mem_range.1 hj).trans_le hi))
  refine ⟨π, p1, p2, p3, fun j hj hjP => ?_, fun i hi => ?_⟩
  · have := hle j hj hjP; omega
  · have hc : gd.card ≤ R := by omega
    have hR : R ≤ 2 * gd.card := by omega
    rcases le_or_lt i gd.card with hig | hig
    · have hm : ∀ j k, j ≤ k → k < gd.card → w (π j) ≤ w (π k) := by
        intro j k hjk hk
        have a1 : π j ∉ P := fun h => by have := hle j (by omega) h; omega
        have a2 : π k ∉ P := fun h => by have := hle k (by omega) h; omega
        simpa [a1, a2] using mono j k hjk (by omega)
      have h3 := prefix_avg_le (fun j => w (π j)) hm hig
      have h4 := Nat.mul_le_mul_left i (htot gd.card hc)
      calc R * ∑ j ∈ range i, w (π j) ≤ 2 * gd.card * ∑ j ∈ range i, w (π j) :=
            Nat.mul_le_mul_right _ hR
        _ = 2 * (gd.card * ∑ j ∈ range i, w (π j)) := by ring
        _ ≤ 2 * (i * ∑ j ∈ range R, w j) := Nat.mul_le_mul_left _ (h3.trans h4)
        _ = _ := by ring
    · calc R * ∑ j ∈ range i, w (π j) ≤ 2 * i * ∑ j ∈ range R, w j :=
            Nat.mul_le_mul (by omega) (htot i hi)
        _ = _ := by ring

namespace Sel

variable {s : ℕ} {par : ℕ → ℕ} {S : Sel s par}

open Classical in
/-- Paths whose block meets the protected set `Q`. -/
noncomputable def bad (S : Sel s par) (Q : Finset ℕ) : Finset ℕ :=
  (range S.R).filter fun k => ∃ v ∈ Q, v ∈ S.Blk k

theorem card_bad_le (Q : Finset ℕ) : (S.bad Q).card ≤ Q.card := by
  classical
  have h : ∀ k ∈ S.bad Q, ∃ v ∈ Q, v ∈ S.Blk k := fun k hk => (mem_filter.1 hk).2
  choose! g hg hB using h
  exact card_le_card_of_injOn g hg fun k hk k' hk' he =>
    Blk_inj (mem_range.1 (mem_filter.1 hk).1) (mem_range.1 (mem_filter.1 hk').1) (hB k hk)
      (he ▸ hB k' hk')

/-- A bare downward segment `g 0, …, g 42` with only `g 0, g 1` possibly in `I` contains a whole
selected path. -/
theorem segment {g : ℕ → ℕ} (hs : ∀ t < 43, g t < s) (h0 : ∀ t < 43, g t ≠ 0)
    (hg : ∀ t, t + 1 < 43 → par (g (t + 1)) = g t)
    (hbare : ∀ t, t + 1 < 43 → ∀ v < s, v ≠ 0 → par v = g t → v = g (t + 1))
    (hI : ∀ t, 2 ≤ t → t < 43 → g t ∉ S.I) :
    ∃ k < S.R, ∃ t, t + 20 ≤ 43 ∧ ∀ i < 20, S.σ k i = g (t + i) := by
  have hit : ∀ e, e ≤ 42 → par^[e] (g 42) = g (42 - e) := by
    intro e
    induction e with
    | zero => intro _; rfl
    | succ e ih =>
      intro he
      rw [Function.iterate_succ_apply', ih (by omega), show 42 - e = 42 - (e + 1) + 1 by omega]
      exact hg _ (by omega)
  obtain ⟨e, he, hec⟩ : ∃ e ≤ 20, g (42 - e) ∈ S.Cov := by
    by_cases hc : g 42 ∈ S.Cov
    · exact ⟨0, by omega, hc⟩
    · obtain ⟨e, he, h⟩ := S.hexit (g 42) (hs 42 (by omega)) hc
      exact ⟨e, he, by rw [← hit e (by omega)]; exact h⟩
  -- the covered part is an initial piece
  have hup : ∀ d t, t + d < 43 → g (t + d) ∈ S.Cov → g t ∈ S.Cov := by
    intro d
    induction d with
    | zero => intro t _ h; exact h
    | succ d ih =>
      intro t ht h
      refine ih t (by omega) ?_
      rw [← hg (t + d) (by omega)]
      exact par_cov h (h0 _ (by omega))
  have hcov : ∀ t ≤ 22, g t ∈ S.Cov := fun t ht =>
    hup (42 - e - t) t (by omega) (by rwa [show t + (42 - e - t) = 42 - e by omega])
  -- a selected path that enters the segment follows it
  have hdown : ∀ k < S.R, ∀ d i t, i + d < 20 → t + d < 43 → S.σ k i = g t →
      S.σ k (i + d) = g (t + d) := by
    intro k hk d
    induction d with
    | zero => intro i t _ _ h; exact h
    | succ d ih =>
      intro i t hi ht h
      refine hbare (t + d) (by omega) _ (S.hσ k hk _ (by omega)).1 (σ_ne hk (by omega)) ?_
      rw [show i + (d + 1) = i + d + 1 by omega, S.hch k hk _ (by omega)]
      exact ih i t (by omega) (by omega) h
  rcases mem_Cov.1 (hcov 2 (by omega)) with h | ⟨k, hk, i, hi, h⟩
  · exact absurd h (hI 2 le_rfl (by omega))
  have hend := hdown k hk (19 - i) i 2 (by omega) (by omega) h
  rw [show i + (19 - i) = 19 by omega] at hend
  rcases mem_Cov.1 (hcov (2 + (19 - i) + 1) (by omega)) with h' | ⟨k', hk', i', hi', h'⟩
  · exact absurd h' (hI _ (by omega) (by omega))
  have hpp := hg (2 + (19 - i)) (by omega)
  rw [← h', ← hend] at hpp
  rcases i' with _ | i'
  · refine ⟨k', hk', 2 + (19 - i) + 1, by omega, fun j hj => ?_⟩
    simpa using hdown k' hk' j 0 _ (by omega) (by omega) h'
  · rw [S.hch k' hk' i' hi'] at hpp
    have := (S.hinj k' hk' i' (by omega) k hk 19 (by omega) hpp).2
    omega

end Sel

end LargeTrees.ManyLeaves.Anchor
