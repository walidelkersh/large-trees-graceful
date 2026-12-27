import Mathlib

/-!
# Class 4: a gap in the degrees of the hubs

The constants of the labelling side depend on the number `≤ C/δ` of big hubs, and the bound `F δ` on the degree of a small hub depends on these constants.
**`hub_levels`**: going down `δ₀, F δ₀, F (F δ₀), …`, some level `δ` has hubs of degree in `(F δ·H, δ·H]` with total degree at most `η·H`. The number of levels depends on `C/η` only, so every later bound `B δ` has a common value.
**`big_few`**: at most `C/δ` hubs have degree above `δ·H`.
**`hub_order`**: if constants `zt, j₀, B` exist for every number `Kh` of big hubs (as in `lab_all4h`), then one level fits: at most `C/δ` big hubs, small hubs of degree `≤ κ·zt·H` for the `zt` of that number, few children of the hubs between, and one bound `B₀` for all `B`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

theorem big_few {ι : Type} [Fintype ι] {w : ι → ℝ} {H C δ : ℝ} (hH : 0 < H) (hδ : 0 < δ) (h0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i ≤ C*H) : ((univ.filter fun i => δ*H < w i).card : ℝ) ≤ C/δ := by
  have h1 : (univ.filter fun i => δ*H < w i).card • (δ*H) ≤ ∑ i ∈ univ.filter (fun i => δ*H < w i), w i := card_nsmul_le_sum _ _ _ fun i hi => (mem_filter.1 hi).2.le
  have h2 := h1.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => h0 i).trans hw)
  rw [nsmul_eq_mul, ← mul_assoc] at h2
  exact (le_div_iff₀ hδ).2 (le_of_mul_le_mul_right h2 hH)

theorem hub_levels (F : ℝ → ℝ) (B : ℝ → ℕ) (hF : ∀ δ, 0 < δ → 0 < F δ ∧ F δ ≤ δ) {δ₀ η : ℝ} (C : ℝ) (h0 : 0 < δ₀) (hη : 0 < η) : ∃ δs : ℝ, 0 < δs ∧ ∃ B₀ : ℕ,
    ∀ {ι : Type} [Fintype ι] (w : ι → ℝ) {H : ℝ}, 0 < H → (∀ i, 0 ≤ w i) → ∑ i, w i ≤ C*H →
      ∃ δ, δs ≤ F δ ∧ 0 < δ ∧ δ ≤ δ₀ ∧ B δ ≤ B₀ ∧ ∑ i ∈ univ.filter (fun i => F δ*H < w i ∧ w i ≤ δ*H), w i ≤ η*H := by
  obtain ⟨d, d0, dS⟩ : ∃ d : ℕ → ℝ, d 0 = δ₀ ∧ ∀ k, d (k+1) = F (d k) := ⟨fun k => F^[k] δ₀, rfl, fun k => Function.iterate_succ_apply' F k δ₀⟩
  have dp : ∀ k, 0 < d k := fun k => by
    induction k with
    | zero => rw [d0]; exact h0
    | succ k ih => rw [dS]; exact (hF _ ih).1
  have da : Antitone d := antitone_nat_of_succ_le fun k => by rw [dS]; exact (hF _ (dp k)).2
  obtain ⟨N, hN⟩ := exists_nat_gt (C/η)
  refine ⟨d (N+1), dp _, (range (N+1)).sup fun k => B (d k), fun {ι} _ w {H} hH w0 hw => ?_⟩
  by_contra hno
  push_neg at hno
  have h1 : ∀ k ∈ range (N+1), η*H ≤ ∑ i ∈ univ.filter (fun i => d (k+1)*H < w i ∧ w i ≤ d k*H), w i := fun k hk => by
    rw [dS]
    exact (hno (d k) (by rw [← dS]; exact da (by have := mem_range.1 hk; omega)) (dp k) ((da (Nat.zero_le k)).trans_eq d0) (le_sup (f := fun k => B (d k)) hk)).le
  have dj : ∀ a ∈ range (N+1), ∀ b ∈ range (N+1), a ≠ b → Disjoint (univ.filter fun i => d (a+1)*H < w i ∧ w i ≤ d a*H) (univ.filter fun i => d (b+1)*H < w i ∧ w i ≤ d b*H) := fun a _ b _ hab => disjoint_left.2 fun i hi hj => by
    have h2 := (mem_filter.1 hi).2; have h3 := (mem_filter.1 hj).2
    rcases lt_or_gt_of_ne hab with h | h
    · linarith only [h2.1, h3.2, mul_le_mul_of_nonneg_right (da (show a+1 ≤ b from h)) hH.le]
    · linarith only [h3.1, h2.2, mul_le_mul_of_nonneg_right (da (show b+1 ≤ a from h)) hH.le]
  have h2 := card_nsmul_le_sum _ _ _ h1
  rw [← sum_biUnion dj, card_range, nsmul_eq_mul] at h2
  have h3 := h2.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => w0 i).trans hw)
  rw [← mul_assoc] at h3
  have h4 := le_of_mul_le_mul_right h3 hH
  have h5 := (div_lt_iff₀ hη).1 hN
  push_cast at h4; linarith only [h4, h5, hη]

theorem hub_order {P : ℕ → ℝ → ℕ → ℕ → Prop} (hP : ∀ Kh, ∃ zt : ℝ, 0 < zt ∧ ∃ j₀ B : ℕ, P Kh zt j₀ B) {κ δ₀ η : ℝ} (C : ℝ) (hκ : 0 < κ) (h0 : 0 < δ₀) (hη : 0 < η) : ∃ δs : ℝ, 0 < δs ∧ ∃ B₀ : ℕ,
    ∀ {ι : Type} [Fintype ι] (w : ι → ℝ) {H : ℝ}, 0 < H → (∀ i, 0 ≤ w i) → ∑ i, w i ≤ C*H →
      ∃ δ δ' : ℝ, δs ≤ δ' ∧ δ' ≤ δ ∧ δ ≤ δ₀ ∧ ∑ i ∈ univ.filter (fun i => δ'*H < w i ∧ w i ≤ δ*H), w i ≤ η*H ∧
        ∃ zt : ℝ, 0 < zt ∧ δ' ≤ κ*zt ∧ ∃ j₀ B : ℕ, B ≤ B₀ ∧ P (univ.filter fun i => δ*H < w i).card zt j₀ B := by
  choose zt z0 j₀ B hB using hP
  have hne : ∀ δ : ℝ, (range (⌊C/δ⌋₊+1)).Nonempty := fun δ => ⟨0, mem_range.2 (Nat.succ_pos _)⟩
  obtain ⟨δs, s0, B₀, h⟩ := hub_levels (fun δ => min δ (κ*(range (⌊C/δ⌋₊+1)).inf' (hne δ) zt)) (fun δ => (range (⌊C/δ⌋₊+1)).sup B)
    (fun δ hδ => ⟨lt_min hδ (mul_pos hκ ((lt_inf'_iff _).2 fun k _ => z0 k)), min_le_left _ _⟩) C h0 hη
  refine ⟨δs, s0, B₀, fun {ι} _ w {H} hH w0 hw => ?_⟩
  obtain ⟨δ, h1, h2, h3, h4, h5⟩ := h w hH w0 hw
  have hk : (univ.filter fun i => δ*H < w i).card ∈ range (⌊C/δ⌋₊+1) := mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (big_few hH h2 w0 hw)))
  exact ⟨δ, _, h1, min_le_left _ _, h3, h5, _, z0 _, (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (inf'_le _ hk) hκ.le), _, _, (le_sup hk).trans h4, hB _⟩

end LargeTrees.LongChains
