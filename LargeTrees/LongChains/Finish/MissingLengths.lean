import LargeTrees.LongChains.Rows.SpreadFamilies

/-!
# Classes 3/4: how many lengths are missing after the placement

**`Fam.used_ge`**: the placed rows of a family use at least the expected number of slots in every window, up to `e`. **`cell_use`**: with windows of `s` consecutive deficits this gives the number of used deficits in any interval;
**`scales_use`**: the same for all scales `2^j U` together, with an error proportional to the end of the interval.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding
open scoped Classical

section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r : ℕ} {c p₀ b : ℝ}

/-- A value in a window, summed over the window. -/
theorem ch_win {Z : Type} [Fintype Z] (o : Option Z) (W : Z → Prop) : ch (∃ x, o = some x ∧ W x) = ∑ z ∈ univ.filter W, ch (o = some z) := by
  rcases o with _ | x
  · rw [ch_not (by simp)]; exact (sum_eq_zero fun z _ => ch_not (by simp)).symm
  · by_cases h : W x
    · rw [ch_of ⟨x, rfl, h⟩, sum_eq_single x (fun z _ hz => ch_not fun h1 => hz (Option.some.inj h1).symm) fun h1 => absurd (mem_filter.2 ⟨mem_univ _, h⟩) h1, ch_of rfl]
    · rw [ch_not fun ⟨z, h1, h2⟩ => h (Option.some.inj h1 ▸ h2)]
      exact (sum_eq_zero fun z hz => ch_not fun h1 => h (by have h2 := (mem_filter.1 hz).2; rwa [← Option.some.inj h1] at h2)).symm

/-- Load of a slot by a family. -/
def Fam.load (D : Fam P H n r c p₀ b) (z : Fin 4 × Fin H) : ℝ := ∑ ρ, ∑ q, pr (D.p ρ) fun ω => (D.f ρ q).slot ω = some z

/-- **Used slots in a window.** -/
theorem Fam.used_ge (D : Fam P H n r c p₀ b) {M : Finset D.R} {g : D.R → D.J → Fin H} {e : ℝ} (d1 : ∀ ρ ∈ M, ∀ q q' x, q ≠ q' → (D.f ρ q).slot (g ρ) = some x → (D.f ρ q').slot (g ρ) ≠ some x)
    (d2 : ∀ ρ ∈ M, ∀ ρ' ∈ M, ρ ≠ ρ' → ∀ q q' x, (D.f ρ q).slot (g ρ) = some x → (D.f ρ' q').slot (g ρ') ≠ some x)
    (d4 : ∀ i, ∑ ρ, ∑ q, pr (D.p ρ) (fun ω => ∃ x, (D.f ρ q).slot ω = some x ∧ D.W i x) - e ≤ ∑ ρ ∈ M, ∑ q, ch (∃ x, (D.f ρ q).slot (g ρ) = some x ∧ D.W i x)) (i : Fin n) :
    ∑ z ∈ univ.filter (D.W i), D.load z - e ≤ (univ.filter fun z => D.W i z ∧ ∃ ρ ∈ M, ∃ q, (D.f ρ q).slot (g ρ) = some z).card := by
  have h1 : ∑ z ∈ univ.filter (D.W i), D.load z = ∑ ρ, ∑ q, pr (D.p ρ) fun ω => ∃ x, (D.f ρ q).slot ω = some x ∧ D.W i x := by
    unfold Fam.load
    rw [sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    unfold pr
    rw [← mean_sum]
    exact congrArg _ (funext fun ω => (ch_win _ _).symm)
  rw [h1]
  refine (d4 i).trans ?_
  have h2 : ∑ ρ ∈ M, ∑ q, ch (∃ x, (D.f ρ q).slot (g ρ) = some x ∧ D.W i x) = ∑ z ∈ univ.filter (D.W i), ∑ e ∈ M ×ˢ (univ : Finset D.Req), ch ((D.f e.1 e.2).slot (g e.1) = some z) := by
    refine (sum_product M univ fun e : D.R × D.Req => ch (∃ x, (D.f e.1 e.2).slot (g e.1) = some x ∧ D.W i x)).symm.trans ((sum_congr rfl fun e _ => ch_win _ _).trans sum_comm)
  rw [h2, show (univ.filter fun z => D.W i z ∧ ∃ ρ ∈ M, ∃ q, (D.f ρ q).slot (g ρ) = some z) = (univ.filter (D.W i)).filter fun z => ∃ ρ ∈ M, ∃ q, (D.f ρ q).slot (g ρ) = some z from (filter_filter _ _ _).symm, card_filter, Nat.cast_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases h : ∃ ρ ∈ M, ∃ q, (D.f ρ q).slot (g ρ) = some z
  · rw [if_pos h, Nat.cast_one]
    obtain ⟨ρ, hρ, q, hq⟩ := h
    rw [sum_eq_single (ρ, q) (fun e he hne => ch_not fun h1 => ?_) fun h1 => absurd (mem_product.2 ⟨hρ, mem_univ _⟩) h1]
    · exact ch_le _
    · obtain ⟨ρ', q'⟩ := e
      have hρ' := (mem_product.1 he).1
      by_cases h2 : ρ = ρ'
      · subst h2; exact d1 ρ hρ q q' z (fun h3 => hne (by rw [h3])) hq h1
      · exact d2 ρ hρ ρ' hρ' h2 q q' z hq h1
  · rw [if_neg h, Nat.cast_zero]
    exact (sum_eq_zero fun e he => ch_not fun h1 => h ⟨e.1, (mem_product.1 he).1, e.2, h1⟩).le
end

/-- **Used deficits in an interval**, from windows of `s` consecutive ones. -/
theorem cell_use {s n lo hi : ℕ} (hs : 0 < s) {ld : ℕ → ℝ} (l0 : ∀ k, 0 ≤ ld k) (l1 : ∀ k, ld k ≤ 1) (sup : ∀ k, ld k ≠ 0 → k < n*s) (Us : Finset ℕ) {e : ℝ} (e0 : 0 ≤ e)
    (h : ∀ i < n, ∑ k ∈ Ico (i*s) ((i+1)*s), ld k - e ≤ (Us.filter fun k => i*s ≤ k ∧ k < (i+1)*s).card) :
    ∑ k ∈ Ioo lo hi, ld k - (2*s + n*e) ≤ (Us.filter fun k => lo < k ∧ k < hi).card := by
  let G := (range n).filter fun i => lo < i*s ∧ (i+1)*s ≤ hi
  have cel {k i : ℕ} : k ∈ Ico (i*s) ((i+1)*s) ↔ k/s = i := by
    rw [mem_Ico, Nat.div_eq_iff hs, Nat.succ_mul]; omega
  -- numbers in cells that are not inside the interval
  have h1 : ∑ k ∈ Ioo lo hi, ld k ≤ ∑ i ∈ G, ∑ k ∈ Ico (i*s) ((i+1)*s), ld k + 2*s := by
    have e1 : ∑ i ∈ G, ∑ k ∈ Ico (i*s) ((i+1)*s), ld k = ∑ k ∈ G.biUnion fun i => Ico (i*s) ((i+1)*s), ld k :=
      (sum_biUnion fun i _ i' _ hi => disjoint_left.2 fun k hk hk' => hi ((cel.1 hk).symm.trans (cel.1 hk'))).symm
    have e2 : ∀ k ∈ Ioo lo hi, ld k ≤ (if k ∈ G.biUnion fun i => Ico (i*s) ((i+1)*s) then ld k else 0) + if k ∈ Ico (lo+1) (lo+1+s) ∪ Ico (hi-s) hi then 1 else 0 := fun k hk => by
      by_cases k1 : k ∈ G.biUnion fun i => Ico (i*s) ((i+1)*s)
      · rw [if_pos k1]; split_ifs <;> linarith
      rw [if_neg k1, zero_add]
      by_cases k0 : ld k = 0
      · rw [k0]; split_ifs <;> norm_num
      rw [if_pos]
      · exact l1 k
      by_contra k2
      rw [mem_union, mem_Ico, mem_Ico] at k2
      rw [mem_Ioo] at hk
      have k3 := Nat.div_add_mod' k s; have k4 := Nat.mod_lt k hs
      refine k1 (mem_biUnion.2 ⟨k/s, mem_filter.2 ⟨mem_range.2 ((Nat.div_lt_iff_lt_mul hs).2 (sup k k0)), by omega, by rw [Nat.succ_mul]; omega⟩, cel.2 rfl⟩)
    refine (sum_le_sum e2).trans ?_
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, e1]
    refine add_le_add (sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.1 hk).2) fun k _ _ => l0 k) ?_
    have : ((Ioo lo hi).filter fun k => k ∈ Ico (lo+1) (lo+1+s) ∪ Ico (hi-s) hi).card ≤ 2*s := by
      refine (card_le_card fun k hk => (mem_filter.1 hk).2).trans ((card_union_le _ _).trans ?_)
      rw [Nat.card_Ico, Nat.card_Ico]; omega
    exact_mod_cast this
  have h2 : ∑ i ∈ G, ∑ k ∈ Ico (i*s) ((i+1)*s), ld k - n*e ≤ (Us.filter fun k => lo < k ∧ k < hi).card := by
    have g1 : (G.card : ℝ) ≤ n := by exact_mod_cast (card_filter_le _ _).trans (card_range n).le
    have g2 : ∑ i ∈ G, (∑ k ∈ Ico (i*s) ((i+1)*s), ld k - e) ≤ ∑ i ∈ G, ((Us.filter fun k => i*s ≤ k ∧ k < (i+1)*s).card : ℝ) := sum_le_sum fun i hi => h i (mem_range.1 (mem_filter.1 hi).1)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at g2
    have g3 : ∑ i ∈ G, (Us.filter fun k => i*s ≤ k ∧ k < (i+1)*s).card ≤ (Us.filter fun k => lo < k ∧ k < hi).card := by
      refine (card_biUnion (s := G) (t := fun i => Us.filter fun k => i*s ≤ k ∧ k < (i+1)*s) fun i _ i' _ hi =>
        disjoint_left.2 fun k hk hk' => hi ((cel.1 (mem_Ico.2 (mem_filter.1 hk).2)).symm.trans (cel.1 (mem_Ico.2 (mem_filter.1 hk').2)))).symm.le.trans (card_le_card fun k hk => ?_)
      obtain ⟨i, hi, hk⟩ := mem_biUnion.1 hk
      have g4 := (mem_filter.1 hi).2
      obtain ⟨g5, g6⟩ := mem_filter.1 hk
      exact mem_filter.2 ⟨g5, by omega, by omega⟩
    have g4 : ∑ i ∈ G, ((Us.filter fun k => i*s ≤ k ∧ k < (i+1)*s).card : ℝ) ≤ (Us.filter fun k => lo < k ∧ k < hi).card := by exact_mod_cast g3
    linarith [mul_le_mul_of_nonneg_right g1 e0]
  linarith

/-- Sizes of the scales up to `x`. -/
theorem scale_sum {U : ℕ} (x m : ℕ) : ∑ j ∈ (range m).filter (fun j => 2^j*U ≤ x), 2^j*U ≤ 2*x := by
  have key : ∀ m, ∑ j ∈ (range m).filter (fun j => 2^j*U ≤ x), 2^j*U ≤ 2*x ∧ ∑ j ∈ (range m).filter (fun j => 2^j*U ≤ x), 2^j*U ≤ 2^m*U := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [range_succ, filter_insert]
      have e : 2^(m+1)*U = 2^m*U + 2^m*U := by ring
      split_ifs with h
      · rw [sum_insert (by simp)]; omega
      · omega
  exact (key m).1

/-- **Used deficits on all scales.** Scale `j` has `n j` windows with the error `ε j`. -/
theorem scales_use {U m lo hi : ℕ} {n : ℕ → ℕ} {ε : ℕ → ℝ} {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hε : ∀ j < m, 0 ≤ ε j ∧ n j * ε j ≤ η*(2^j*U : ℕ)) (s : ℕ → ℕ) (hs : ∀ j, 0 < s j ∧ (s j : ℝ) ≤ δ*(2^j*U : ℕ)) {ld : ℕ → ℕ → ℝ} (l0 : ∀ j k, 0 ≤ ld j k) (l1 : ∀ j k, ld j k ≤ 1)
    (sup : ∀ j k, ld j k ≠ 0 → k < n j*s j ∧ 2^j*U ≤ k) (Us : ℕ → Finset ℕ)
    (h : ∀ j < m, ∀ i < n j, ∑ k ∈ Ico (i*s j) ((i+1)*s j), ld j k - ε j ≤ ((Us j).filter fun k => i*s j ≤ k ∧ k < (i+1)*s j).card) :
    ∑ j ∈ range m, ∑ k ∈ Ioo lo hi, ld j k - 2*(2*δ + η)*hi ≤ ∑ j ∈ range m, (((Us j).filter fun k => lo < k ∧ k < hi).card : ℝ) := by
  have one : ∀ j ∈ range m, ∑ k ∈ Ioo lo hi, ld j k - (if 2^j*U ≤ hi then (2*δ + η)*(2^j*U : ℕ) else 0) ≤ (((Us j).filter fun k => lo < k ∧ k < hi).card : ℝ) := fun j hj => by
    split_ifs with h1
    · refine le_trans (sub_le_sub_left ?_ _) (cell_use (hs j).1 (l0 j) (l1 j) (fun k hk => (sup j k hk).1) (Us j) (hε j (mem_range.1 hj)).1 (h j (mem_range.1 hj)))
      have := (hs j).2; have := (hε j (mem_range.1 hj)).2
      linarith
    · rw [sub_zero, sum_eq_zero fun k hk => Classical.byContradiction fun h2 => h1 ?_]
      · exact Nat.cast_nonneg _
      · have := (sup j k h2).2; have := mem_Ioo.1 hk; omega
  refine le_trans ?_ (sum_le_sum one)
  rw [sum_sub_distrib, ← sum_filter, ← mul_sum]
  have h2 : (∑ j ∈ (range m).filter (fun j => 2^j*U ≤ hi), ((2^j*U : ℕ) : ℝ)) ≤ 2*hi := by exact_mod_cast scale_sum hi m
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*δ + η)
  linarith
end LargeTrees.LongChains
