import LargeTrees.Place.Medium.LostWeight

/-!
# Lower bounds for the loads of the bulk

`leaf_low`, `blk_low`: on sets of regular labels and lengths the pieces carry at least the intended weight of every test.
-/

noncomputable section

namespace LargeTrees.Place.Med
open Finset LargeTrees.Rows Function
open scoped Classical

variable {m L w : ℕ} {Lf Bk : Type} [Fintype Lf] [Fintype Bk] {S : Blk Lf} {J H : ℕ} {T Ψ : ℕ → ℝ} {hw : 0 < w} {ω : Nm m → ℝ}

/-- A test is found on the bases that carry it. -/
theorem low_sum (hω : ∀ v, 0 ≤ ω v) (i : Fin 3) {A : Finset (Fin (m+1))} {G : Fin (m+1) → ℝ} (hG : ∀ s, 0 ≤ G s) {φ : Fin (m+1) → ℕ} {v : Fin (m+1) → ℕ} {β : Fin (m+1) → ℝ}
    (h : ∀ a ∈ A, ∃ hm : φ a < m+1, v ⟨φ a, hm⟩ = a.val ∧ β a ≤ G ⟨φ a, hm⟩) : ∑ a ∈ A, β a * ω (i, a) ≤ ∑ s, G s * ω (ob i (v s)) := by
  let f (a : Fin (m+1)) : Fin (m+1) := if hm : φ a < m+1 then ⟨φ a, hm⟩ else a
  have hf {a} (ha : a ∈ A) : v (f a) = a.val ∧ β a ≤ G (f a) := by
    obtain ⟨hm, h1, h2⟩ := h a ha
    simp only [f, dif_pos hm]
    exact ⟨h1, h2⟩
  have inj : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b := fun a ha b hb h1 => Fin.ext (by rw [← (hf ha).1, ← (hf hb).1, h1])
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (A.image f)) fun s _ _ => mul_nonneg (hG s) (hω _))
  rw [sum_image inj]
  refine sum_le_sum fun a ha => ?_
  rw [(hf ha).1, ob_fin]
  exact mul_le_mul_of_nonneg_right (hf ha).2 (hω _)

/-! ### Leaves -/

theorem sum_side_eq (hW : ∀ o, 0 < Wd S o) (F : Bool → ℝ) : ∑ l, F (S.lo l) / Wd S (S.lo l) = F true + F false := by
  have h1 (o : Bool) : ∑ l ∈ univ.filter (fun l => S.lo l = o), F (S.lo l) / Wd S (S.lo l) = F o := by
    rw [sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2], sum_const, nsmul_eq_mul]
    show Wd S o * (F o / Wd S o) = F o
    rw [mul_div_cancel₀ _ (hW o).ne']
  rw [← sum_fiberwise_of_maps_to (g:=S.lo) (t:=univ) (fun _ _ => mem_univ _), Fintype.sum_bool, h1, h1]

theorem leaf_low (hS : S.Ok m L w J H Bk T Ψ) (hω : ∀ v, 0 ≤ ω v) (hW : ∀ o, 0 < Wd S o) {A₁ A₂ : Finset (Fin (m+1))} {β : Fin (m+1) → ℝ}
    (h₂ : ∀ d ∈ A₂, ∀ e ≤ H, d.val + e ≤ m ∧ β d ≤ S.g (d + e)) :
    ∑ y ∈ A₁, (S.g y + S.g (m - y)) * ω (1, y) + 2 * ∑ d ∈ A₂, β d * ω (2, d) ≤ ∑ l, ∑ t : Fin (m+1), wtE S hw (.inl (l, t) : Edg m L w Lf Bk) * Om S ω (.inl (l, t) : Edg m L w Lf Bk) := by
  let F (o : Bool) : ℝ := ∑ y ∈ A₁, S.g (ats m o y) * ω (1, y) + ∑ d ∈ A₂, β d * ω (2, d)
  have h1 : F true + F false = ∑ y ∈ A₁, (S.g y + S.g (m - y)) * ω (1, y) + 2 * ∑ d ∈ A₂, β d * ω (2, d) := by
    simp only [F, ats, if_true, Bool.false_eq_true, if_false, add_mul, sum_add_distrib]
    ring
  rw [← h1, ← sum_side_eq hW F]
  refine sum_le_sum fun l _ => ?_
  have h2 : ∑ t : Fin (m+1), wtE S hw (.inl (l, t) : Edg m L w Lf Bk) * Om S ω (.inl (l, t) : Edg m L w Lf Bk) =
      (∑ t : Fin (m+1), S.g t * ω (ob 1 (ats m (S.lo l) t)) + ∑ t : Fin (m+1), S.g t * ω (ob 2 (t.val - S.e l))) / Wd S (S.lo l) := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun t _ => ?_
    show S.g t / _ * (_ + _) = _
    ring
  rw [h2]
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (Wd_nonneg _)
  · refine low_sum hω 1 (G:=fun t => S.g t) (fun t => hS.g0 _) (φ:=fun y => ats m (S.lo l) y) fun y _ => ?_
    have hy := Nat.lt_succ_iff.1 y.isLt
    exact ⟨Nat.lt_succ_of_le (ats_le hy), ats_ats hy, le_rfl⟩
  · refine low_sum hω 2 (G:=fun t => S.g t) (fun t => hS.g0 _) (φ:=fun d => d.val + S.e l) fun d hd => ?_
    obtain ⟨h3, h4⟩ := h₂ d hd _ (hS.e0 l)
    exact ⟨Nat.lt_succ_of_le h3, Nat.add_sub_cancel _ _, h4⟩

/-! ### Blocks -/

theorem slt_sum (F : Bool × ℕ → ℝ) : ∑ a ∈ slt L, F a = ∑ i ∈ range L, F (false, i) + ∑ i ∈ range (L-1), F (true, i) := by
  rw [slt, sum_union, sum_image fun _ _ _ _ h => congrArg Prod.snd h, sum_image fun _ _ _ _ h => congrArg Prod.snd h]
  rw [disjoint_left]
  intro a h1 h2
  obtain ⟨i, _, rfl⟩ := mem_image.1 h1
  obtain ⟨j, _, h3⟩ := mem_image.1 h2
  exact Bool.false_ne_true (congrArg Prod.fst h3).symm

omit [Fintype Lf] in
theorem sum_blocks_eq (hB : 0 < Fintype.card Bk) (F : Fin (m+1) → (Fin L → Fin w) → ℝ) :
    ∑ _β : Bk, ∑ s : Fin (m+1), ∑ σ, S.b s / Fintype.card Bk * (offs (Fin L) w hw).mass σ * F s σ = ∑ σ, (offs (Fin L) w hw).mass σ * ∑ s : Fin (m+1), S.b s * F s σ := by
  have hB0 : (Fintype.card Bk : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [sum_const, card_univ, nsmul_eq_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  refine sum_congr rfl fun s _ => ?_
  field_simp
  ring

/-- Labels carried by one slot. -/
theorem slot_lab_low (hS : S.Ok m L w J H Bk T Ψ) (hω : ∀ v, 0 ≤ ω v) {A : Finset (Fin (m+1))} {β : Fin (m+1) → ℝ}
    (hA : ∀ y ∈ A, w < min y.val (m-y) ∧ 2 * min y.val (m-y) + 2*w + 2 + J ≤ m ∧ ∀ s : ℕ, s ≤ 2 * min y.val (m-y) + 1 → 2 * min y.val (m-y) ≤ s + 2*w + 1 → β y ≤ S.b s)
    (σ : Fin L → Fin w) (i : ℕ) :
    ∑ y ∈ A.filter (fun y => (i % 2 = 0 ↔ 2*y.val < m)), 2 * (β y * ω (1, y)) ≤ ∑ s : Fin (m+1), S.b s * ω (ob 1 (slab m s σ i)) := by
  have ho := off_lt hS.hw σ i
  have key (r : ℕ) (hr : r < 2) : ∑ y ∈ A.filter (fun y => (i % 2 = 0 ↔ 2*y.val < m)), β y * ω (1, y) ≤ ∑ s : Fin (m+1), (if s.val % 2 = r then S.b s else 0) * ω (ob 1 (slab m s σ i)) := by
    refine low_sum hω 1 (G:=fun s : Fin (m+1) => if s.val % 2 = r then S.b s else 0) (fun s => by dsimp only; split; exact hS.b0 _; exact le_rfl)
      (φ:=fun y => if i % 2 = 0 then 2 * (y.val - off σ i) + r else 2 * (m - y - off σ i) - r) fun y hy => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    obtain ⟨h3, h4, h5⟩ := hA y h1
    have hy := y.isLt
    by_cases hi : i % 2 = 0
    · have h6 := h2.1 hi
      rw [min_eq_left (by omega)] at h3 h4 h5
      simp only [if_pos hi, slab]
      refine ⟨by omega, by omega, ?_⟩
      rw [if_pos (by omega)]
      exact h5 _ (by omega) (by omega)
    · have h6 : ¬ 2*y.val < m := fun h => hi (h2.2 h)
      rw [min_eq_right (by omega)] at h3 h4 h5
      simp only [if_neg hi, slab]
      refine ⟨by omega, by omega, ?_⟩
      rw [if_pos (by omega)]
      exact h5 _ (by omega) (by omega)
  have h1 := add_le_add (key 0 two_pos) (key 1 one_lt_two)
  rw [← sum_add_distrib] at h1
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
  · exact sum_congr rfl fun y _ => by ring
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rcases Nat.mod_two_eq_zero_or_one s.val with h3 | h3 <;> rw [h3] <;> simp

/-- Lengths carried by one edge of a block. -/
theorem slot_len_low (hS : S.Ok m L w J H Bk T Ψ) (hω : ∀ v, 0 ≤ ω v) {A : Finset (Fin (m+1))} {β : Fin (m+1) → ℝ}
    (hA : ∀ d ∈ A, d.val + 2*w ≤ m ∧ ∀ s : ℕ, s ≤ m - d → m - d ≤ s + 2*w → β d ≤ S.b s) (σ : Fin L → Fin w) (i : ℕ) :
    ∑ d ∈ A, β d * ω (2, d) ≤ ∑ s : Fin (m+1), S.b s * ω (ob 2 (slen m s σ i)) := by
  have o1 := off_lt hS.hw σ i
  have o2 := off_lt hS.hw σ (i+1)
  refine low_sum hω 2 (G:=fun s : Fin (m+1) => S.b s) (fun s => hS.b0 _) (φ:=fun d => m - d.val - off σ i - off σ (i+1)) fun d hd => ?_
  obtain ⟨h1, h2⟩ := hA d hd
  refine ⟨show m - d.val - off σ i - off σ (i+1) < m + 1 by omega, ?_, h2 (m - d.val - off σ i - off σ (i+1)) (by omega) (by omega)⟩
  show m - (m - d.val - off σ i - off σ (i+1) + off σ i + off σ (i+1)) = d.val
  omega

theorem blk_low (hS : S.Ok m L w J H Bk T Ψ) (hω : ∀ v, 0 ≤ ω v) {A₁ A₂ : Finset (Fin (m+1))} {β₁ β₂ : Fin (m+1) → ℝ} (hB : 0 < Fintype.card Bk ∨ (∀ y, β₁ y ≤ 0) ∧ ∀ d, β₂ d ≤ 0)
    (h₁ : ∀ y ∈ A₁, w < min y.val (m-y) ∧ 2 * min y.val (m-y) + 2*w + 2 + J ≤ m ∧ ∀ s : ℕ, s ≤ 2 * min y.val (m-y) + 1 → 2 * min y.val (m-y) ≤ s + 2*w + 1 → β₁ y ≤ L * S.b s)
    (h₂ : ∀ d ∈ A₂, d.val + 2*w ≤ m ∧ ∀ s : ℕ, s ≤ m - d → m - d ≤ s + 2*w → β₂ d ≤ (L-1 : ℕ) * S.b s) :
    ∑ y ∈ A₁, β₁ y * ω (1, y) + ∑ d ∈ A₂, β₂ d * ω (2, d) ≤
      ∑ β : Bk, ∑ s : Fin (m+1), ∑ σ : Fin L → Fin w, wtE S hw (.inr (β, s, σ) : Edg m L w Lf Bk) * Om S ω (.inr (β, s, σ) : Edg m L w Lf Bk) := by
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  rcases hB with hB | hB
  swap
  · refine (add_nonpos (sum_nonpos fun y _ => mul_nonpos_of_nonpos_of_nonneg (hB.1 y) (hω _)) (sum_nonpos fun d _ => mul_nonpos_of_nonpos_of_nonneg (hB.2 d) (hω _))).trans ?_
    exact sum_nonneg fun β _ => sum_nonneg fun s _ => sum_nonneg fun σ _ => mul_nonneg (mul_nonneg (div_nonneg (hS.b0 _) (Nat.cast_nonneg _)) ((offs (Fin L) w hw).pos σ)) (sum_nonneg fun a _ => hω _)
  refine le_trans ?_ (sum_blocks_eq (S:=S) (hw:=hw) hB fun s σ => ∑ a ∈ slt L, ω (slO m s σ a)).ge
  have h3 (σ : Fin L → Fin w) : ∑ y ∈ A₁, β₁ y * ω (1, y) + ∑ d ∈ A₂, β₂ d * ω (2, d) ≤ ∑ s : Fin (m+1), S.b s * ∑ a ∈ slt L, ω (slO m s σ a) := by
    simp only [slt_sum, mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm (t:=range L), sum_comm (t:=range (L-1))]
    refine add_le_add ?_ ?_
    · have h4 (i : ℕ) := slot_lab_low (β:=fun y => β₁ y / L) hS hω (fun y hy => ⟨(h₁ y hy).1, (h₁ y hy).2.1, fun s h5 h6 => (div_le_iff₀' hL).2 ((h₁ y hy).2.2 s h5 h6)⟩) σ i
      refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h4 i)
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h5 : ((range L).filter fun i => (i % 2 = 0 ↔ 2*y.val < m)).card = L/2 := by
        by_cases h6 : 2*y.val < m
        · rw [← par_count (r:=0) two_pos hS.L2]; exact congrArg card (filter_congr fun i _ => by simp only [h6, iff_true])
        · rw [← par_count (r:=1) one_lt_two hS.L2]; exact congrArg card (filter_congr fun i _ => by simp only [h6, iff_false]; omega)
      rw [h5]
      have h6 : ((L/2 : ℕ) : ℝ) * 2 = L := by exact_mod_cast (show L/2*2 = L by have := hS.L2; omega)
      rw [← mul_assoc, h6, ← mul_assoc, mul_div_cancel₀ _ hL.ne']
    · by_cases h7 : L - 1 = 0
      · rw [h7, range_zero, sum_empty]
        refine sum_nonpos fun d hd => mul_nonpos_of_nonpos_of_nonneg ?_ (hω _)
        have h8 := (h₂ d hd).2 (m-d) le_rfl (by omega)
        rwa [h7, Nat.cast_zero, zero_mul] at h8
      have hL1 : (0:ℝ) < (L-1 : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h7
      have h4 (i : ℕ) := slot_len_low (β:=fun d => β₂ d / (L-1 : ℕ)) hS hω (fun d hd => ⟨(h₂ d hd).1, fun s h5 h6 => (div_le_iff₀' hL1).2 ((h₂ d hd).2 s h5 h6)⟩) σ i
      refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h4 i)
      rw [sum_const, card_range, nsmul_eq_mul, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hL1.ne']
  have h4 := sum_le_sum fun σ (_ : σ ∈ univ) => mul_le_mul_of_nonneg_left (h3 σ) ((offs (Fin L) w hw).pos σ)
  rwa [← sum_mul, (offs (Fin L) w hw).total, one_mul] at h4

end LargeTrees.Place.Med
