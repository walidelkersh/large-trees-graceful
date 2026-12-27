import LargeTrees.LongChains.Rows.IndependentParts

/-!
# Classes 3/4: strings in a row

A string has a segment (`Fin (q+13+1)`, first variable = hole end) and `L` windows (`Fin L × Fin (0+13+1)`), all independent. Exact loads of its labels, of its
inner edges and of the edges that join a uniform window end to something independent (`cnl`).
-/

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

section general
variable {J J' S : Type} [Fintype J] [Fintype J'] [Fintype S] [DecidableEq J] [DecidableEq J'] [DecidableEq S] {X : Type} [Fintype X]

/-- An edge between two glued parts. -/
theorem mean_glue_lr (p : Law (J → X)) (q : Law (J' → X)) (i : J) (j : J') (f : X → X → ℝ) :
    mean (glue p q) (fun ω => f (ω (.inl i)) (ω (.inr j))) = mean p fun a => mean q fun b => f (a i) (b j) := by
  rw [mean_glue]
  show ∑ z : (J → X) × (J' → X), p.mass z.1 * q.mass z.2 * f (z.1 i) (z.2 j) = ∑ a, p.mass a * ∑ b, q.mass b * f (a i) (b j)
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => mul_assoc _ _ _

/-- An edge between two parts of a family. -/
theorem mean_glues_ne (p : S → Law (J → X)) {s s' : S} (hs : s ≠ s') (i j : J) (f : X → X → ℝ) :
    mean (glues p) (fun ω => f (ω (s, i)) (ω (s', j))) = mean (p s) fun a => mean (p s') fun b => f (a i) (b j) := by
  rw [mean_glues]; exact mean_edge p hs fun a b => f (a i) (b j)

/-- A mean of one variable is a sum over its values. -/
theorem mean_values (p : Law (J → X)) (i : J) (f : X → ℝ) : mean p (fun ω => f (ω i)) = ∑ x, pr p (fun ω => ω i = x) * f x := by
  show ∑ ω, p.mass ω * f (ω i) = ∑ x, (∑ ω, p.mass ω * ch (ω i = x)) * f x
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single (ω i) (fun x _ hx => by rw [ch_not (Ne.symm hx), mul_zero, zero_mul]) fun h => absurd (mem_univ _) h, ch_of rfl, mul_one]
end general

/-- Length load of an edge between a uniform label in `[0, M)` and an independent one with probabilities `π`. -/
noncomputable def cnl (M : ℕ) (π : ℕ → ℝ) (d : ℕ) : ℝ := (∑ y ∈ range (M-d), π y + ∑ y ∈ Ico d M, π y) / M

theorem cnl_count {M d y : ℕ} (hd : 1 ≤ d) (hy : y < M) : ∑ u ∈ range M, ch (Nat.dist u y = d) = ch (y < M-d) + ch (d ≤ y) := by
  have h1 (u : ℕ) (hu : u ∈ range M) : ch (Nat.dist u y = d) = (if u = y+d then 1 else 0) + if d ≤ y ∧ u = y-d then (1:ℝ) else 0 := by
    unfold ch Nat.dist
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [sum_congr rfl h1, sum_add_distrib, sum_ite_eq']
  congr 1
  · unfold ch; simp only [mem_range]; split_ifs <;> first | rfl | (exfalso; omega)
  · by_cases h : d ≤ y
    · simp only [h, true_and]; rw [sum_ite_eq', if_pos (mem_range.2 (by omega)), ch_of trivial]
    · simp only [h, false_and, if_false, sum_const_zero]; rw [ch_not not_false]

section string
variable {u b : ℕ} (hu : 0 < u) (hb : 0 < b) {q L T H : ℕ} (hT : T + 20*(u*b) ≤ H)

/-- Shift of the labels of a string. -/
def strOff (x : Fin (20*(u*b))) : Fin H := ⟨T + x, by omega⟩

theorem off_inj : Function.Injective (strOff hT) := fun x y h => Fin.ext (by have := congrArg Fin.val h; simp only [strOff] at this; omega)

/-- **Law of a string.** -/
noncomputable def strL (Z : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))) : Law (Fin (q+13+1) ⊕ (Fin L × Fin (0+13+1)) → Fin H) :=
  glue (push (fun a j => strOff hT (a j)) Z) (glues fun _ => push (fun a j => strOff hT (a j)) F)

variable (Z : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b))))

theorem strL_seg (Q : (Fin (q+13+1) → Fin H) → Prop) : pr (strL (L := L) hT Z F) (fun ω => Q fun j => ω (.inl j)) = pr Z fun a => Q fun j => strOff hT (a j) := by
  unfold strL; rw [pr_glue_left, pr_push]

theorem strL_win (i : Fin L) (Q : (Fin (0+13+1) → Fin H) → Prop) : pr (strL (L := L) hT Z F) (fun ω => Q fun j => ω (.inr (i, j))) = pr F fun a => Q fun j => strOff hT (a j) := by
  unfold strL
  rw [pr_glue_right _ _ fun ω : Fin L × Fin (0+13+1) → Fin H => Q fun j => ω (i, j), pr_glues, pr_push]

theorem off_sum {r : ℕ} (p : Law (Fin r → Fin (20*(u*b)))) (x : Fin H) : ∑ j, pr p (fun a => strOff hT (a j) = x) = if T ≤ x.1 ∧ x.1 < T + 20*(u*b) then labOf p (x-T) else 0 := by
  unfold labOf pr
  rw [← mean_sum]
  by_cases h : T ≤ x.1 ∧ x.1 < T + 20*(u*b)
  · rw [if_pos h]
    refine congrArg _ (funext fun a => sum_congr rfl fun j _ => ?_)
    have : strOff hT (a j) = x ↔ (a j : ℕ) = x - T := by rw [Fin.ext_iff]; show T + (a j).1 = x.1 ↔ _; omega
    simp only [this]
  · rw [if_neg h, ← constant p 0]
    refine congrArg _ (funext fun a => sum_eq_zero fun j _ => ch_not fun e => h ?_)
    have h1 : T + (a j).1 = x.1 := congrArg Fin.val e
    have := (a j).2; omega

/-- **Labels of a string.** -/
theorem strL_lab (x : Fin H) : ∑ v, pr (strL (L := L) hT Z F) (fun ω => ω v = x) = if T ≤ x.1 ∧ x.1 < T + 20*(u*b) then labOf Z (x-T) + L * labOf F (x-T) else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∑ j, pr (strL (L := L) hT Z F) (fun ω => ω (.inl j) = x) = ∑ j, pr Z fun a => strOff hT (a j) = x := sum_congr rfl fun j _ => strL_seg hT Z F fun a => a j = x
  have h2 (i : Fin L) : ∑ j, pr (strL (L := L) hT Z F) (fun ω => ω (.inr (i, j)) = x) = ∑ j, pr F fun a => strOff hT (a j) = x := sum_congr rfl fun j _ => strL_win hT Z F i fun a => a j = x
  rw [h1, sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, off_sum, off_sum]
  split_ifs <;> simp

theorem off_len {r : ℕ} (p : Law (Fin (r+1) → Fin (20*(u*b)))) (d : ℕ) : ∑ e : Fin r, pr p (fun a => ln e.castSucc e.succ none none (fun j => strOff hT (a j)) = d) = lenOf p d := by
  unfold lenOf pr
  rw [← mean_sum]
  refine congrArg _ (funext fun a => sum_congr rfl fun e _ => ?_)
  have : ln e.castSucc e.succ none none (fun j => strOff hT (a j)) = Nat.dist (a e.castSucc) (a e.succ) := by
    show (((T + (a e.castSucc).1 : ℕ) : ℤ) - ((T + (a e.succ).1 : ℕ) : ℤ)).natAbs = _
    unfold Nat.dist; omega
  show ch (ln e.castSucc e.succ none none (fun j => strOff hT (a j)) = d) = _
  rw [this]

/-- **Inner edges of a string.** -/
theorem strL_len (d : ℕ) : ∑ e : Fin (q+13), pr (strL (L := L) hT Z F) (fun ω => ln (.inl e.castSucc) (.inl e.succ) none none ω = d) +
    ∑ i : Fin L, ∑ e : Fin (0+13), pr (strL (L := L) hT Z F) (fun ω => ln (.inr (i, e.castSucc)) (.inr (i, e.succ)) none none ω = d) = lenOf Z d + L * lenOf F d := by
  have h1 : ∑ e : Fin (q+13), pr (strL (L := L) hT Z F) (fun ω => ln (.inl e.castSucc) (.inl e.succ) none none ω = d) = lenOf Z d := by
    rw [← off_len hT Z d]; exact sum_congr rfl fun e _ => strL_seg hT Z F fun a => ln e.castSucc e.succ none none a = d
  have h2 (i : Fin L) : ∑ e : Fin (0+13), pr (strL (L := L) hT Z F) (fun ω => ln (.inr (i, e.castSucc)) (.inr (i, e.succ)) none none ω = d) = lenOf F d := by
    rw [← off_len hT F d]; exact sum_congr rfl fun e _ => strL_win hT Z F i fun a => ln e.castSucc e.succ none none a = d
  rw [h1, sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Edge at a uniform end.** `p`: any independent part whose variable `v` has its label in `[T, T+20ub)`; `F'`: a part whose variable `e` is uniform. -/
theorem conn_len {J : Type} [Fintype J] [DecidableEq J] {r : ℕ} (p : Law (J → Fin H)) (v : J) (hp : ∀ x : Fin H, ¬ (T ≤ x.1 ∧ x.1 < T + 20*(u*b)) → pr p (fun ω => ω v = x) = 0)
    (F' : Law (Fin r → Fin (20*(u*b)))) (e : Fin r) (hF : ∀ f : ℕ → ℝ, mean F' (fun ω => f (ω e)) = mean (un hu hb) fun a => f a) {d : ℕ} (hd : 1 ≤ d) :
    mean p (fun ω => mean F' fun a => ch (((strOff hT (a e) : ℤ) - (ω v : ℤ)).natAbs = d)) = cnl (20*(u*b)) (fun y => pr p fun ω => (ω v : ℕ) = T + y) d := by
  have h1 (x : Fin H) : mean F' (fun a => ch (((strOff hT (a e) : ℤ) - (x : ℤ)).natAbs = d)) = (∑ c ∈ range (20*(u*b)), ch (((T + c : ℕ) - (x:ℤ)).natAbs = d)) / (20*(u*b) : ℕ) :=
    (hF fun c => ch (((T + c : ℕ) - (x:ℤ)).natAbs = d)).trans (mean_unif _ fun c => ch (((T + c : ℕ) - (x:ℤ)).natAbs = d))
  simp only [h1]
  rw [mean_values p v fun x : Fin H => (∑ c ∈ range (20*(u*b)), ch (((T + c : ℕ) - (x:ℤ)).natAbs = d)) / (20*(u*b) : ℕ)]
  unfold cnl
  rw [sum_congr rfl fun x _ => (mul_div_assoc _ _ _).symm, ← sum_div]
  congr 1
  have h2 : ∑ x : Fin H, pr p (fun ω => ω v = x) * ∑ c ∈ range (20*(u*b)), ch (((T + c : ℕ) - (x:ℤ)).natAbs = d) =
      ∑ y ∈ range (20*(u*b)), pr p (fun ω => (ω v : ℕ) = T + y) * (ch (y < 20*(u*b)-d) + ch (d ≤ y)) := by
    symm
    refine sum_of_injOn (fun y => if h : T + y < H then ⟨T+y, h⟩ else ⟨0, by have := Nat.mul_pos hu hb; omega⟩) (fun y hy y' hy' h => ?_) (fun y _ => mem_coe.2 (mem_univ _)) (fun x _ hx => ?_) fun y hy => ?_
    · have a1 := mem_range.1 (mem_coe.1 hy); have a2 := mem_range.1 (mem_coe.1 hy')
      simp only [dif_pos (show T + y < H by omega), dif_pos (show T + y' < H by omega), Fin.mk.injEq] at h; omega
    · rw [hp x fun h => hx ⟨x-T, mem_coe.2 (mem_range.2 (by omega)), ?_⟩, zero_mul]
      show (if h : T + (x.1-T) < H then (⟨T+(x.1-T), h⟩ : Fin H) else _) = x
      rw [dif_pos (by have := x.2; omega)]; exact Fin.ext (by show T + (x.1-T) = x.1; omega)
    · have a1 := mem_range.1 hy
      simp only [dif_pos (show T + y < H by omega)]
      rw [← cnl_count hd a1]
      simp only [Fin.ext_iff]
      congr 1
      refine sum_congr rfl fun c _ => ?_
      have : (((T + c : ℕ):ℤ) - ((T + y : ℕ):ℤ)).natAbs = d ↔ Nat.dist c y = d := by unfold Nat.dist; omega
      simp only [this]
  rw [h2, sum_congr rfl fun y _ => mul_add _ _ _, sum_add_distrib]
  congr 1
  · rw [← sum_subset (range_subset.2 (Nat.sub_le _ d)) fun y _ hy => by rw [ch_not fun h => hy (mem_range.2 h), mul_zero]]
    exact sum_congr rfl fun y hy => by rw [ch_of (mem_range.1 hy), mul_one]
  · have h3 : Ico d (20*(u*b)) ⊆ range (20*(u*b)) := fun y hy => mem_range.2 (mem_Ico.1 hy).2
    rw [← sum_subset h3 fun y hy hy' => by rw [ch_not fun h => hy' (mem_Ico.2 ⟨h, mem_range.1 hy⟩), mul_zero]]
    exact sum_congr rfl fun y hy => by rw [ch_of (mem_Ico.1 hy).1, mul_one]

end string
end LargeTrees.LongChains
