import LargeTrees.Round.Blocks
import LargeTrees.Rows.Numbers

/-!
# Rows: random colours of integers

Integers `0..m` get independent colours; a colour decides in which of the three parts the integer is
present. `typical`: `O(m⁴)` weighted pattern counts with influences `O(1/m)` are simultaneously near
their means. `counts` is the version for cardinalities. Laws may be any finite laws, so marks may
depend on the label colour of the same integer.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Colour LargeTrees.Round
open scoped Classical

variable {m : ℕ} {𝒜 : Type} [Fintype 𝒜]

/-- Objects present under the colouring `y`. -/
def drawn (sel : 𝒜 → Fin 3 → Prop) (y : Fin (m+1) → 𝒜) : Finset (Nm m) :=
  univ.filter fun v => sel (y v.2) v.1

/-- Probability that an object is present. -/
def pr (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop) (v : Nm m) : ℝ :=
  prob (P v.2) fun a => sel a v.1

def val {E : Type} [Fintype E] (S : E → Finset (Nm m)) (b : E → ℝ) (G : Finset (Nm m)) : ℝ :=
  ∑ e, if S e ⊆ G then b e else 0

def avg {E : Type} [Fintype E] (S : E → Finset (Nm m)) (b : E → ℝ) (p : Nm m → ℝ) : ℝ :=
  ∑ e, b e * ∏ v ∈ S e, p v

/-- Different objects of `S` sit on different integers. -/
def Apart (S : Finset (Nm m)) : Prop := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.2 ≠ v.2

variable (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop)

theorem mean_one (v : Nm m) :
    mean (product P) (fun y => if sel (y v.2) v.1 then (1:ℝ) else 0) = pr P sel v := by
  rw [← RandomTree.Colour.resample P v.2]
  simp only [update_self]
  exact constant _ _

theorem mean_all {S : Finset (Nm m)} (hS : Apart S) :
    mean (product P) (fun y => if S ⊆ drawn sel y then (1:ℝ) else 0) = ∏ v ∈ S, pr P sel v := by
  induction S using Finset.induction_on with
  | empty => simp only [empty_subset, if_true, prod_empty]; exact constant _ _
  | @insert u S hu ih =>
    have h1 (y : Fin (m+1) → 𝒜) : (if insert u S ⊆ drawn sel y then (1:ℝ) else 0) =
        (if sel (y u.2) u.1 then (1:ℝ) else 0) * if S ⊆ drawn sel y then (1:ℝ) else 0 := by
      have h2 : u ∈ drawn sel y ↔ sel (y u.2) u.1 := by simp [drawn]
      simp only [insert_subset_iff, h2]
      by_cases h3 : sel (y u.2) u.1 <;> simp [h3]
    simp only [h1]
    rw [mean_mul_indep P (a:={u.2}) (b:=S.image Prod.snd), mean_one, ih, prod_insert hu]
    · exact fun a ha b hb => hS a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    · intro x y h
      simp only [h u.2 (mem_singleton_self _)]
    · intro x y h
      have h2 : S ⊆ drawn sel x ↔ S ⊆ drawn sel y := by
        simp only [subset_iff, drawn, mem_filter, mem_univ, true_and]
        exact forall₂_congr fun v hv => by rw [h v.2 (mem_image_of_mem _ hv)]
      simp only [h2]
    · rw [disjoint_singleton_left]
      intro h
      obtain ⟨v, hv, hv'⟩ := mem_image.1 h
      exact hS v (mem_insert_of_mem hv) u (mem_insert_self _ _) (by rintro rfl; exact hu hv) hv'

variable {E : Type} [Fintype E] {S : E → Finset (Nm m)} {b : E → ℝ} {c : ℝ}

theorem mean_val (hS : ∀ e, b e ≠ 0 → Apart (S e)) :
    mean (product P) (fun y => val S b (drawn sel y)) = avg S b (pr P sel) := by
  unfold val avg
  rw [mean_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : b e = 0
  · simp only [h, ite_self, zero_mul]; exact constant _ _
  · rw [← mean_all P sel (hS e h), ← RandomTree.Colour.mul]
    exact congrArg _ (funext fun y => by split <;> simp)

omit [Fintype 𝒜] in
theorem val_changes (hb : ∀ e, 0 ≤ b e) (hc : ∀ v, ∑ e, (if v ∈ S e then b e else 0) ≤ c) :
    Changes (fun y : Fin (m+1) → 𝒜 => val S b (drawn sel y)) fun _ => 3*c := by
  intro i y a a'
  unfold val
  rw [← sum_sub_distrib]
  have key (e : E) : |(if S e ⊆ drawn sel (update y i a) then b e else 0) -
      if S e ⊆ drawn sel (update y i a') then b e else 0| ≤
      ∑ j : Fin 3, if ((j, i) : Nm m) ∈ S e then b e else 0 := by
    have hnn (j : Fin 3) (_ : j ∈ univ) : 0 ≤ if ((j, i) : Nm m) ∈ S e then b e else 0 := by
      split; exacts [hb e, le_rfl]
    by_cases h : ∃ j : Fin 3, ((j, i) : Nm m) ∈ S e
    · obtain ⟨j, hj⟩ := h
      refine le_trans ?_ (single_le_sum hnn (mem_univ j))
      rw [if_pos hj]
      have := hb e
      split <;> split <;> simp [abs_of_nonneg, this]
    · have h2 : S e ⊆ drawn sel (update y i a) ↔ S e ⊆ drawn sel (update y i a') := by
        simp only [subset_iff, drawn, mem_filter, mem_univ, true_and]
        refine forall₂_congr fun v hv => ?_
        have hne : v.2 ≠ i := fun h3 => h ⟨v.1, by rw [← h3]; exact hv⟩
        rw [update_of_ne hne, update_of_ne hne]
      simp only [h2, sub_self, abs_zero]
      exact sum_nonneg hnn
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => key e).trans ?_)
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ c fun j _ => hc _).trans (le_of_eq ?_)
  simp

/-- **Simultaneous concentration.** -/
theorem typical {D η ε : ℝ} (hD : 0 < D) (hη : 0 < η) (hε : 0 < ε) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜)
      (sel : 𝒜 → Fin 3 → Prop) (ι E : Type) [Fintype ι] [Fintype E],
      (Fintype.card ι : ℝ) ≤ 100*(m:ℝ)^4 → ∀ (S : ι → E → Finset (Nm m)) (b : ι → E → ℝ),
      (∀ i e, 0 ≤ b i e) → (∀ i e, b i e ≠ 0 → Apart (S i e)) →
      (∀ i v, ∑ e, (if v ∈ S i e then b i e else 0) ≤ D/m) →
      prob (product P) (fun y => ¬ ∀ i, |val (S i) (b i) (drawn sel y) -
        avg (S i) (b i) (pr P sel)| ≤ η) ≤ ε := by
  let κ := η^2/(36*D^2)
  have hκ : 0 < κ := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (24000/(κ^5*ε))
  refine ⟨max m₀ 1, le_max_right _ _, fun m hm 𝒜 _ P sel ι E _ _ hι S b hb hS hD' => ?_⟩
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (le_max_right m₀ 1).trans hm
  have hm0 : (0:ℝ) < m := one_pos.trans_le hm1
  have hmκ : 24000/(κ^5*ε) ≤ m := hm₀.trans (by exact_mod_cast (le_max_left m₀ 1).trans hm)
  have h1 (i : ι) : prob (product P) (fun y => η ≤ |val (S i) (b i) (drawn sel y) -
      mean (product P) fun y => val (S i) (b i) (drawn sel y)|) ≤ 2*exp (-(κ*m)) := by
    have h2 := tail P (val_changes sel (hb i) (hD' i)) (G:=18*D^2/m) (b:=η) (by positivity) (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc', div_pow,
        mul_div_assoc', div_le_div_iff₀ (by positivity) hm0]
      push_cast
      have h3 : 0 ≤ D^2*m*(m-1) := mul_nonneg (by positivity) (by linarith only [hm1])
      nlinarith only [h3]) hη.le
    refine h2.trans (le_of_eq ?_)
    congr 3
    simp only [κ]
    field_simp
    ring
  refine (union_bound _ _ (fun i y => η ≤ |val (S i) (b i) (drawn sel y) -
      mean (product P) fun y => val (S i) (b i) (drawn sel y)|) fun y hy => ?_).trans
    ((sum_le_sum fun i _ => h1 i).trans ?_)
  · push_neg at hy
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, by dsimp only; rw [mean_val P sel (hS i)]; exact hi.le⟩
  · rw [sum_const, card_univ, nsmul_eq_mul, exp_neg, ← mul_assoc, ← div_eq_mul_inv,
      div_le_iff₀ (exp_pos _)]
    have h3 : (κ*m)^5/120 ≤ exp (κ*m) := by
      have := Real.pow_div_factorial_le_exp (κ*m) (mul_pos hκ hm0).le 5
      norm_num [Nat.factorial] at this
      exact this
    have h4 : 24000 ≤ m*(κ^5*ε) := (div_le_iff₀ (by positivity)).1 hmκ
    have h5 := mul_le_mul_of_nonneg_left h3 hε.le
    have h6 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (m:ℝ)^4)
    have h7 : ε*((κ*m)^5/120) = m*(κ^5*ε)*m^4/120 := by ring
    rw [h7] at h5
    linarith only [h5, h6, hι]

/-- **Simultaneous counts.** -/
theorem counts {p₀ η ε : ℝ} (D : ℕ) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) (hη : 0 < η) (hε : 0 < ε) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜)
      (sel : 𝒜 → Fin 3 → Prop) (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ 100*(m:ℝ)^4 →
      ∀ (A : ι → Finset ℕ) (S : ι → ℕ → Finset (Nm m)), (∀ i, ∀ a ∈ A i, a ≤ m) →
      (∀ i, ∀ a ∈ A i, Apart (S i a) ∧ (S i a).card ≤ 5 ∧ ∀ v ∈ S i a, p₀ ≤ pr P sel v) →
      (∀ i v, ∀ A' ⊆ A i, (∀ a ∈ A', v ∈ S i a) → A'.card ≤ D) →
      prob (product P) (fun y => ¬ ∀ i, p₀^5*(A i).card - η*m ≤
        (((A i).filter fun a => S i a ⊆ drawn sel y).card : ℝ)) ≤ ε := by
  obtain ⟨m₀, h1, h⟩ := typical (D:=D+1) (by positivity) hη hε
  refine ⟨m₀, h1, fun m hm 𝒜 _ P sel ι _ hι A S hA hS hD => ?_⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast h1.trans hm
  let b : ι → Fin (m+1) → ℝ := fun i e => if e.val ∈ A i then 1/m else 0
  have hsum (i) (f : ℕ → ℝ) : ∑ e : Fin (m+1), (if e.val ∈ A i then f e.val else 0) =
      ∑ a ∈ A i, f a := by
    rw [Fin.sum_univ_eq_sum_range (fun a => if a ∈ A i then f a else 0) (m+1), ← sum_filter]
    congr 1
    ext a
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun ha => Nat.lt_succ_of_le (hA i a ha)
  have h2 := h m hm 𝒜 P sel ι (Fin (m+1)) hι (fun i e => S i e.val) b
    (fun i e => by simp only [b]; split <;> positivity)
    (fun i e he => (hS i _ (Classical.byContradiction fun h3 => he (if_neg h3))).1)
    (fun i v => by
      have h3 (e : Fin (m+1)) : (if v ∈ S i e.val then b i e else 0) =
          if e.val ∈ A i then (if v ∈ S i e.val then (1:ℝ)/m else 0) else 0 := by
        simp only [b]; split <;> split <;> rfl
      simp only [h3]
      rw [hsum i fun a => if v ∈ S i a then (1:ℝ)/m else 0, ← sum_filter, sum_const, nsmul_eq_mul,
        mul_one_div]
      refine div_le_div_of_nonneg_right ?_ hm0.le
      have h4 := hD i v _ (filter_subset (fun a => v ∈ S i a) _) fun a ha => (mem_filter.1 ha).2
      have h5 : (((A i).filter fun a => v ∈ S i a).card : ℝ) ≤ D := by exact_mod_cast h4
      linarith only [h5])
  refine (RandomTree.Colour.mono _ fun y => ?_).trans h2
  have himp : (∀ i, |val (fun e : Fin (m+1) => S i e.val) (b i) (drawn sel y) -
      avg (fun e : Fin (m+1) => S i e.val) (b i) (pr P sel)| ≤ η) → ∀ i, p₀^5*(A i).card - η*m ≤
      (((A i).filter fun a => S i a ⊆ drawn sel y).card : ℝ) := fun hy i => by
    have h3 : val (fun e : Fin (m+1) => S i e.val) (b i) (drawn sel y) =
        ((A i).filter fun a => S i a ⊆ drawn sel y).card / m := by
      have h4 (e : Fin (m+1)) : (if S i e.val ⊆ drawn sel y then b i e else 0) =
          if e.val ∈ A i then (if S i e.val ⊆ drawn sel y then (1:ℝ)/m else 0) else 0 := by
        simp only [b]; split <;> split <;> rfl
      unfold val
      simp only [h4]
      rw [hsum i fun a => if S i a ⊆ drawn sel y then (1:ℝ)/m else 0, ← sum_filter, sum_const,
        nsmul_eq_mul, mul_one_div]
    have h4 : p₀^5*(A i).card/m ≤ avg (fun e : Fin (m+1) => S i e.val) (b i) (pr P sel) := by
      have h5 (e : Fin (m+1)) : b i e * ∏ v ∈ S i e.val, pr P sel v =
          if e.val ∈ A i then 1/m * ∏ v ∈ S i e.val, pr P sel v else 0 := by
        simp only [b]; split <;> simp
      unfold avg
      simp only [h5]
      rw [hsum i fun a => 1/m * ∏ v ∈ S i a, pr P sel v]
      have h6 := card_nsmul_le_sum (A i) (fun a => 1/m * ∏ v ∈ S i a, pr P sel v) (1/m*p₀^5)
        fun a ha => by
          obtain ⟨-, h7, h8⟩ := hS i a ha
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (pow_le_pow_of_le_one hp.le hp1 h7).trans ?_
          rw [← prod_const]
          exact prod_le_prod (fun _ _ => hp.le) h8
      refine le_trans (le_of_eq ?_) h6
      rw [nsmul_eq_mul]
      ring
    have h5 := (abs_le.1 (hy i)).1
    rw [h3] at h5
    have h6 : (p₀^5*(A i).card - η*m)/m ≤ ((A i).filter fun a => S i a ⊆ drawn sel y).card / m := by
      rw [sub_div, mul_div_assoc η, div_self hm0.ne', mul_one]
      linarith only [h4, h5]
    exact (div_le_div_iff_of_pos_right hm0).1 h6
  by_cases h3 : ∀ i, |val (fun e : Fin (m+1) => S i e.val) (b i) (drawn sel y) -
      avg (fun e : Fin (m+1) => S i e.val) (b i) (pr P sel)| ≤ η
  · rw [if_neg (not_not.2 (himp h3)), if_neg (not_not.2 h3)]
  · rw [if_pos h3]
    split <;> norm_num

/-- Several unlikely failures. -/
theorem prob_and {B : Type} [Fintype B] (p : Law B) {U V : B → Prop} {ε₁ ε₂ : ℝ}
    (h1 : prob p (fun x => ¬ U x) ≤ ε₁) (h2 : prob p (fun x => ¬ V x) ≤ ε₂) :
    prob p (fun x => ¬ (U x ∧ V x)) ≤ ε₁ + ε₂ := by
  refine le_trans ?_ (add_le_add h1 h2)
  unfold prob
  rw [← RandomTree.Colour.add]
  refine RandomTree.Colour.mono _ fun x => ?_
  by_cases hU : U x <;> by_cases hV : V x <;> simp [hU, hV]

end LargeTrees.Rows
