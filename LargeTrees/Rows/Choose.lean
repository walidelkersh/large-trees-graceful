import LargeTrees.Round.Blocks

/-!
# Choosing the reserve

`exists_Q`: in a set of `O(m)` objects there is a subset `Q` of density at most `7γ` that contains a
fixed positive fraction of every one of `O(m)` families of sets of size at most three, when each
family has at least `a m D` members and every object lies in at most `D` of them.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding RandomTree.Colour LargeTrees.Round
open scoped Classical

variable {S : Type} [Fintype S]

/-- A biased coin. -/
def coin (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : Law Bool where
  mass b := if b then γ else 1 - γ
  pos b := by cases b <;> simp [h0, h1]
  total := by simp

def heads (y : S → Bool) : Finset S := univ.filter fun s => y s = true

theorem count_tail (𝓐 : Finset (Finset S)) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) {D : ℕ}
    (hs : ∀ X ∈ 𝓐, X.card ≤ 3) (hd : ∀ s, ∀ 𝓑 ⊆ 𝓐, (∀ X ∈ 𝓑, s ∈ X) → 𝓑.card ≤ D) {b G : ℝ}
    (hb : 0 ≤ b) (hG : 0 < G) (hG' : Fintype.card S * (γ⁻¹^3 * D)^2 ≤ G) :
    prob (product fun _ : S => coin γ h0.le h1) (fun y =>
      b ≤ |((𝓐.filter fun X => X ⊆ heads y).card : ℝ) - ∑ X ∈ 𝓐, γ^X.card|) ≤
        2 * exp (-(b^2/(2*G))) := by
  let P : S → Law Bool := fun _ => coin γ h0.le h1
  let X : S → (S → Bool) → ℝ := fun v y => if y v then γ⁻¹ else 0
  let β : S → Finset S := fun v => {v}
  let a : ↥𝓐 → ℝ := fun e => γ^e.val.card
  have hX : ∀ v, Depends (β v) (X v) := fun v x y h => by
    simp only [X, h v (mem_singleton_self v)]
  have hm : ∀ v, mean (product P) (X v) = 1 := fun v => by
    have h2 := RandomTree.Colour.resample P v (X v)
    rw [← h2]
    have h3 : (fun x => mean (P v) fun c => X v (update x v c)) = fun _ => 1 := funext fun x => by
      simp [mean, X, P, coin, h0.ne']
    rw [h3]
    exact constant _ _
  have hp : (1:ℝ) ≤ γ⁻¹ := (one_le_inv₀ h0).2 h1
  have hpoly (y) : poly a (fun e : ↥𝓐 => e.val) X y =
      ((𝓐.filter fun X => X ⊆ heads y).card : ℝ) := by
    unfold poly
    rw [card_filter, Nat.cast_sum, ← sum_coe_sort 𝓐 fun Z => ((if Z ⊆ heads y then 1 else 0 : ℕ) : ℝ)]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e.val ⊆ heads y
    · rw [if_pos h, prod_congr rfl fun v hv => by
        simp only [X]; rw [if_pos (mem_filter.1 (h hv)).2], prod_const]
      simp only [a]
      rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow, Nat.cast_one]
    · obtain ⟨v, hv, hv'⟩ := not_subset.1 h
      rw [if_neg h, prod_eq_zero (f:=fun v => X v y) hv, mul_zero, Nat.cast_zero]
      have : y v ≠ true := fun h => hv' (mem_filter.2 ⟨mem_univ _, h⟩)
      simp [X, this]
  have hmean : mean (product P) (poly a (fun e : ↥𝓐 => e.val) X) = ∑ X ∈ 𝓐, γ^X.card := by
    rw [poly_mean hX hm a fun e u _ v _ huv => by simpa [β] using huv.symm]
    exact sum_coe_sort 𝓐 fun Z => γ^Z.card
  have hch := poly_changes (p:=γ⁻¹) (r:=3) (β:=β) hp
    (fun v y => by simp only [X]; split <;> simp [h0.le])
    (fun v y => by simp only [X]; split <;> simp [h0.le]) hX
    (a:=a) (fun e => pow_nonneg h0.le _) (S:=fun e : ↥𝓐 => e.val) fun e => hs _ e.2
  have hinf (i : S) : infl β (load (fun e : ↥𝓐 => e.val) a) i ≤ D := by
    have h2 : infl β (load (fun e : ↥𝓐 => e.val) a) i = load (fun e : ↥𝓐 => e.val) a i := by
      simp [infl, β]
    rw [h2]
    have h3 := hd i (𝓐.filter fun X => i ∈ X) (filter_subset _ _) fun X hX => (mem_filter.1 hX).2
    refine le_trans ?_ (Nat.cast_le.2 h3)
    rw [card_filter, Nat.cast_sum, ← sum_coe_sort 𝓐 fun Z => ((if i ∈ Z then 1 else 0 : ℕ) : ℝ)]
    refine sum_le_sum fun e _ => ?_
    by_cases h : i ∈ e.val
    · simp only [inc, h, if_true, mul_one, Nat.cast_one]
      exact pow_le_one₀ h0.le h1
    · simp [inc, h]
  have hsq : ∑ i, (γ⁻¹^3 * infl β (load (fun e : ↥𝓐 => e.val) a) i)^2 ≤ G := by
    refine (sum_le_card_nsmul _ _ ((γ⁻¹^3 * D)^2) fun i _ => ?_).trans ?_
    · have h2 : 0 ≤ infl β (load (fun e : ↥𝓐 => e.val) a) i :=
        infl_nn (fun v => sum_nonneg fun e _ => mul_nonneg (pow_nonneg h0.le _) (inc_nn _ _ _)) i
      exact pow_le_pow_left₀ (mul_nonneg (by positivity) h2)
        (mul_le_mul_of_nonneg_left (hinf i) (by positivity)) 2
    · rwa [nsmul_eq_mul, card_univ]
  have h2 := tail P hch hG hsq hb
  rw [hmean] at h2
  simpa only [hpoly] using h2

/-- **Random subset.** -/
theorem exists_Q {γ a : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (S J : Type) [Fintype S] [Fintype J], (Fintype.card S : ℝ) ≤ 6*m →
      (Fintype.card J : ℝ) ≤ 20*m → ∀ (𝓐 : J → Finset (Finset S)) (D : J → ℕ),
      (∀ j, ∀ X ∈ 𝓐 j, X.card ≤ 3) →
      (∀ j s, ∀ 𝓑 ⊆ 𝓐 j, (∀ X ∈ 𝓑, s ∈ X) → 𝓑.card ≤ D j) → (∀ j, 1 ≤ D j) →
      (∀ j, a*m*D j ≤ ((𝓐 j).card : ℝ)) →
      ∃ Q : Finset S, (Q.card : ℝ) ≤ 7*γ*m ∧
        ∀ j, ∃ 𝓑 ⊆ 𝓐 j, (∀ X ∈ 𝓑, X ⊆ Q) ∧ γ^3*a/2*m*D j ≤ (𝓑.card : ℝ) := by
  let κ : ℝ := γ^12*a^2/48
  have hκ : 0 < κ := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (84/κ^2)
  refine ⟨max m₀ 1, fun m hm S J _ _ hS hJ 𝓐 D hs hd hD hA => ?_⟩
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (le_max_right m₀ 1).trans hm
  have hmpos : (0:ℝ) < m := one_pos.trans_le hm1
  have hmκ : 84/κ^2 < m := hm₀.trans_le (by exact_mod_cast (le_max_left m₀ 1).trans hm)
  let 𝓐' : Option J → Finset (Finset S) := fun o => o.elim (univ.image fun s => {s}) 𝓐
  let D' : Option J → ℕ := fun o => o.elim 1 D
  have hs' (o) : ∀ X ∈ 𝓐' o, X.card ≤ 3 := by
    cases o with
    | some j => exact hs j
    | none =>
      intro X hX
      obtain ⟨s, _, rfl⟩ := mem_image.1 hX
      simp
  have hd' (o s) : ∀ 𝓑 ⊆ 𝓐' o, (∀ X ∈ 𝓑, s ∈ X) → 𝓑.card ≤ D' o := by
    cases o with
    | some j => exact hd j s
    | none =>
      intro 𝓑 hB hs
      refine (card_le_card (t:={{s}}) fun X hX => ?_).trans (by simp [D'])
      obtain ⟨t, _, rfl⟩ := mem_image.1 (hB hX)
      rw [mem_singleton.1 (hs _ hX)]
      exact mem_singleton_self _
  have hD' (o) : (1:ℝ) ≤ D' o := by
    cases o with
    | some j => exact_mod_cast hD j
    | none => simp [D']
  let P := product fun _ : S => coin γ h0.le h1
  let bad : Option J → (S → Bool) → Prop := fun o y => γ^3*a/2*m*D' o ≤
    |(((𝓐' o).filter fun X => X ⊆ heads y).card : ℝ) - ∑ X ∈ 𝓐' o, γ^X.card|
  have hbad (o) : prob P (bad o) ≤ 2*exp (-(κ*m)) := by
    have hDo := one_pos.trans_le (hD' o)
    have h2 := count_tail (𝓐' o) h0 h1 (hs' o) (hd' o) (b:=γ^3*a/2*m*D' o)
      (G:=6*m*(γ⁻¹^3 * D' o)^2) (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hS (by positivity))
    refine h2.trans (le_of_eq ?_)
    congr 3
    simp only [κ]
    field_simp
    ring
  have hlt : prob P (fun y => ∃ o, bad o y) < 1 := by
    refine (union_bound P _ bad fun _ h => h).trans_lt ((sum_le_sum fun o _ => hbad o).trans_lt ?_)
    rw [sum_const, card_univ, Fintype.card_option, nsmul_eq_mul]
    push_cast
    have h2 : (κ*m)^2/2 < exp (κ*m) := by
      have := Real.quadratic_le_exp_of_nonneg (mul_pos hκ hmpos).le
      linarith only [this, mul_pos hκ hmpos]
    have h3 : 84 < κ^2*m := by rwa [div_lt_iff₀ (by positivity), mul_comm] at hmκ
    have h4 : 42*m < exp (κ*m) := by nlinarith only [h2, h3, hmpos]
    rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    linarith only [h4, hJ, hm1]
  obtain ⟨y, _, hy⟩ := positive_outcome hlt
  have hgood (o) := not_le.1 fun h => hy ⟨o, h⟩
  refine ⟨heads y, ?_, fun j => ⟨(𝓐 j).filter fun X => X ⊆ heads y, filter_subset _ _,
    fun X hX => (mem_filter.1 hX).2, ?_⟩⟩
  · have h2 := (abs_lt.1 (hgood none)).2
    have h3 : (((𝓐' none).filter fun X => X ⊆ heads y).card : ℝ) = (heads y).card := by
      have : (𝓐' none).filter (fun X => X ⊆ heads y) = (heads y).image fun s => {s} := by
        ext X
        simp only [𝓐', Option.elim, mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨s, rfl⟩, h⟩
          exact ⟨s, singleton_subset_iff.1 h, rfl⟩
        · rintro ⟨s, h, rfl⟩
          exact ⟨⟨s, rfl⟩, singleton_subset_iff.2 h⟩
      rw [this, card_image_of_injective _ singleton_injective]
    have h4 : ∑ X ∈ 𝓐' none, γ^X.card = Fintype.card S * γ := by
      show ∑ X ∈ univ.image (fun s : S => ({s} : Finset S)), γ^X.card = _
      rw [sum_image fun _ _ _ _ h => singleton_injective h]
      simp
    rw [h3, h4] at h2
    have h5 : γ^3*a/2 ≤ γ := by
      have h6 : γ^2 ≤ 1 := pow_le_one₀ h0.le h1
      have h7 : γ^2*a ≤ 1 := mul_le_one₀ h6 ha.le ha1
      nlinarith only [h7, h0]
    have h6 : γ^3*a/2*m*(D' none : ℕ) ≤ γ*m := by
      simp only [D', Option.elim, Nat.cast_one, mul_one]
      exact mul_le_mul_of_nonneg_right h5 hmpos.le
    nlinarith only [h2, h6, mul_le_mul_of_nonneg_right hS h0.le]
  · have h2 := (abs_lt.1 (hgood (some j))).1
    have h3 : γ^3*(a*m*D j) ≤ ∑ X ∈ 𝓐 j, γ^X.card := by
      refine (mul_le_mul_of_nonneg_left (hA j) (by positivity)).trans ?_
      rw [mul_comm, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun X hX => pow_le_pow_of_le_one h0.le h1 (hs j X hX)
    have h4 : -(γ^3*a/2*m*(D j:ℝ)) < (((𝓐 j).filter fun X => X ⊆ heads y).card : ℝ) -
      ∑ X ∈ 𝓐 j, γ^X.card := h2
    linarith only [h3, h4]

end LargeTrees.Rows
