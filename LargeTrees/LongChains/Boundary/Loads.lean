import LargeTrees.LongChains.Boundary.ScaleWeights

/-!
# Classes 3/4: loads of the boundary rows

A shape has slopes `a i ≤ A` of its vertices (`ce i`: centre of a gadget, whose two sides are counted too) and edges with slopes `p e`, `p' e`. On the scale `j` there are `η j` rows per unit of weight, in blocks of size `Q j`.
**`bdry_cover`**: a label at depth `δ` is covered at most `y (1+6ϑ)/2 * ∑ c_i/a_i` times, where `y` bounds `η j` and `ϑ` the relative block size on the scales that reach `δ`; **`bdry_len`**, **`bdry_len_ge`**: a length
with deficit `h` is covered about `y ∑ 1/(p+p')` times.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {J E : Type} [Fintype J] [Fintype E] {H U m A : ℕ} {Q : ℕ → ℕ} {η : ℕ → ℝ}

/-- Load of the label `x` by one vertex of slope `a` on the scale `j`. -/
def bl1 (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (H a j x : ℕ) : ℝ :=
  η j * ((labW a (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) x + labW a (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) (H-1-x)) / 2)

/-- Load of the deficits `h`, `h'` by one edge on the scale `j`. -/
def be1 (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (a a' j h h' : ℕ) : ℝ :=
  η j * ((lenW a a' (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) h + lenW a a' (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) h') / 2)

theorem labW_nn (a Q : ℕ) (T : Finset ℕ) {W : ℕ → ℝ} (h : ∀ t, 0 ≤ W t) (x : ℕ) : 0 ≤ labW a Q T W x := sum_nonneg fun t _ => mul_nonneg (h t) (by positivity)

theorem bl1_nn (η0 : ∀ j, 0 ≤ η j) (H a j x : ℕ) : 0 ≤ bl1 U Q η H a j x :=
  mul_nonneg (η0 j) (div_nonneg (add_nonneg (labW_nn _ _ _ (fun _ => wt_nn _ _ _) _) (labW_nn _ _ _ (fun _ => wt_nn _ _ _) _)) two_pos.le)

/-- One vertex, all scales; `x`, `H-1-x` are the label and its mirror image. -/
theorem bl1_sum {a : ℕ} (ha : 1 ≤ a) (hA : a ≤ A) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) (η0 : ∀ j, 0 ≤ η j) {y y' ϑ : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (hϑ : 0 ≤ ϑ) {x : ℕ}
    (h : ∀ j < m, x < 3*(A*(2^j*U)) → η j ≤ y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) (h' : ∀ j < m, H-1-x < 3*(A*(2^j*U)) → η j ≤ y' ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) :
    ∑ j ∈ range m, bl1 U Q η H a j x ≤ (y + y') * (1 + 6*ϑ) / 2 / a := by
  have key {z : ℕ} {Y : ℝ} (h0 : ∀ j < m, z < 3*(A*(2^j*U)) → η j ≤ Y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) : ∀ j < m, Rel U j (z/a) → η j ≤ Y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) := fun j hj h1 => h0 j hj (by
    have h2 := (Nat.div_lt_iff_lt_mul (by omega)).1 h1.2
    calc z < 3*(2^j*U)*a := h2
      _ ≤ 3*(2^j*U)*A := Nat.mul_le_mul_left _ hA
      _ = _ := by ring)
  have h1 := scales_lab ha hU hQ0 hQ η0 hy hϑ (key h) (fun j => Ico 1 (2*(2^j*U)))
  have h2 := scales_lab ha hU hQ0 hQ η0 hy' hϑ (key h') (fun j => Ico 1 (2*(2^j*U)))
  have e : ∑ j ∈ range m, bl1 U Q η H a j x = (∑ j ∈ range m, η j * labW a (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) x +
      ∑ j ∈ range m, η j * labW a (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) (H-1-x)) / 2 := by
    rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun j _ => by unfold bl1; ring
  rw [e]
  calc _ ≤ (y*(1 + 6*ϑ)/a + y'*(1 + 6*ϑ)/a)/2 := div_le_div_of_nonneg_right (add_le_add h1 h2) two_pos.le
    _ = _ := by ring

/-- **Labels of the boundary rows.** -/
theorem bdry_cover (a : J → ℕ) (ce : J → Prop) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ A) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) (η0 : ∀ j, 0 ≤ η j) (far : ∀ j < m, H ≤ 6*(A*(2^j*U)) + 1 → η j = 0)
    {x : ℕ} (hx : x < H) {y ϑ : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (h : ∀ j < m, min x (H-1-x) ≤ 3*(A*(2^j*U)) → η j ≤ y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) :
    ∑ j ∈ range m, ∑ i, (bl1 U Q η H (a i) j x + if ce i then bl1 U Q η H (a i) j (H-x) + bl1 U Q η H (a i) j (H-1-x) else 0) ≤ y * (1 + 6*ϑ) / 2 * ∑ i, (if ce i then 3 else 1) / (a i : ℝ) := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have ai := ha i
  have a0 : (0:ℝ) < a i := by exact_mod_cast (by omega : 0 < a i)
  -- a label and its mirror image: one of them is far
  have one {z z' : ℕ} (hz' : z' = H - 1 - z) (h1 : (z ≤ H - x ∧ x ≤ z + 1) ∨ (H-1-x ≤ z ∧ z ≤ H - x) ∨ z = x) : ∑ j ∈ range m, bl1 U Q η H (a i) j z ≤ y * (1 + 6*ϑ) / 2 / a i := by
    by_cases hn : 2*z + 1 ≤ H
    · have := bl1_sum (H := H) (x := z) (y := y) (y' := 0) ai.1 ai.2 hU hQ0 hQ η0 hy le_rfl hϑ (fun j hj hh => h j hj (by omega)) fun j hj hh => ⟨(far j hj (by omega)).le, (h j hj (by omega)).2⟩
      rwa [add_zero] at this
    · have := bl1_sum (H := H) (x := z) (y := 0) (y' := y) ai.1 ai.2 hU hQ0 hQ η0 le_rfl hy hϑ (fun j hj hh => ⟨(far j hj (by omega)).le, (h j hj (by omega)).2⟩) fun j hj hh => h j hj (by omega)
      rwa [zero_add] at this
  have t1 := one (z := x) rfl (.inr (.inr rfl))
  rw [sum_add_distrib]
  by_cases hc : ce i
  · simp only [if_pos hc]
    rw [sum_add_distrib]
    have t2 := one (z := H - x) rfl (.inr (.inl ⟨by omega, le_rfl⟩))
    have t3 := one (z := H - 1 - x) rfl (.inr (.inl ⟨le_rfl, by omega⟩))
    have e : y * (1 + 6*ϑ) / 2 * (3 / (a i : ℝ)) = 3 * (y * (1 + 6*ϑ) / 2 / a i) := by ring
    rw [e]; linarith
  · simp only [if_neg hc, sum_const_zero, add_zero]
    rw [mul_one_div]; exact t1

/-- Scales that reach a deficit in `[h₀, h₁]`. -/
def Rch (U A j h₀ h₁ : ℕ) : Prop := h₀ ≤ 6*(A*(2^j*U)) ∧ (j = 0 ∨ 2^j*U ≤ h₁)

theorem Rel.rch {p p' j k h₀ h₁ : ℕ} (h0 : 1 ≤ p ∧ p ≤ A) (h0' : 1 ≤ p' ∧ p' ≤ A) (hk : h₀ ≤ k ∧ k ≤ h₁) (h : Rel U j (k/(p+p'))) : Rch U A j h₀ h₁ := by
  constructor
  · have h2 := (Nat.div_lt_iff_lt_mul (by omega)).1 h.2
    have : 3*(2^j*U)*(p + p') ≤ 6*(A*(2^j*U)) := by
      calc 3*(2^j*U)*(p + p') ≤ 3*(2^j*U)*(A + A) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    omega
  · refine h.1.imp_right fun h1 => ?_
    have := Nat.div_mul_le_self k (p + p')
    have h3 : k/(p + p')*2 ≤ k/(p + p')*(p + p') := Nat.mul_le_mul_left _ (by omega)
    omega

/-- **Lengths of the boundary rows, from above.** -/
theorem bdry_len (p p' : E → ℕ) (hp : ∀ e, 1 ≤ p e ∧ p e ≤ A) (hp' : ∀ e, 1 ≤ p' e ∧ p' e ≤ A) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) (η0 : ∀ j, 0 ≤ η j)
    (g g' : E → ℕ) {h₀ h₁ : ℕ} (hg : ∀ e, (h₀ ≤ g e ∧ g e ≤ h₁) ∧ h₀ ≤ g' e ∧ g' e ≤ h₁) {y ϑ ι : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hι : 0 ≤ ι)
    (h : ∀ j < m, Rch U A j h₀ h₁ → (η j ≤ y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) ∧ 1/(Q j : ℝ) ≤ ι) :
    ∑ j ∈ range m, ∑ e, be1 U Q η (p e) (p' e) j (g e) (g' e) ≤ y * (1 + 6*ϑ) * ∑ e, (1/((p e : ℝ) + p' e) + ι) := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e _ => ?_
  have h0 := hp e; have h0' := hp' e
  have h1 := scales_len h0.1 h0'.1 hU hQ0 hQ η0 hy hϑ hι (fun j hj hr => h j hj (hr.rch h0 h0' (hg e).1)) (fun j => Ico 1 (2*(2^j*U)))
  have h2 := scales_len h0.1 h0'.1 hU hQ0 hQ η0 hy hϑ hι (fun j hj hr => h j hj (hr.rch h0 h0' (hg e).2)) (fun j => Ico 1 (2*(2^j*U)))
  have e1 : ∑ j ∈ range m, be1 U Q η (p e) (p' e) j (g e) (g' e) = (∑ j ∈ range m, η j * lenW (p e) (p' e) (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) (g e) +
      ∑ j ∈ range m, η j * lenW (p e) (p' e) (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) (g' e)) / 2 := by
    rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun j _ => by unfold be1; ring
  rw [e1]; linarith

/-- **Lengths of the boundary rows, from below.** -/
theorem bdry_len_ge (p p' : E → ℕ) (hp : ∀ e, 1 ≤ p e ∧ p e ≤ A) (hp' : ∀ e, 1 ≤ p' e ∧ p' e ≤ A) (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) (hm : 1 ≤ m) (η0 : ∀ j, 0 ≤ η j)
    (g g' : E → ℕ) {h₀ h₁ : ℕ} (hg : ∀ e, (h₀ ≤ g e ∧ g e ≤ h₁) ∧ h₀ ≤ g' e ∧ g' e ≤ h₁) (h2 : h₁ ≤ 2^m*U) {z ϑ ι : ℝ} (hz : 0 ≤ z) (hϑ : 0 ≤ ϑ) (hι : 2*A*ι ≤ 1)
    (h : ∀ j < m, Rch U A j h₀ h₁ → (z ≤ η j ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) ∧ 1/(Q j : ℝ) ≤ ι ∧ 2*A ≤ Q j ∧ 2*(A*(Q j + 1)) ≤ h₀) :
    z * (1 - 6*ϑ) * ∑ e, (1/((p e : ℝ) + p' e) - ι) ≤ ∑ j ∈ range m, ∑ e, be1 U Q η (p e) (p' e) j (g e) (g' e) := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e _ => ?_
  have h0 := hp e; have h0' := hp' e
  have b3 {k : ℕ} (hk : h₀ ≤ k ∧ k ≤ h₁) : k/(p e + p' e) ≤ 2^(m-1)*U := by
    have := Nat.div_mul_le_self k (p e + p' e)
    have h3 : k/(p e + p' e)*2 ≤ k/(p e + p' e)*(p e + p' e) := Nat.mul_le_mul_left _ (by omega)
    have h4 : 2^m*U = 2*(2^(m-1)*U) := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    omega
  have hι' : ι ≤ 1/((p e:ℝ) + p' e) := by
    have h1 : (0:ℝ) < p e + p' e := by exact_mod_cast (by omega : 0 < p e + p' e)
    have h3 : ((p e:ℝ) + p' e) ≤ 2*A := by exact_mod_cast (by omega : p e + p' e ≤ 2*A)
    rw [le_div_iff₀ h1]
    rcases le_total ι 0 with h4 | h4
    · exact (mul_nonpos_of_nonpos_of_nonneg h4 h1.le).trans zero_le_one
    · linarith [mul_le_mul_of_nonneg_left h3 h4]
  have key {k : ℕ} (hk : h₀ ≤ k ∧ k ≤ h₁) : ∀ j < m, Rel U j (k/(p e + p' e)) → (z ≤ η j ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) ∧ 1/(Q j : ℝ) ≤ ι ∧ p e + p' e ≤ Q j ∧ Q j + 1 ≤ k/(p e + p' e) := fun j hj hr => by
    obtain ⟨h3, h4, h5, h6⟩ := h j hj (hr.rch h0 h0' hk)
    refine ⟨h3, h4, by omega, (Nat.le_div_iff_mul_le (by omega)).2 (le_trans ?_ (h6.trans hk.1))⟩
    calc (Q j + 1)*(p e + p' e) ≤ (Q j + 1)*(A+A) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have t1 := scales_len_ge h0.1 h0'.1 hU hQ hm η0 hz hϑ hι' (b3 (hg e).1) (key (hg e).1)
  have t2 := scales_len_ge h0.1 h0'.1 hU hQ hm η0 hz hϑ hι' (b3 (hg e).2) (key (hg e).2)
  have e1 : ∑ j ∈ range m, be1 U Q η (p e) (p' e) j (g e) (g' e) = (∑ j ∈ range m, η j * lenW (p e) (p' e) (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) (g e) +
      ∑ j ∈ range m, η j * lenW (p e) (p' e) (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) (g' e)) / 2 := by
    rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun j _ => by unfold be1; ring
  rw [e1]; linarith

end LargeTrees.LongChains
