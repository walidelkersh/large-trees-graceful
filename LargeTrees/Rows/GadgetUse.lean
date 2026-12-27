import LargeTrees.Rows.GadgetWeight
import LargeTrees.Rows.PathUse

/-!
# Use of one object by all absorbers together
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m l : ℕ} {u : C → Fin (m+1)}

/-- Objects inside a path. -/
def pobj (u : C → Fin (m+1)) (s : Fin (m+1)) {l : ℕ} (e : Fin l → C) : Finset (Md C m) :=
  univ.image (fun j : Fin l => pc (e j)) ∪ univ.image (fun j : Fin l => ln (dst (lab u s e j) (u (e j)))) ∪
    (univ.filter fun j : Fin l => 1 ≤ j.val).image fun j : Fin l => lb (lab u s e j)

omit [Fintype C] in
theorem card_pobj (s : Fin (m+1)) (e : Fin l → C) : (pobj u s e).card ≤ 3 * l := by
  have h1 := card_union_le (univ.image (fun j : Fin l => (pc (e j) : Md C m)) ∪ univ.image (fun j : Fin l => ln (dst (lab u s e j) (u (e j)))))
    ((univ.filter fun j : Fin l => 1 ≤ j.val).image fun j : Fin l => (lb (lab u s e j) : Md C m))
  have h2 := card_union_le (univ.image (fun j : Fin l => (pc (e j) : Md C m))) (univ.image (fun j : Fin l => ln (dst (lab u s e j) (u (e j)))))
  have h3 := card_image_le (s:=(univ : Finset (Fin l))) (f:=fun j : Fin l => (pc (e j) : Md C m))
  have h4 := card_image_le (s:=(univ : Finset (Fin l))) (f:=fun j : Fin l => (ln (dst (lab u s e j) (u (e j))) : Md C m))
  have h5 := card_image_le (s:=univ.filter fun j : Fin l => 1 ≤ j.val) (f:=fun j : Fin l => (lb (lab u s e j) : Md C m))
  have h6 := card_filter_le (univ : Finset (Fin l)) fun j => 1 ≤ j.val
  rw [card_univ, Fintype.card_fin] at h3 h4 h6
  unfold pobj
  omega

/-- Indicator. -/
def ic (p : Prop) : ℝ := if p then 1 else 0
theorem ic_nonneg (p : Prop) : 0 ≤ ic p := by unfold ic; split <;> norm_num
theorem ic_or (p q : Prop) : ic (p ∨ q) ≤ ic p + ic q := by
  unfold ic; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

omit [Fintype C] in
theorem ic_pobj (v : Md C m) (s : Fin (m+1)) (e : Fin l → C) : ic (v ∈ pobj u s e) ≤
    ∑ j : Fin l, (ic (pc (e j) = v) + ic (ln (dst (lab u s e j) (u (e j))) = v) + ic (1 ≤ j.val ∧ lb (lab u s e j) = v)) := by
  have h0 (j : Fin l) : 0 ≤ ic (pc (e j) = v) + ic (ln (dst (lab u s e j) (u (e j))) = v) + ic (1 ≤ j.val ∧ lb (lab u s e j) = v) :=
    add_nonneg (add_nonneg (ic_nonneg _) (ic_nonneg _)) (ic_nonneg _)
  by_cases h : v ∈ pobj u s e
  · rw [ic, if_pos h]
    have key (j : Fin l) (hj : 1 ≤ ic (pc (e j) = v) + ic (ln (dst (lab u s e j) (u (e j))) = v) + ic (1 ≤ j.val ∧ lb (lab u s e j) = v)) :=
      hj.trans (single_le_sum (fun j _ => h0 j) (mem_univ j))
    rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · obtain ⟨j, _, hj⟩ := mem_image.1 h
        refine key j ?_
        have : ic (pc (e j) = v) = 1 := if_pos hj
        linarith [ic_nonneg (ln (dst (lab u s e j) (u (e j))) = v), ic_nonneg (1 ≤ j.val ∧ lb (lab u s e j) = v)]
      · obtain ⟨j, _, hj⟩ := mem_image.1 h
        refine key j ?_
        have : ic (ln (dst (lab u s e j) (u (e j))) = v) = 1 := if_pos hj
        linarith [ic_nonneg (pc (e j) = v), ic_nonneg (1 ≤ j.val ∧ lb (lab u s e j) = v)]
    · obtain ⟨j, hj, hjv⟩ := mem_image.1 h
      refine key j ?_
      have : ic (1 ≤ j.val ∧ lb (lab u s e j) = v) = 1 := if_pos ⟨(mem_filter.1 hj).2, hjv⟩
      linarith [ic_nonneg (pc (e j) = v), ic_nonneg (ln (dst (lab u s e j) (u (e j))) = v)]
  · rw [ic, if_neg h]
    exact sum_nonneg fun j _ => h0 j

variable {K : ℕ → Fin (m+1) → C → ℝ} {θ : C → ℝ} {G : ℕ → Finset C} {F : Fin (m+1) → ℝ} {M β t₀ : ℝ}

/-- **Use of an object by the insides of paths.** -/
theorem Starts.use_all (h : Starts u K F M β) (hθ : ∀ c, 0 ≤ θ c) (hK : ∀ j x c, 0 ≤ K j x c)
    (hK' : ∀ j x c, K j x c ≤ if c ∈ G j then θ c else 0) (h1 : ∀ k < l, ∑ c ∈ G k, θ c ≤ 1) (ht : ∀ c, θ c ≤ t₀) (ht0 : 0 ≤ t₀)
    (v : Md C m) : ∑ s, F s * ∑ e : Fin l → C, wtp u K s e * ic (v ∈ pobj u s e) ≤ l * (3 * β + M * t₀) := by
  have hF0 : 0 ≤ M := (sum_nonneg fun x _ => h.nn x).trans h.tot
  have hz {Q : Fin (m+1) → (Fin l → C) → Prop} {x : ℝ} (hx : 0 ≤ x) (hQ : ∀ s e, ¬ Q s e) :
      ∑ s, F s * ∑ e : Fin l → C, wtp u K s e * ic (Q s e) ≤ x :=
    (sum_eq_zero fun s _ => by rw [sum_eq_zero fun e _ => by rw [ic, if_neg (hQ s e), mul_zero], mul_zero]).trans_le hx
  have hβ : 0 ≤ β := (sum_nonneg fun x _ => mul_nonneg (h.nn x) (sum_nonneg fun c _ => by
    split; exact hK 0 x c; exact le_rfl)).trans (h.toLab 0)
  have a1 (j : Fin l) : ∑ s, F s * ∑ e : Fin l → C, wtp u K s e * ic (pc (e j) = v) ≤ M * t₀ := by
    rcases v with c' | v
    · refine le_trans (le_of_eq ?_) (h.use_copy hθ hK hK' h1 ht ht0 j.2 c')
      simp only [ic, pc, Sum.inl.injEq]
    · exact hz (by positivity) fun s e => by simp [pc]
  have a2 (j : Fin l) : ∑ s, F s * ∑ e : Fin l → C, wtp u K s e * ic (ln (dst (lab u s e j) (u (e j))) = v) ≤ 2 * β := by
    rcases v with c' | v | v
    · exact hz (by positivity) fun s e => by simp [ln]
    · exact hz (by positivity) fun s e => by simp [ln]
    · refine le_trans (le_of_eq ?_) (h.use_len hθ hK hK' h1 j.2 v)
      simp only [ic, ln, Sum.inr.injEq]
  have a3 (j : Fin l) : ∑ s, F s * ∑ e : Fin l → C, wtp u K s e * ic (1 ≤ j.val ∧ lb (lab u s e j) = v) ≤ β := by
    by_cases hj : 1 ≤ j.val
    · rcases v with c' | v | v
      · exact hz hβ fun s e => by simp [lb]
      · refine le_trans (le_of_eq ?_) (h.use_lab hθ hK hK' h1 hj j.2 v)
        simp only [ic, lb, Sum.inr.injEq, Sum.inl.injEq, hj, true_and]
      · exact hz hβ fun s e => by simp [lb]
    · exact hz hβ fun s e h => hj h.1
  have h2 (s) : ∑ e : Fin l → C, wtp u K s e * ic (v ∈ pobj u s e) ≤ ∑ j : Fin l, (∑ e : Fin l → C, wtp u K s e * ic (pc (e j) = v) +
      ∑ e : Fin l → C, wtp u K s e * ic (ln (dst (lab u s e j) (u (e j))) = v) +
      ∑ e : Fin l → C, wtp u K s e * ic (1 ≤ j.val ∧ lb (lab u s e j) = v)) := by
    refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ic_pobj v s e) (wtp_nonneg hK s e)).trans (le_of_eq ?_)
    simp only [mul_sum, mul_add, sum_add_distrib]
    rw [sum_comm (γ:=Fin l), sum_comm (γ:=Fin l), sum_comm (γ:=Fin l)]
  refine (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h2 s) (h.nn s)).trans ?_
  simp only [mul_sum (s:=(univ : Finset (Fin l)))]
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ (3 * β + M * t₀) fun j _ => ?_).trans (le_of_eq ?_)
  · simp only [mul_add, sum_add_distrib]
    linarith [a1 j, a2 j, a3 j]
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]

section jobs
variable {K₀ K₁ : ℕ → Fin (m+1) → C → ℝ} {ϑ : C → ℝ} {N : ℝ} {W : Finset (Fin (m+1))}

/-- Objects of an absorber. -/
def sob (u : C → Fin (m+1)) (y : Fin (m+1)) (x₀ : Fin (m+1) → Fin (m+1)) (w : C → Fin (m+1) → Fin (m+1)) (x₂ : C → Fin (m+1))
    (x : Cho C m l) : Finset (Md C m) :=
  {pc x.2.1, ln x.1, lb (x₀ x.1), lb (w x.2.1 x.1), lb (x₂ x.2.1)} ∪ (pobj u y x.2.2.1 ∪ pobj u (x₂ x.2.1) x.2.2.2)

omit [Fintype C] in
theorem card_sob (y : Fin (m+1)) (x₀ : Fin (m+1) → Fin (m+1)) (w : C → Fin (m+1) → Fin (m+1)) (x₂ : C → Fin (m+1))
    (x : Cho C m l) : (sob u y x₀ w x₂ x).card ≤ 5 + 6 * l := by
  have h1 := card_union_le ({pc x.2.1, ln x.1, lb (x₀ x.1), lb (w x.2.1 x.1), lb (x₂ x.2.1)} : Finset (Md C m))
    (pobj u y x.2.2.1 ∪ pobj u (x₂ x.2.1) x.2.2.2)
  have h2 := card_union_le (pobj u y x.2.2.1) (pobj u (x₂ x.2.1) x.2.2.2)
  have h3 := card_pobj (u:=u) y x.2.2.1
  have h4 := card_pobj (u:=u) (x₂ x.2.1) x.2.2.2
  have h5 : ({pc x.2.1, ln x.1, lb (x₀ x.1), lb (w x.2.1 x.1), lb (x₂ x.2.1)} : Finset (Md C m)).card ≤ 5 := card_le_five
  unfold sob
  omega

omit [Fintype C] in
theorem ic_sob (y : Fin (m+1)) (x₀ : Fin (m+1) → Fin (m+1)) (w : C → Fin (m+1) → Fin (m+1)) (x₂ : C → Fin (m+1))
    (x : Cho C m l) (v : Md C m) : ic (v ∈ sob u y x₀ w x₂ x) ≤
      (ic (pc x.2.1 = v) + ic (ln x.1 = v) + ic (lb (x₀ x.1) = v) + ic (lb (w x.2.1 x.1) = v) + ic (lb (x₂ x.2.1) = v)) +
        ic (v ∈ pobj u y x.2.2.1) + ic (v ∈ pobj u (x₂ x.2.1) x.2.2.2) := by
  have h : v ∈ sob u y x₀ w x₂ x → ((((pc x.2.1 = v ∨ ln x.1 = v) ∨ lb (x₀ x.1) = v) ∨ lb (w x.2.1 x.1) = v) ∨ lb (x₂ x.2.1) = v) ∨
      v ∈ pobj u y x.2.2.1 ∨ v ∈ pobj u (x₂ x.2.1) x.2.2.2 := by
    intro h
    rcases mem_union.1 h with h | h
    · simp only [mem_insert, mem_singleton] at h
      rcases h with h | h | h | h | h <;> simp [h]
    · exact .inr (mem_union.1 h)
  have h1 : ic (v ∈ sob u y x₀ w x₂ x) ≤ ic ((((((pc x.2.1 = v ∨ ln x.1 = v) ∨ lb (x₀ x.1) = v) ∨ lb (w x.2.1 x.1) = v) ∨ lb (x₂ x.2.1) = v)) ∨
      v ∈ pobj u y x.2.2.1 ∨ v ∈ pobj u (x₂ x.2.1) x.2.2.2) := by
    unfold ic
    by_cases h2 : v ∈ sob u y x₀ w x₂ x
    · rw [if_pos h2, if_pos (h h2)]
    · rw [if_neg h2]; split <;> norm_num
  linarith [ic_or (((((pc x.2.1 = v ∨ ln x.1 = v) ∨ lb (x₀ x.1) = v) ∨ lb (w x.2.1 x.1) = v) ∨ lb (x₂ x.2.1) = v))
    (v ∈ pobj u y x.2.2.1 ∨ v ∈ pobj u (x₂ x.2.1) x.2.2.2), ic_or (v ∈ pobj u y x.2.2.1) (v ∈ pobj u (x₂ x.2.1) x.2.2.2),
    ic_or (((pc x.2.1 = v ∨ ln x.1 = v) ∨ lb (x₀ x.1) = v) ∨ lb (w x.2.1 x.1) = v) (lb (x₂ x.2.1) = v),
    ic_or ((pc x.2.1 = v ∨ ln x.1 = v) ∨ lb (x₀ x.1) = v) (lb (w x.2.1 x.1) = v),
    ic_or (pc x.2.1 = v ∨ ln x.1 = v) (lb (x₀ x.1) = v), ic_or (pc x.2.1 = v) (ln x.1 = v)]

theorem sum_ic_inj {A : Type} {f : Fin (m+1) → A} (hf : Set.InjOn f W) (v : A) : ∑ d ∈ W, ic (f d = v) ≤ 1 := by
  unfold ic
  by_cases h : ∃ d ∈ W, f d = v
  · obtain ⟨d, hd, rfl⟩ := h
    rw [sum_eq_single d (fun d' hd' hne => if_neg fun h2 => hne (hf hd' hd h2)) (fun h2 => absurd hd h2)]
    split <;> norm_num
  · rw [sum_eq_zero fun d hd => if_neg fun h2 => h ⟨d, hd, h2⟩]; norm_num

end jobs

end LargeTrees.Rows
