import LargeTrees.LongChains.Boundary.Families
import LargeTrees.LongChains.Ties.LengthLabelColour

/-!
# Classes 3/4: allotments for all families

Families: `none` = main rows, `some none` = reserved labels, `some (some j)` = bundles of the scale `2^j U`. **`bd_cnt`**: a slot is reached by at most `52 A` scales; `loadS_win`: which ones.
`Bun.al`: allotment of a scale = load `+ fl j` wherever the load is positive (`al_sum`). **`budget`**: if all allotments leave room for the pools, there is a colouring (`Pal`) with these allotments; **`budget_tied`**: also with tied lengths (Class 4).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical
/-- Few scales are near a number. -/
theorem scale_cnt0 {U : ℕ} (hU : 0 < U) (m x C : ℕ) : ((range m).filter fun j => 2^j*U ≤ 2*x ∧ x ≤ C*(2^j*U)).card ≤ 2*C := by
  rcases ((range m).filter fun j => 2^j*U ≤ 2*x ∧ x ≤ C*(2^j*U)).eq_empty_or_nonempty with h | h
  · rw [h, card_empty]; exact Nat.zero_le _
  have h0 := (mem_filter.1 (min'_mem _ h)).2.2
  set j₀ := min' _ h
  refine (card_le_card (t := Ico j₀ (j₀+2*C)) fun j hj => ?_).trans (by rw [Nat.card_Ico]; omega)
  have h1 : j₀ ≤ j := min'_le _ _ hj
  have h2 := (mem_filter.1 hj).2.1
  have h3 : 2^(j-j₀)*(2^j₀*U) ≤ 2*C*(2^j₀*U) := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h1, mul_assoc 2 C]; omega
  have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos (Nat.two_pow_pos _) hU)
  have h5 := (Nat.lt_two_pow_self (n := j-j₀)).trans_le h4
  exact mem_Ico.2 ⟨h1, by omega⟩

theorem scale_cnt {U : ℕ} (hU : 0 < U) (m x C : ℕ) : ((range m).filter fun j => (j = 0 ∨ 2^j*U ≤ 2*x) ∧ x ≤ C*(2^j*U)).card ≤ 2*C+1 := by
  refine (card_le_card (t := insert 0 ((range m).filter fun j => 2^j*U ≤ 2*x ∧ x ≤ C*(2^j*U))) fun j hj => ?_).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (scale_cnt0 hU m x C)))
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hj
  rcases h2 with h2 | h2
  · exact mem_insert.2 (.inl h2)
  · exact mem_insert_of_mem (mem_filter.2 ⟨h1, h2, h3⟩)

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] {H U A : ℕ} {Q : ℕ → ℕ} {B : Bun J E} {η : ℕ → ℝ}

theorem wt_ne (hU : 0 < U) {j t : ℕ} (h : wt U j t ≠ 0) : j = 0 ∨ 2^j*U ≤ 2*t := by
  by_contra hc
  push_neg at hc
  exact h (wt_low hU hc.1 (by exact_mod_cast hc.2.le))

theorem labW_win (hU : 0 < U) {a q x j : ℕ} {T : Finset ℕ} (ha : 1 ≤ a ∧ a ≤ A) (hQ : q ≤ 2^j*U) (hT : ∀ t ∈ T, t < 2*(2^j*U)) (h : labW a q T (fun t => wt U j t) x ≠ 0) : (j = 0 ∨ 2^j*U ≤ 2*x) ∧ x < 3*(A*(2^j*U)) := by
  obtain ⟨t, ht, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  have h2 := wt_ne hU (left_ne_zero_of_mul h1)
  have h3 : ((range (a*q)).filter fun c => a*t + c = x).Nonempty := by
    by_contra h4; rw [not_nonempty_iff_eq_empty.1 h4, card_empty, Nat.cast_zero, zero_div, mul_zero] at h1; exact h1 rfl
  obtain ⟨c, hc⟩ := h3
  obtain ⟨hc, e⟩ := mem_filter.1 hc
  have h4 := hT t ht
  have h5 : t ≤ a*t := Nat.le_mul_of_pos_left _ ha.1
  have h6 : a*(t+q) ≤ A*(3*(2^j*U)) := Nat.mul_le_mul ha.2 (by omega)
  rw [mem_range] at hc; rw [mul_add] at h6
  have h7 : A*(3*(2^j*U)) = 3*(A*(2^j*U)) := by ring
  exact ⟨h2.imp_right fun h => by omega, by omega⟩

theorem lenW_win (hU : 0 < U) {a a' q x j : ℕ} {T : Finset ℕ} (ha : 1 ≤ a ∧ a ≤ A) (ha' : 1 ≤ a' ∧ a' ≤ A) (hQ : q ≤ 2^j*U) (hT : ∀ t ∈ T, t < 2*(2^j*U)) (h : lenW a a' q T (fun t => wt U j t) x ≠ 0) : (j = 0 ∨ 2^j*U ≤ x) ∧ x ≤ 6*(A*(2^j*U)) := by
  obtain ⟨t, ht, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  have h2 := wt_ne hU (left_ne_zero_of_mul h1)
  have h3 : ((range (a*q) ×ˢ range (a'*q)).filter fun c => (a+a')*t + (c.1+c.2) = x).Nonempty := by
    by_contra h4; rw [not_nonempty_iff_eq_empty.1 h4, card_empty, Nat.cast_zero, zero_div, mul_zero] at h1; exact h1 rfl
  obtain ⟨c, hc⟩ := h3
  obtain ⟨hc, e⟩ := mem_filter.1 hc
  have h4 := hT t ht
  have h5 : 2*t ≤ (a+a')*t := Nat.mul_le_mul_right _ (by omega)
  have h6 : (a+a')*(t+q) ≤ (A+A)*(3*(2^j*U)) := Nat.mul_le_mul (by omega) (by omega)
  rw [mem_product, mem_range, mem_range] at hc; rw [mul_add, add_mul a a' q] at h6
  have h7 : (A+A)*(3*(2^j*U)) = 6*(A*(2^j*U)) := by ring
  exact ⟨h2.imp_right fun h => by omega, by omega⟩

theorem bl1_win (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) {a j x : ℕ} (ha : 1 ≤ a ∧ a ≤ A) (h : bl1 U Q η H a j x ≠ 0) :
    η j ≠ 0 ∧ (((j = 0 ∨ 2^j*U ≤ 2*x) ∧ x < 3*(A*(2^j*U))) ∨ ((j = 0 ∨ 2^j*U ≤ 2*(H-1-x)) ∧ H-1-x < 3*(A*(2^j*U)))) := by
  unfold bl1 at h
  refine ⟨left_ne_zero_of_mul h, ?_⟩
  by_contra hc
  obtain ⟨c1, c2⟩ := not_or.1 hc
  have h1 : labW a (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) x = 0 := by_contra fun h2 => c1 (labW_win hU ha (hQ j) (fun t ht => (mem_Ico.1 ht).2) h2)
  have h1' : labW a (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) (H-1-x) = 0 := by_contra fun h2 => c2 (labW_win hU ha (hQ j) (fun t ht => (mem_Ico.1 ht).2) h2)
  exact h (by rw [h1, h1', add_zero, zero_div, mul_zero])

omit [DecidableEq J] in
/-- Which deficit is hit. -/
theorem load3_win (ok : B.Ok A) (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) {j : ℕ} {z : Fin 4 × Fin H} (c3 : z.1 = 3) (h : B.load U Q η H j z ≠ 0) :
    ∃ h, (h = H-2-z.2 ∨ h = H-1-z.2 ∨ h = H-z.2) ∧ (j = 0 ∨ 2^j*U ≤ h) ∧ h ≤ 6*(A*(2^j*U)) := by
  unfold Bun.load at h
  rw [if_neg (by rw [c3]; decide), if_neg (by rw [c3]; decide), if_neg (by rw [c3]; decide)] at h
  obtain ⟨e, _, he⟩ := exists_ne_zero_of_sum_ne_zero h
  have hS' (β : Bool) : dfc H (B.σ e) (B.τ e) β z.2 = H-2-z.2 ∨ dfc H (B.σ e) (B.τ e) β z.2 = H-1-z.2 ∨ dfc H (B.σ e) (B.τ e) β z.2 = H-z.2 := by
    have s1 : ∀ σ, shR σ ≤ 1 := fun σ => by unfold shR; split <;> omega
    have := s1 (B.σ e); have := s1 (B.τ e); have := z.2.2
    unfold dfc; split_ifs <;> omega
  unfold be1 at he
  have h2 := right_ne_zero_of_mul he
  by_cases h3 : lenW (B.a (B.l e)) (B.a (B.r e)) (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) (dfc H (B.σ e) (B.τ e) false z.2) = 0
  · have h4 : lenW (B.a (B.l e)) (B.a (B.r e)) (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) (dfc H (B.σ e) (B.τ e) true z.2) ≠ 0 := fun h4 => h2 (by rw [h3, h4, add_zero, zero_div])
    exact ⟨_, hS' true, lenW_win hU (ok.a1 _) (ok.a1 _) (hQ j) (fun t ht => (mem_Ico.1 ht).2) h4⟩
  · exact ⟨_, hS' false, lenW_win hU (ok.a1 _) (ok.a1 _) (hQ j) (fun t ht => (mem_Ico.1 ht).2) h3⟩

omit [DecidableEq J] in
theorem loadL_win (ok : B.Ok A) (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) {j : ℕ} {z : Fin 4 × Fin H} (c3 : z.1 ≠ 3) (h : B.load U Q η H j z ≠ 0) :
    η j ≠ 0 ∧ (((j = 0 ∨ 2^j*U ≤ 2*z.2) ∧ z.2 < 3*(A*(2^j*U))) ∨ ((j = 0 ∨ 2^j*U ≤ 2*(H-1-z.2)) ∧ H-1-z.2 < 3*(A*(2^j*U)))) := by
  unfold Bun.load at h
  split_ifs at h with c0 c1 c2
  · obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h; exact bl1_win hU hQ (ok.a1 i) (right_ne_zero_of_mul hi)
  · obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h; exact bl1_win hU hQ (ok.a1 i) (right_ne_zero_of_mul hi)
  · exact absurd rfl h
  · exact absurd (by have := z.1.2; have h1 := fun h => c0 (Fin.ext h); have h2 := fun h => c1 (Fin.ext h); have h3 := fun h => c2 (Fin.ext h); apply Fin.ext; change z.1.1 = 3; change z.1.1 ≠ 0 at h1; change z.1.1 ≠ 1 at h2; change z.1.1 ≠ 2 at h3; omega) c3

omit [DecidableEq J] in
/-- **A slot is reached by few scales.** -/
theorem bd_cnt (ok : B.Ok A) (hA : 1 ≤ A) (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) (m : ℕ) (z : Fin 4 × Fin H) : ((range m).filter fun j => 0 < B.load U Q η H j z).card ≤ 52*A := by
  let S : Finset ℕ := {z.2.1, H-2-z.2, H-1-z.2, H-z.2}
  have hS : S.card ≤ 4 := card_le_four
  refine (card_le_card (t := S.biUnion fun x => (range m).filter fun j => (j = 0 ∨ 2^j*U ≤ 2*x) ∧ x ≤ 6*A*(2^j*U)) fun j hj => ?_).trans ((card_biUnion_le_card_mul S _ (2*(6*A)+1) fun x _ => scale_cnt hU m x _).trans ?_)
  · obtain ⟨hm, h⟩ := mem_filter.1 hj
    have e6 : 6*A*(2^j*U) = 6*(A*(2^j*U)) := mul_assoc _ _ _
    have put (x : ℕ) (hx : x ∈ S) (h1 : j = 0 ∨ 2^j*U ≤ 2*x) (h2 : x ≤ 6*A*(2^j*U)) : j ∈ S.biUnion fun x => (range m).filter fun j => (j = 0 ∨ 2^j*U ≤ 2*x) ∧ x ≤ 6*A*(2^j*U) := mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hm, h1, h2⟩⟩
    by_cases c3 : z.1 = 3
    · obtain ⟨x, hx, h1, h2⟩ := load3_win ok hU hQ c3 h.ne'
      exact put x (by rcases hx with h | h | h <;> rw [h] <;> simp [S]) (h1.imp_right fun h => by omega) (by omega)
    · rcases (loadL_win ok hU hQ c3 h.ne').2 with h | h
      · exact put z.2 (by simp [S]) h.1 (by omega)
      · exact put (H-1-z.2) (by simp [S]) h.1 (by omega)
  · calc S.card * (2*(6*A)+1) ≤ 4*(2*(6*A)+1) := Nat.mul_le_mul_right _ hS
      _ ≤ 52*A := by omega

/-! ### Rows moved inwards -/
section shift
variable {I σ : ℕ}

omit [DecidableEq J] in
theorem loadS_cases (B : Bun J E) (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (I σ : ℕ) (z : Fin 4 × Fin H) :
    (∀ j, B.loadS U Q η I σ j z = 0) ∨ ∃ z' : Fin 4 × Fin I, z'.1 = z.1 ∧ (if z.1 = 3 then z'.2.1 = z.2.1 else z'.2.1 + σ = z.2.1) ∧ ∀ j, B.loadS U Q η I σ j z = B.load U Q η I j z' := by
  by_cases c : z.1 = 3
  · by_cases h : z.2.1 < I
    · exact .inr ⟨(3, ⟨z.2.1, h⟩), c.symm, by rw [if_pos c], fun j => by unfold Bun.loadS; rw [if_pos c, dif_pos h]⟩
    · exact .inl fun j => by unfold Bun.loadS; rw [if_pos c, dif_neg h]
  · by_cases h : σ ≤ z.2.1 ∧ z.2.1 - σ < I
    · exact .inr ⟨(z.1, ⟨z.2.1-σ, h.2⟩), rfl, by rw [if_neg c]; exact Nat.sub_add_cancel h.1, fun j => by unfold Bun.loadS; rw [if_neg c, dif_pos h]⟩
    · exact .inl fun j => by unfold Bun.loadS; rw [if_neg c, dif_neg h]

omit [DecidableEq J] in
theorem bd_cntS (ok : B.Ok A) (hA : 1 ≤ A) (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) (m : ℕ) (z : Fin 4 × Fin H) : ((range m).filter fun j => 0 < B.loadS U Q η I σ j z).card ≤ 52*A := by
  rcases loadS_cases B U Q η I σ z with h | ⟨z', -, -, h⟩
  · simp only [h, lt_irrefl, filter_False, card_empty]; exact Nat.zero_le _
  · simp only [h]; exact bd_cnt ok hA hU hQ m z'

omit [DecidableEq J] in
/-- **Which scales reach a slot.** -/
theorem loadS_win (ok : B.Ok A) (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) {j : ℕ} {z : Fin 4 × Fin H} (h : B.loadS U Q η I σ j z ≠ 0) :
    if z.1 = 3 then z.2.1 < I ∧ Rch U A j (I-2-z.2) (I-z.2) else η j ≠ 0 ∧ (σ ≤ z.2.1 ∧ z.2.1-σ < I) ∧ (z.2.1-σ < 3*(A*(2^j*U)) ∨ I-1-(z.2.1-σ) < 3*(A*(2^j*U))) := by
  rcases loadS_cases B U Q η I σ z with h0 | ⟨z', e1, e2, h0⟩
  · exact absurd (h0 j) h
  rw [h0] at h
  have hz := z'.2.2
  split_ifs at e2 ⊢ with c
  · obtain ⟨x, hx, h1, h2⟩ := load3_win ok hU hQ (e1.trans c) h
    exact ⟨by omega, by omega, h1.imp_right fun h => by omega⟩
  · obtain ⟨h1, h2⟩ := loadL_win ok hU hQ (fun h3 => c (e1.symm.trans h3)) h
    exact ⟨h1, ⟨by omega, by omega⟩, h2.imp (fun h => by have := h.2; omega) fun h => by have := h.2; omega⟩

omit [DecidableEq J] in
/-- Centres of bundles are admissible labels. -/
theorem bd_val (ok : B.Ok A) (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) (hI : I + 2*σ = H) {j : ℕ} (far : I ≤ 6*(A*(2^j*U)) + 1 → η j = 0) {x : Fin H} (h : B.loadS U Q η I σ j (1, x) ≠ 0) : Val H x := by
  rcases loadS_cases B U Q η I σ (1, x) with h0 | ⟨z', e1, e2, h0⟩
  · exact absurd (h0 j) h
  rw [h0] at h
  rw [if_neg (by show ¬ (1 : Fin 4) = 3; decide)] at e2
  obtain ⟨h1, h2⟩ := loadL_win ok hU hQ (by rw [e1]; show ¬ (1 : Fin 4) = 3; decide) h
  have h3 : ¬ I ≤ 6*(A*(2^j*U)) + 1 := fun h => h1 (far h)
  have hz := z'.2.2
  have hb := Nat.mul_pos (Nat.two_pow_pos j) hU
  have hpos : 0 < z'.2.1 := by
    refine Nat.pos_of_ne_zero fun h0' => ?_
    unfold Bun.load at h
    rw [if_neg (by rw [e1]; show ¬ (1 : Fin 4) = 0; decide), if_pos e1] at h
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h
    refine right_ne_zero_of_mul hi ?_
    have z1 : labW (B.a i) (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) z'.2.1 = 0 := sum_eq_zero fun t ht => by
      have : 1 ≤ B.a i*t := Nat.mul_pos (ok.a1 i).1 (mem_Ico.1 ht).1
      rw [filter_eq_empty_iff.2 fun c _ => by omega, card_empty, Nat.cast_zero, zero_div, mul_zero]
    have z2 : labW (B.a i) (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) (I-1-z'.2.1) = 0 := by_contra fun h4 => by
      have := (labW_win hU (ok.a1 i) (hQ j) (fun t ht => (mem_Ico.1 ht).2) h4).2; omega
    unfold bl1; rw [z1, z2, add_zero, zero_div, mul_zero]
  dsimp only at e2
  unfold Val; omega

omit [DecidableEq J] in
theorem loadS_c2 (B : Bun J E) (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (j : ℕ) (x : Fin H) : B.loadS U Q η I σ j (2, x) = 0 := by
  unfold Bun.loadS
  rw [if_neg (by show ¬ (2 : Fin 4) = 3; decide)]
  split_ifs
  · exact load_c2 _ _ _ _ _ _ _
  · rfl

/-- Allotment of a scale. -/
def Bun.al (B : Bun J E) (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (I σ : ℕ) (fl : ℕ → ℝ) (j : ℕ) (z : Fin 4 × Fin H) : ℝ := if 0 < B.loadS U Q η I σ j z then B.loadS U Q η I σ j z + fl j else 0

variable {fl : ℕ → ℝ}

omit [DecidableEq J] in
theorem al_nn (f0 : ∀ j, 0 ≤ fl j) (j : ℕ) (z : Fin 4 × Fin H) : 0 ≤ B.al U Q η I σ fl j z := by
  unfold Bun.al; split_ifs with h; exacts [add_nonneg h.le (f0 j), le_rfl]

omit [DecidableEq J] in
theorem al_zero {j : ℕ} {z : Fin 4 × Fin H} (h : B.loadS U Q η I σ j z = 0) : B.al U Q η I σ fl j z = 0 := if_neg (by rw [h]; exact lt_irrefl _)

omit [DecidableEq J] in
/-- Allotments of all scales at a slot. -/
theorem al_sum (ok : B.Ok A) (hA : 1 ≤ A) (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) (hη : ∀ j, 0 ≤ η j) (m : ℕ) (z : Fin 4 × Fin H) {f : ℝ} (f0 : 0 ≤ f) (h : ∀ j, B.loadS U Q η I σ j z ≠ 0 → fl j ≤ f) :
    ∑ j ∈ range m, B.al U Q η I σ fl j z ≤ ∑ j ∈ range m, B.loadS U Q η I σ j z + (52*A : ℕ)*f := by
  have h1 : ∀ j ∈ range m, B.al U Q η I σ fl j z ≤ B.loadS U Q η I σ j z + if 0 < B.loadS U Q η I σ j z then f else 0 := fun j _ => by
    unfold Bun.al
    split_ifs with h2
    · exact add_le_add_left (h j h2.ne') _
    · rw [add_zero]; exact B.loadS_nn hη j z
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  have h3 : (((range m).filter fun j => 0 < B.loadS U Q η I σ j z).card : ℝ) ≤ (52*A : ℕ) := by exact_mod_cast bd_cntS ok hA hU hQ m z
  exact add_le_add_left (mul_le_mul_of_nonneg_right h3 f0) _
end shift

/-! ### Allotments -/

variable {m : ℕ}

/-- Allotments: `lb + p₀` for the main rows on `S`, `r₀` for the reserve, `ba j` for the scale `j`. -/
def alo (m : ℕ) (S : Finset (Fin 4 × Fin H)) (lb : Fin 4 × Fin H → ℝ) (ba : ℕ → Fin 4 × Fin H → ℝ) (p₀ : ℝ) (r₀ : Fin H → ℝ) (z : Fin 4 × Fin H) : Option (Option (Fin m)) → ℝ
  | none => if z ∈ S then lb z + p₀ else 0
  | some none => if z.1 = 0 then r₀ z.2 else 0
  | some (some j) => ba j z

/-- Total load. -/
def Lw (m : ℕ) (S : Finset (Fin 4 × Fin H)) (lb : Fin 4 × Fin H → ℝ) (ba : ℕ → Fin 4 × Fin H → ℝ) (z : Fin 4 × Fin H) : ℝ := (if z ∈ S then lb z else 0) + ∑ j ∈ range m, ba j z
/-- Total load of centres. -/
def Lc (m : ℕ) (S : Finset (Fin 4 × Fin H)) (lb : Fin 4 × Fin H → ℝ) (ba : ℕ → Fin 4 × Fin H → ℝ) (x : ℕ) : ℝ := if h : x < H then Lw m S lb ba (1, ⟨x, h⟩) else 0

variable {S : Finset (Fin 4 × Fin H)} {lb : Fin 4 × Fin H → ℝ} {ba : ℕ → Fin 4 × Fin H → ℝ} {p₀ : ℝ} {r₀ : Fin H → ℝ}

theorem alo_sum (p0 : 0 ≤ p₀) (z : Fin 4 × Fin H) : ∑ k, alo m S lb ba p₀ r₀ z k ≤ Lw m S lb ba z + p₀ + if z.1 = 0 then r₀ z.2 else 0 := by
  rw [Fintype.sum_option, Fintype.sum_option]
  have h1 : ∑ j : Fin m, alo m S lb ba p₀ r₀ z (some (some j)) = ∑ j ∈ range m, ba j z := Fin.sum_univ_eq_sum_range (fun j => ba j z) m
  have h2 : alo m S lb ba p₀ r₀ z none ≤ (if z ∈ S then lb z else 0) + p₀ := by
    show (if z ∈ S then lb z + p₀ else 0) ≤ _; split_ifs <;> linarith
  have h3 : alo m S lb ba p₀ r₀ z (some none) = if z.1 = 0 then r₀ z.2 else 0 := rfl
  unfold Lw; rw [h1, h3]; linarith

theorem alo_nn (p0 : 0 ≤ p₀) (r0 : ∀ x, 0 ≤ r₀ x) (lb0 : ∀ z, 0 ≤ lb z) (ba0 : ∀ j z, 0 ≤ ba j z) (z : Fin 4 × Fin H) (k) : 0 ≤ alo m S lb ba p₀ r₀ z k := by
  rcases k with _ | _ | j
  · show 0 ≤ if z ∈ S then lb z + p₀ else 0
    split_ifs; exacts [add_nonneg (lb0 z) p0, le_rfl]
  · show 0 ≤ if z.1 = 0 then r₀ z.2 else 0
    split_ifs; exacts [r0 _, le_rfl]
  · exact ba0 j z

/-- **Budget.** -/
theorem budget_tied {cut : ℕ} {q : ℝ} (hF : Feasible H q) (q0 : ∀ x : Fin H, 0 ≤ uProb q x ∧ 0 ≤ pProb q x ∧ 0 ≤ dProb q x) (small : ∀ x : Fin H, uProb q x + pProb q x ≤ 0.1) (p0 : 0 ≤ p₀) (r0 : ∀ x, 0 ≤ r₀ x) (lb0 : ∀ z, 0 ≤ lb z) (ba0 : ∀ j z, 0 ≤ ba j z)
    (val : ∀ x : Fin H, ¬ Val H x → (1, x) ∉ S ∧ ∀ j < m, ba j (1, x) = 0) (b2 : ∀ (x : Fin H) j, ba j (2, x) = 0)
    (c0 : ∀ x : Fin H, Lw m S lb ba (0, x) + (Lc m S lb ba x + Lc m S lb ba (H-x) + Lc m S lb ba (H-1-x)) + 4*p₀ + r₀ x + (uProb q x + pProb q x) ≤ 1)
    (c1 : ∀ x : Fin H, Lw m S lb ba (1, x) + p₀ ≤ 0.001) (c2 : ∀ x : Fin H, (2, x) ∈ S → lb (2, x) + p₀ ≤ uProb q x)
    (c3 : ∀ d : Fin H, Lw m S lb ba (3, d) + p₀ + (if d.1 ≤ cut then dProb q d else 0) ≤ 1)
    (C : Option (Option (Fin m)) → Prop) (g : Fin H → Option (Fin H)) (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (hc : ∀ d y, g d = some y → cut < d.1)
    (hC : ∀ d y, g d = some y → ∀ k, C k → alo m S lb ba p₀ r₀ (3, d) k = alo m S lb ba p₀ r₀ (0, y) k) :
    (∀ z k, alo m S lb ba p₀ r₀ z k ≤ 1) ∧ ∃ (A : Type) (_ : Fintype A) (P : Tr2 H → Law A) (base : (Tr2 H → A) → Completion.Draw H → Hue) (col : Fin 4 × Fin H → (Tr2 H → A) → Option (Option (Option (Fin m)))), Pal cut q P base col (alo m S lb ba p₀ r₀) ∧
      (∀ d y, g d = some y → ∀ k, C k → ∀ ω, col (0, y) ω = some k ↔ col (3, d) ω = some k) ∧ ∃ tz, Trl col g tz := by
  have an := alo_nn (m := m) (S := S) p0 r0 lb0 ba0
  have as := alo_sum (m := m) (S := S) (lb := lb) (ba := ba) (r₀ := r₀) p0
  let t : ℕ → ℝ := fun x => if h : x < H then (if Val H x then ∑ k, alo m S lb ba p₀ r₀ (1, ⟨x, h⟩) k else 0) else 0
  have L0 : ∀ z, 0 ≤ Lw m S lb ba z := fun z => add_nonneg (by split_ifs; exacts [lb0 z, le_rfl]) (sum_nonneg fun j _ => ba0 j z)
  have t0 (x : ℕ) : 0 ≤ t x := by dsimp only [t]; split_ifs; exacts [sum_nonneg fun k _ => an _ k, le_rfl, le_rfl]
  have s1 (x : Fin H) : ∑ k, alo m S lb ba p₀ r₀ (1, x) k ≤ Lw m S lb ba (1, x) + p₀ := by have := as (1, x); rwa [if_neg (by simp), add_zero] at this
  have tL (x : ℕ) : t x ≤ Lc m S lb ba x + p₀ := by
    dsimp only [t]; unfold Lc
    split_ifs with h1 h2
    · exact s1 _
    · exact add_nonneg (L0 _) p0
    · linarith
  have t1 (x : ℕ) : t x ≤ 0.001 := by
    dsimp only [t]
    split_ifs with h1 h2
    · exact (s1 _).trans (c1 _)
    · norm_num
    · norm_num
  have fr : ∀ z, ∑ k, alo m S lb ba p₀ r₀ z k ≤ freeP cut q t z := fun z => by
    obtain ⟨c, x⟩ := z
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · refine (as _).trans ?_
      show _ ≤ 1 - (uProb q x + pProb q x) - (t x + t (H - x) + t (H - 1 - x))
      rw [if_pos rfl]
      linarith [c0 x, tL x, tL (H-x), tL (H-1-x)]
    · show _ ≤ t x
      dsimp only [t]; rw [dif_pos x.2]
      split_ifs with hv
      · exact le_rfl
      · obtain ⟨h1, h2⟩ := val x hv
        rw [Fintype.sum_option, Fintype.sum_option]
        have e1 : alo m S lb ba p₀ r₀ (1, x) none = 0 := if_neg h1
        have e2 : alo m S lb ba p₀ r₀ (1, x) (some none) = 0 := show (if (1 : Fin 4) = 0 then r₀ x else 0) = 0 from if_neg (by decide)
        have e3 : ∀ j : Fin m, alo m S lb ba p₀ r₀ (1, x) (some (some j)) = 0 := fun j => h2 j j.2
        rw [e1, e2, sum_eq_zero fun j _ => e3 j]; norm_num
    · show _ ≤ uProb q x
      rw [Fintype.sum_option, Fintype.sum_option]
      have e2 : alo m S lb ba p₀ r₀ (2, x) (some none) = 0 := show (if (2 : Fin 4) = 0 then r₀ x else 0) = 0 from if_neg (by decide)
      have e3 : ∀ j : Fin m, alo m S lb ba p₀ r₀ (2, x) (some (some j)) = 0 := fun j => b2 x j
      rw [e2, sum_eq_zero fun j _ => e3 j, add_zero, add_zero]
      show (if (2, x) ∈ S then lb (2, x) + p₀ else 0) ≤ _
      split_ifs with h
      · exact c2 x h
      · exact (q0 x).1
    · refine (as _).trans ?_
      show _ ≤ if x.1 ≤ cut then 1 - dProb q x else 1
      have h1 := c3 x
      rw [if_neg (by simp), add_zero]
      split_ifs at h1 ⊢ <;> linarith
  refine ⟨fun z k => ?_, exists_tied cut hF small t t0 t1 (fun x hx => ?_) _ an fr C g hg hc hC⟩
  · refine (single_le_sum (fun k _ => an z k) (mem_univ k)).trans ((fr z).trans ?_)
    unfold freeP
    have h1 := q0 z.2
    split_ifs
    · linarith [t0 z.2, t0 (H-z.2), t0 (H-1-z.2)]
    · exact (t1 _).trans (by norm_num)
    · linarith [small z.2]
    · linarith
    · exact le_rfl
  · dsimp only [t]; split_ifs <;> rfl

/-- **The colouring without ties** (Class 3). -/
theorem budget {cut : ℕ} {q : ℝ} (hF : Feasible H q) (q0 : ∀ x : Fin H, 0 ≤ uProb q x ∧ 0 ≤ pProb q x ∧ 0 ≤ dProb q x) (small : ∀ x : Fin H, uProb q x + pProb q x ≤ 0.1) (p0 : 0 ≤ p₀) (r0 : ∀ x, 0 ≤ r₀ x) (lb0 : ∀ z, 0 ≤ lb z) (ba0 : ∀ j z, 0 ≤ ba j z)
    (val : ∀ x : Fin H, ¬ Val H x → (1, x) ∉ S ∧ ∀ j < m, ba j (1, x) = 0) (b2 : ∀ (x : Fin H) j, ba j (2, x) = 0)
    (c0 : ∀ x : Fin H, Lw m S lb ba (0, x) + (Lc m S lb ba x + Lc m S lb ba (H-x) + Lc m S lb ba (H-1-x)) + 4*p₀ + r₀ x + (uProb q x + pProb q x) ≤ 1)
    (c1 : ∀ x : Fin H, Lw m S lb ba (1, x) + p₀ ≤ 0.001) (c2 : ∀ x : Fin H, (2, x) ∈ S → lb (2, x) + p₀ ≤ uProb q x)
    (c3 : ∀ d : Fin H, Lw m S lb ba (3, d) + p₀ + (if d.1 ≤ cut then dProb q d else 0) ≤ 1) :
    (∀ z k, alo m S lb ba p₀ r₀ z k ≤ 1) ∧ ∃ (A : Type) (_ : Fintype A) (P : Tr2 H → Law A) (base : (Tr2 H → A) → Completion.Draw H → Hue) (col : Fin 4 × Fin H → (Tr2 H → A) → Option (Option (Option (Fin m)))), Pal cut q P base col (alo m S lb ba p₀ r₀) ∧ ∃ tz, Trl col (fun _ => none) tz := by
  obtain ⟨h1, A, iA, P, base, col, h2, -, h3⟩ := budget_tied hF q0 small p0 r0 lb0 ba0 val b2 c0 c1 c2 c3 (fun _ => False) (fun _ => none) (fun _ _ _ h => by simp at h) (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
  exact ⟨h1, A, iA, P, base, col, h2, h3⟩
end LargeTrees.LongChains
