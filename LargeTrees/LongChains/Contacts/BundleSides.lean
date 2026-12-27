import LargeTrees.LongChains.Boundary.Families
import LargeTrees.LongChains.Shapes.FixedSides

/-!
# Class 4: bundles on fixed sides

`SBun`: a bundle without gadgets whose variables have fixed sides. `SBun.load`: load of a slot by the rows of the scale `2^j U`, inside the interval `[σ, σ+I)`. **`sb_slot`**: the row law has exactly this load.
`pathB`: the path of three packets with slopes 1, 2, 1 and high centre; `ctB`: a single high packet (contact).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Place
open scoped Classical

structure SBun (J E : Type) where
  a : J → ℕ
  sd : J → Bool
  l : E → J
  r : E → J

structure SBun.Ok {J E : Type} (B : SBun J E) (A : ℕ) : Prop where
  a1 : ∀ i, 1 ≤ B.a i ∧ B.a i ≤ A
  ne : ∀ e, B.l e ≠ B.r e
  side : ∀ e, B.sd (B.r e) = !(B.sd (B.l e))
  inj : ∀ e e', e ≠ e' → ¬ ((B.l e = B.l e' ∧ B.r e = B.r e') ∨ (B.l e = B.r e' ∧ B.r e = B.l e'))

/-- Path of three packets: centre `none`, tips `some _`. -/
def pathB : SBun (Option Bool) Bool := ⟨fun i => if i = none then 2 else 1, fun i => decide (i = none), fun _ => none, some⟩
theorem pathB_ok : pathB.Ok 2 where
  a1 i := by unfold pathB; dsimp only; split_ifs <;> norm_num
  ne e := by simp [pathB]
  side e := by simp [pathB]
  inj e e' h := by simp [pathB, h]

/-- Contact. -/
def ctB : SBun Unit Empty := ⟨fun _ => 1, fun _ => true, fun e => e.elim, fun e => e.elim⟩
theorem ctB_ok : ctB.Ok 2 := ⟨fun _ => ⟨le_rfl, one_le_two⟩, fun e => e.elim, fun e => e.elim, fun e => e.elim⟩

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E]

def SBun.toRow (B : SBun J E) : RowD J E Empty := ⟨fun _ => some 0, fun e => some ((B.l e, none), (B.r e, none)), fun s => s.elim⟩

/-- Weights of a variable of slope `a` on the scale `j`. -/
abbrev lbW (U : ℕ) (Q : ℕ → ℕ) (a j x : ℕ) : ℝ := labW a (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) x
abbrev lnW (U : ℕ) (Q : ℕ → ℕ) (a a' j h : ℕ) : ℝ := lenW a a' (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) h

/-- Load of a slot. -/
def SBun.load (B : SBun J E) (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (I σ : ℕ) {H : ℕ} (j : ℕ) (z : Fin 4 × Fin H) : ℝ :=
  if z.1 = 3 then if z.2.1 < I then ∑ e, η j * lnW U Q (B.a (B.l e)) (B.a (B.r e)) j (I-1-z.2) else 0
  else if z.1 = 0 ∧ σ ≤ z.2.1 ∧ z.2.1 - σ < I then ∑ i, η j * lbW U Q (B.a i) j (if B.sd i then I-1-(z.2-σ) else z.2-σ) else 0

variable {B : SBun J E} {U A I σ H : ℕ} {Q : ℕ → ℕ} {η : ℕ → ℝ}

theorem lbW_nn (a j x : ℕ) : 0 ≤ lbW U Q a j x := labW_nn _ _ _ (fun _ => wt_nn _ _ _) _
theorem lnW_nn (a a' j h : ℕ) : 0 ≤ lnW U Q a a' j h := sum_nonneg fun _ _ => mul_nonneg (wt_nn _ _ _) (by positivity)

omit [DecidableEq J] in
theorem SBun.load_nn (hη : ∀ j, 0 ≤ η j) (j : ℕ) (z : Fin 4 × Fin H) : 0 ≤ B.load U Q η I σ j z := by
  unfold SBun.load; split_ifs
  exacts [sum_nonneg fun e _ => mul_nonneg (hη j) (lnW_nn _ _ _ _), le_rfl, sum_nonneg fun i _ => mul_nonneg (hη j) (lbW_nn _ _ _), le_rfl]

omit [DecidableEq J] in
theorem SBun.load_zero {j : ℕ} (h : η j = 0) (z : Fin 4 × Fin H) : B.load U Q η I σ j z = 0 := by unfold SBun.load; simp [h]

omit [DecidableEq J] in
theorem SBun.load_c (c : Fin 4) (hc : c ≠ 3) (hc' : c ≠ 0) (j : ℕ) (x : Fin H) : B.load U Q η I σ j (c, x) = 0 := by unfold SBun.load; rw [if_neg hc, if_neg fun h => hc' h.1]

omit [DecidableEq J] in
theorem SBun.load_lab (j : ℕ) (x : Fin H) : B.load U Q η I σ j (0, x) = if σ ≤ x.1 ∧ x.1 - σ < I then ∑ i, η j * lbW U Q (B.a i) j (if B.sd i then I-1-(x-σ) else x-σ) else 0 := by
  unfold SBun.load; rw [if_neg (show ¬ (0 : Fin 4) = 3 by decide)]; simp only [true_and]

omit [DecidableEq J] in
theorem SBun.load_len (j : ℕ) (d : Fin H) : B.load U Q η I σ j (3, d) = if d.1 < I then ∑ e, η j * lnW U Q (B.a (B.l e)) (B.a (B.r e)) j (I-1-d) else 0 := if_pos rfl

theorem dfc_none (H : ℕ) (β : Bool) (d : ℕ) : dfc H none none β d = H-1-d := by unfold dfc shR; simp

omit [DecidableEq J] in
/-- Reach of a scale. -/
theorem SBun.load_near (ok : B.Ok A) (hQ : ∀ j, Q j ≤ 2^j*U) {j : ℕ} {z : Fin 4 × Fin H} (h : B.load U Q η I σ j z ≠ 0) :
    if z.1 = 3 then z.2.1 < I ∧ I-1-z.2 ≤ 6*(A*(2^j*U)) else z.1 = 0 ∧ (σ ≤ z.2.1 ∧ z.2.1-σ < I) ∧ ∃ i, (if B.sd i then I-1-(z.2.1-σ) else z.2.1-σ) < 3*(A*(2^j*U)) := by
  have f1 (i) : ∀ t ∈ Ico 1 (2*(2^j*U)), B.a i*(t+Q j) ≤ 3*(A*(2^j*U)) := fun t ht => by
    rw [mem_Ico] at ht; have := hQ j
    calc B.a i*(t+Q j) ≤ A*(3*(2^j*U)) := Nat.mul_le_mul (ok.a1 i).2 (by omega)
      _ = _ := by ring
  unfold SBun.load at h
  split_ifs at h with h1 h2 h2
  · rw [if_pos h1]
    refine ⟨h2, ?_⟩
    by_contra h3
    refine h (sum_eq_zero fun e _ => ?_)
    rw [show lnW U Q (B.a (B.l e)) (B.a (B.r e)) j (I-1-z.2) = 0 from lenW_zero (M := 6*(A*(2^j*U))) (fun t ht => by have := f1 (B.l e) t ht; have := f1 (B.r e) t ht; rw [add_mul]; omega) (not_le.1 h3).le, mul_zero]
  · exact absurd rfl h
  · rw [if_neg h1]
    refine ⟨h2.1, h2.2, ?_⟩
    by_contra h3; push_neg at h3
    refine h (sum_eq_zero fun i _ => ?_)
    rw [show lbW U Q (B.a i) j _ = 0 from labW_zero (f1 i) (h3 i), mul_zero]
  · exact absurd rfl h

section law
variable (B) (ok : B.Ok A) (hI0 : 0 < I) (hI : I + 2*σ = H) (h0 : 0 < H) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j)

/-- Law of the rows of a scale. -/
def sbS (j : ℕ) : Law (J → Fin H) :=
  push (fun ω i => shf hI (ω i)) (shp1 hI0 (hQ0 j) (fun i => (ok.a1 i).1) B.sd (T := Ico 1 (2*(2^j*U))) (W := fun t => wt U j t) (fun _ _ => wt_nn _ _ _) (tot_pos hU j))

variable {B}

include ok in
omit [Fintype J] [DecidableEq J] [Fintype E] in
theorem sb_fit (hQ : ∀ j, Q j ≤ 2^j*U) {j : ℕ} : (∀ t ∈ Ico 1 (2*(2^j*U)), ∀ i, B.a i*(t+Q j) ≤ 3*(A*(2^j*U))) ∧ ∀ t ∈ Ico 1 (2*(2^j*U)), ∀ i i', (B.a i + B.a i')*(t+Q j) ≤ 6*(A*(2^j*U)) := by
  have h1 : ∀ t ∈ Ico 1 (2*(2^j*U)), ∀ i, B.a i*(t+Q j) ≤ 3*(A*(2^j*U)) := fun t ht i => by
    rw [mem_Ico] at ht; have := hQ j
    calc B.a i*(t+Q j) ≤ A*(3*(2^j*U)) := Nat.mul_le_mul (ok.a1 i).2 (by omega)
      _ = _ := by ring
  exact ⟨h1, fun t ht i i' => by have := h1 t ht i; have := h1 t ht i'; rw [add_mul]; omega⟩

/-- **The rows of a scale have the load `SBun.load`.** -/
theorem sb_slot (hQ : ∀ j, Q j ≤ 2^j*U) (n : ℕ → ℕ) {j : ℕ} (hH : 6*(A*(2^j*U)) + 1 < I) (z : Fin 4 × Fin H) :
    n j * ∑ r, pr (rowL (St := Empty) (sbS B ok hI0 hI hU hQ0 j) (dumY h0)) (fun ω => (B.toRow.f one_pos r).slot ω = some z) = B.load U Q (eta U n) I σ j z := by
  obtain ⟨f1, f2⟩ := sb_fit ok hQ (j := j)
  have lab (i : J) (x : Fin H) : n j * pr (sbS B ok hI0 hI hU hQ0 j) (fun ω => ω i = x) = if h : σ ≤ x.1 ∧ x.1 - σ < I then eta U n j * lbW U Q (B.a i) j (if B.sd i then I-1-(x-σ) else x-σ) else 0 := by
    unfold sbS
    rw [pr_push]
    by_cases h : σ ≤ x.1 ∧ x.1 - σ < I
    · rw [dif_pos h, show (fun ω : J → Fin I => shf hI (ω i) = x) = fun ω => ω i = ⟨x.1 - σ, h.2⟩ from funext fun ω => propext ((shf_eq hI _ _).trans ⟨fun ⟨_, h⟩ => h, fun h' => ⟨h, h'⟩⟩)]
      rw [shp1_lab hI0 _ _ _ _ _ (fun t ht i => (f1 t ht i).trans (by omega))]
      unfold eta tot; ring
    · rw [dif_neg h, show (fun ω : J → Fin I => shf hI (ω i) = x) = fun _ => False from funext fun ω => propext ⟨fun h' => h ((shf_eq hI _ _).1 h').1, False.elim⟩]
      exact (congrArg _ (sum_eq_zero fun ω _ => (congrArg _ (ch_not not_false)).trans (mul_zero _))).trans (mul_zero _)
  obtain ⟨c, x⟩ := z
  have hc : (∃ c' : Fin 3, c = c'.castSucc) ∨ c = 3 := by fin_cases c; exacts [.inl ⟨0, rfl⟩, .inl ⟨1, rfl⟩, .inl ⟨2, rfl⟩, .inr rfl]
  rcases hc with ⟨c', rfl⟩ | rfl
  · rw [RowD.load_lab, univ_eq_empty (α := Empty), filter_empty, card_empty, Nat.cast_zero, zero_mul, add_zero, mul_sum]
    have e (i : J) : n j * (ch (B.toRow.cla i = some c') * pr (sbS B ok hI0 hI hU hQ0 j) (fun ω => ω i = x)) = ch (0 = c') * if h : σ ≤ x.1 ∧ x.1 - σ < I then eta U n j * lbW U Q (B.a i) j (if B.sd i then I-1-(x-σ) else x-σ) else 0 := by
      rw [← lab i x, mul_left_comm]
      refine congrArg (· * _) ?_
      exact congrArg ch (propext Option.some_inj)
    rw [sum_congr rfl fun i _ => e i]
    by_cases hc0 : c' = 0
    · subst hc0
      show _ = B.load U Q (eta U n) I σ j (0, x)
      rw [SBun.load_lab]
      split_ifs with h
      · exact sum_congr rfl fun i _ => by rw [ch_of rfl, one_mul]
      · exact sum_eq_zero fun i _ => mul_zero _
    · rw [SBun.load_c _ (by fin_cases c' <;> decide) (by revert hc0; fin_cases c' <;> simp)]
      exact sum_eq_zero fun i _ => by rw [ch_not (Ne.symm hc0), zero_mul]
  · rw [RowD.load_len, univ_eq_empty (α := Empty), sum_empty, add_zero, SBun.load_len, mul_sum]
    have e (e : E) : (B.toRow.ed e).elim (0:ℝ) (fun p => pr (sbS B ok hI0 hI hU hQ0 j) fun ω => ln p.1.1 p.2.1 p.1.2 p.2.2 ω = x) = pr (shp1 hI0 (hQ0 j) (fun i => (ok.a1 i).1) B.sd (T := Ico 1 (2*(2^j*U))) (W := fun t => wt U j t) (fun _ _ => wt_nn _ _ _) (tot_pos hU j)) fun ω => ln (B.l e) (B.r e) none none ω = x := by
      show pr (sbS B ok hI0 hI hU hQ0 j) (fun ω => ln (B.l e) (B.r e) none none ω = x) = _
      unfold sbS; rw [pr_push]
      exact congrArg _ (funext fun ω => by rw [ln_shf])
    rw [sum_congr rfl fun i _ => congrArg _ (e i)]
    have e1 (e : E) := shp1_len hI0 (hQ0 j) (fun i => (ok.a1 i).1) B.sd (T := Ico 1 (2*(2^j*U))) (W := fun t => wt U j t) (fun _ _ => wt_nn _ _ _) (tot_pos hU j) (fun t ht i => (f1 t ht i).trans (by omega))
      (fun t ht => (mem_Ico.1 ht).1) (ok.ne e) (fun t ht => (f2 t ht _ _).trans (by omega)) (σ := none) (τ := none) (by simpa using ok.side e) x
    split_ifs with h
    · refine sum_congr rfl fun e _ => ?_
      rw [e1, dfc_none]; unfold eta tot; ring
    · refine sum_eq_zero fun e _ => ?_
      rw [e1, dfc_none, show I-1-x.1 = 0 by omega, lenW_small (ok.a1 _).1 (ok.a1 _).1 (fun t ht => (mem_Ico.1 ht).1) (by norm_num), zero_div, mul_zero]
end law
end LargeTrees.LongChains
