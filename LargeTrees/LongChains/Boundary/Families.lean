import LargeTrees.LongChains.Boundary.Loads
import LargeTrees.LongChains.Colouring.RowFamilies
import LargeTrees.LongChains.Shapes.LinearRows

/-!
# Classes 3/4: the boundary rows as families

`Bun`: a bundle, i.e. a shape with slopes, sides, gadget centres and edges. `Bun.load`: load of a slot by `n j` rows of the scale `b = 2^j U` with base weights `wt U j`, in an interval of `I` labels.
`Bun.loadS`: the same rows moved inwards by `σ`, in the interval of `H = I + 2σ` labels; the shortest deficits `≤ 2σ` stay free. **`bd_slot`**: the row law has exactly this load.
**`bdFam`**: these rows form a family for `place_fams`, as soon as the load is at most the allotment where it is positive.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- A bundle. -/
structure Bun (J E : Type) where
  a : J → ℕ
  sd : J → Bool
  ce : J → Prop
  l : E → J
  r : E → J
  σ : E → Option Bool
  τ : E → Option Bool

structure Bun.Ok {J E : Type} (B : Bun J E) (A : ℕ) : Prop where
  a1 : ∀ i, 1 ≤ B.a i ∧ B.a i ≤ A
  ne : ∀ e, B.l e ≠ B.r e
  side : ∀ e, (B.sd (B.r e) ^^ decide (B.τ e ≠ none)) = !(B.sd (B.l e) ^^ decide (B.σ e ≠ none))
  inj : ∀ e e', e ≠ e' → ¬ ((B.l e = B.l e' ∧ B.r e = B.r e') ∨ (B.l e = B.r e' ∧ B.r e = B.l e'))

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E]

def Bun.toRow (B : Bun J E) : RowD J E Empty := ⟨fun i => some (if B.ce i then 1 else 0), fun e => some ((B.l e, B.σ e), (B.r e, B.τ e)), fun s => s.elim⟩

/-- Load of a slot on the scale `j`. -/
def Bun.load (B : Bun J E) (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (H j : ℕ) (z : Fin 4 × Fin H) : ℝ :=
  if z.1 = 0 then ∑ i, ch (¬ B.ce i) * bl1 U Q η H (B.a i) j z.2 else if z.1 = 1 then ∑ i, ch (B.ce i) * bl1 U Q η H (B.a i) j z.2 else if z.1 = 2 then 0 else
    ∑ e, be1 U Q η (B.a (B.l e)) (B.a (B.r e)) j (dfc H (B.σ e) (B.τ e) false z.2) (dfc H (B.σ e) (B.τ e) true z.2)

section
variable (B : Bun J E) (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (H j : ℕ) (x : Fin H)
omit [DecidableEq J] in
theorem load_c0 : B.load U Q η H j (0, x) = ∑ i, ch (¬ B.ce i) * bl1 U Q η H (B.a i) j x := if_pos rfl
omit [DecidableEq J] in
theorem load_c1 : B.load U Q η H j (1, x) = ∑ i, ch (B.ce i) * bl1 U Q η H (B.a i) j x := by unfold Bun.load; rw [if_neg (by simp), if_pos rfl]
omit [DecidableEq J] in
theorem load_c2 : B.load U Q η H j (2, x) = 0 := by unfold Bun.load; rw [if_neg (by simp), if_neg (by simp), if_pos rfl]
omit [DecidableEq J] in
theorem load_c3 : B.load U Q η H j (3, x) = ∑ e, be1 U Q η (B.a (B.l e)) (B.a (B.r e)) j (dfc H (B.σ e) (B.τ e) false x) (dfc H (B.σ e) (B.τ e) true x) := by
  unfold Bun.load; rw [if_neg (by simp), if_neg (by simp), if_neg (by simp)]
end

omit [DecidableEq J] in
theorem Bun.load_nn (B : Bun J E) {U : ℕ} {Q : ℕ → ℕ} {η : ℕ → ℝ} {H : ℕ} (hη : ∀ j, 0 ≤ η j) (j : ℕ) (z : Fin 4 × Fin H) : 0 ≤ B.load U Q η H j z := by
  unfold Bun.load
  split_ifs
  · exact sum_nonneg fun i _ => mul_nonneg (ch_nn _) (bl1_nn hη _ _ _ _)
  · exact sum_nonneg fun i _ => mul_nonneg (ch_nn _) (bl1_nn hη _ _ _ _)
  · exact le_rfl
  · refine sum_nonneg fun e _ => mul_nonneg (hη _) (div_nonneg (add_nonneg ?_ ?_) zero_le_two) <;> exact sum_nonneg fun t _ => mul_nonneg (wt_nn _ _ _) (by positivity)

/-- The load of the rows moved inwards by `σ`. -/
def Bun.loadS (B : Bun J E) (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (I σ : ℕ) {H : ℕ} (j : ℕ) (z : Fin 4 × Fin H) : ℝ :=
  if z.1 = 3 then (if h : z.2.1 < I then B.load U Q η I j (3, ⟨z.2.1, h⟩) else 0) else if h : σ ≤ z.2.1 ∧ z.2.1 - σ < I then B.load U Q η I j (z.1, ⟨z.2.1 - σ, h.2⟩) else 0

omit [DecidableEq J] in
theorem Bun.loadS_nn (B : Bun J E) {U : ℕ} {Q : ℕ → ℕ} {η : ℕ → ℝ} {I σ H : ℕ} (hη : ∀ j, 0 ≤ η j) (j : ℕ) (z : Fin 4 × Fin H) : 0 ≤ B.loadS U Q η I σ j z := by
  unfold Bun.loadS; split_ifs; exacts [B.load_nn hη _ _, le_rfl, B.load_nn hη _ _, le_rfl]

/-! ### Total weight of a scale -/

def tot (U j : ℕ) : ℝ := ∑ t ∈ Ico 1 (2*(2^j*U)), wt U j t

theorem tot_ge {U : ℕ} (hU : 0 < U) (j : ℕ) : ((2^j*U : ℕ) : ℝ)/4 ≤ tot U j := by
  unfold tot
  have hw : ∀ t ∈ Ico (2^j*U) (2^j*U+(2^j*U+1)/2), wt U j t = hat ((2^j*U : ℕ) : ℝ) t := fun t ht => wt_hat hU (.inl (by
    have h1 : U ≤ 2^j*U := Nat.le_mul_of_pos_left U (Nat.two_pow_pos j)
    exact_mod_cast h1.trans (mem_Ico.1 ht).1))
  obtain ⟨b, hb⟩ : ∃ b, b = 2^j*U := ⟨_, rfl⟩
  rw [← hb] at hw ⊢
  have b0 : 0 < b := by rw [hb]; exact Nat.mul_pos (pow_pos two_pos _) hU
  have b0' : (0:ℝ) < b := by exact_mod_cast b0
  have h1 : Ico b (b+(b+1)/2) ⊆ Ico 1 (2*b) := fun t ht => by rw [mem_Ico] at ht ⊢; omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h1 fun t _ _ => wt_nn _ _ _)
  have h2 : ∀ t ∈ Ico b (b+(b+1)/2), (1/2 : ℝ) ≤ wt U j t := fun t ht => by
    rw [hw t ht]
    rw [mem_Ico] at ht
    rw [hat_down b0' (by exact_mod_cast ht.1) (by exact_mod_cast (by omega : t ≤ 2*b)), le_div_iff₀ b0']
    have : (2*t : ℝ) ≤ 3*b := by exact_mod_cast (by omega : 2*t ≤ 3*b)
    linarith
  refine le_trans ?_ (card_nsmul_le_sum _ _ _ h2)
  rw [Nat.card_Ico, nsmul_eq_mul]
  have : (b:ℝ) ≤ 2*((b + (b+1)/2 - b : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ 2*(b + (b+1)/2 - b))
  linarith

theorem tot_pos {U : ℕ} (hU : 0 < U) (j : ℕ) : 0 < tot U j :=
  lt_of_lt_of_le (div_pos (Nat.cast_pos.2 (Nat.mul_pos (pow_pos two_pos _) hU)) four_pos) (tot_ge hU j)

theorem tot_le {U : ℕ} (hU : 0 < U) (j : ℕ) : tot U j ≤ 2*((2^j*U : ℕ) : ℝ) := by
  refine (sum_le_card_nsmul _ _ 1 fun t _ => wt_le hU j _).trans ?_
  rw [Nat.card_Ico, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.sub_le _ _

/-- Rows per unit of weight. -/
def eta (U : ℕ) (n : ℕ → ℕ) (j : ℕ) : ℝ := n j / tot U j

theorem eta_nn {U : ℕ} (hU : 0 < U) (n : ℕ → ℕ) (j : ℕ) : 0 ≤ eta U n j := div_nonneg (Nat.cast_nonneg _) (tot_pos hU j).le

/-! ### Moving inwards -/
section shift
variable {I σ H : ℕ}

def shf (hI : I + 2*σ = H) (x : Fin I) : Fin H := ⟨x + σ, by omega⟩

theorem shf_inj (hI : I + 2*σ = H) : Function.Injective (shf hI) := fun x y h => Fin.ext (by have := congrArg Fin.val h; simp only [shf] at this; omega)

theorem vl_shf (hI : I + 2*σ = H) (τ : Option Bool) (x : Fin I) : vl H τ (shf hI x : ℕ) = vl I τ x + σ := by
  subst hI; rcases τ with _ | _ | _ <;> simp [vl, shf] <;> ring

omit [Fintype J] [DecidableEq J] in
theorem ln_shf (hI : I + 2*σ = H) (i j : J) (τ τ' : Option Bool) (ω : J → Fin I) : ln i j τ τ' (fun k => shf hI (ω k)) = ln i j τ τ' ω := by
  unfold ln; rw [vl_shf, vl_shf]; congr 1; ring

theorem shf_eq (hI : I + 2*σ = H) (x : Fin I) (z : Fin H) : shf hI x = z ↔ ∃ h : σ ≤ z.1 ∧ z.1 - σ < I, x = ⟨z.1 - σ, h.2⟩ := by
  constructor
  · rintro rfl
    have := x.2
    exact ⟨by simp only [shf]; omega, Fin.ext (by simp only [shf]; omega)⟩
  · rintro ⟨h, rfl⟩; exact Fin.ext (by simp only [shf]; omega)
end shift

theorem lenW_small {a a' Q x : ℕ} {T : Finset ℕ} {W : ℕ → ℝ} (ha : 1 ≤ a) (ha' : 1 ≤ a') (h : ∀ t ∈ T, 1 ≤ t) (hx : x < 2) : lenW a a' Q T W x = 0 := by
  refine sum_eq_zero fun t ht => ?_
  rw [filter_eq_empty_iff.2 fun c _ => ?_, card_empty, Nat.cast_zero, zero_div, mul_zero]
  have h1 : a + a' ≤ (a+a')*t := Nat.le_mul_of_pos_right _ (h t ht)
  omega

/-! ### The law -/
section law
variable {I σ H U A : ℕ} {Q : ℕ → ℕ} (B : Bun J E) (ok : B.Ok A) (hI0 : 0 < I) (hI : I + 2*σ = H) (h0 : 0 < H) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j)

def bdC (j : ℕ) : Law (J → Fin I) :=
  shp hI0 (hQ0 j) (fun i => (ok.a1 i).1) B.sd (T := Ico 1 (2*(2^j*U))) (W := fun t => wt U j t) (fun _ _ => wt_nn _ _ _) (tot_pos hU j)

/-- The row law, moved inwards. -/
def bdS (j : ℕ) : Law (J → Fin H) := push (fun ω i => shf hI (ω i)) (bdC B ok hI0 hU hQ0 j)

/-- Unused law of the (absent) strings. -/
def dumY : Law (SV 0 1 → Fin H) := product fun _ => Place.unif H h0

variable {B}

include ok in
omit [Fintype J] [DecidableEq J] [Fintype E] in
theorem bd_fit (hQ : ∀ j, Q j ≤ 2^j*U) {j : ℕ} : (∀ t ∈ Ico 1 (2*(2^j*U)), ∀ i, B.a i*(t+Q j) ≤ 3*(A*(2^j*U))) ∧ ∀ t ∈ Ico 1 (2*(2^j*U)), ∀ i i', (B.a i + B.a i')*(t+Q j) ≤ 6*(A*(2^j*U)) := by
  have hj := hQ j
  have h1 : ∀ t ∈ Ico 1 (2*(2^j*U)), ∀ i, B.a i*(t+Q j) ≤ 3*(A*(2^j*U)) := fun t ht i => by
    rw [mem_Ico] at ht
    calc B.a i*(t+Q j) ≤ A*(3*(2^j*U)) := Nat.mul_le_mul (ok.a1 i).2 (by omega)
      _ = _ := by ring
  exact ⟨h1, fun t ht i i' => by have := h1 t ht i; have := h1 t ht i'; rw [add_mul]; omega⟩

/-- **The rows of a scale have the load `Bun.loadS`.** -/
theorem bd_slot (hQ : ∀ j, Q j ≤ 2^j*U) (n : ℕ → ℕ) {j : ℕ} (hH : 6*(A*(2^j*U)) + 1 < I) (z : Fin 4 × Fin H) :
    n j * ∑ r, pr (rowL (St := Empty) (bdS B ok hI0 hI hU hQ0 j) (dumY h0)) (fun ω => (B.toRow.f one_pos r).slot ω = some z) = B.loadS U Q (eta U n) I σ j z := by
  obtain ⟨f1, f2⟩ := bd_fit ok hQ (j := j)
  have lab (i : J) (x : Fin H) : n j * pr (bdS B ok hI0 hI hU hQ0 j) (fun ω => ω i = x) = if h : σ ≤ x.1 ∧ x.1 - σ < I then bl1 U Q (eta U n) I (B.a i) j (x.1 - σ) else 0 := by
    unfold bdS
    rw [pr_push]
    split_ifs with h
    · rw [show (fun ω : J → Fin I => shf hI (ω i) = x) = fun ω => ω i = ⟨x.1 - σ, h.2⟩ from funext fun ω => propext ((shf_eq hI _ _).trans ⟨fun ⟨_, h⟩ => h, fun h' => ⟨h, h'⟩⟩)]
      unfold bdC
      rw [shp_lab hI0 _ _ _ _ _ (fun t ht i => (f1 t ht i).trans (by omega))]
      unfold bl1 eta tot; ring
    · rw [show (fun ω : J → Fin I => shf hI (ω i) = x) = fun _ => False from funext fun ω => propext ⟨fun h' => h ((shf_eq hI _ _).1 h').1, False.elim⟩]
      exact (congrArg _ (sum_eq_zero fun ω _ => (congrArg _ (ch_not not_false)).trans (mul_zero _))).trans (mul_zero _)
  obtain ⟨c, x⟩ := z
  have hc : (∃ c' : Fin 3, c = c'.castSucc) ∨ c = 3 := by fin_cases c; exacts [.inl ⟨0, rfl⟩, .inl ⟨1, rfl⟩, .inl ⟨2, rfl⟩, .inr rfl]
  rcases hc with ⟨c', rfl⟩ | rfl
  · rw [RowD.load_lab, univ_eq_empty (α := Empty), filter_empty, card_empty, Nat.cast_zero, zero_mul, add_zero, mul_sum]
    have e (i : J) : n j * (ch (B.toRow.cla i = some c') * pr (bdS B ok hI0 hI hU hQ0 j) (fun ω => ω i = x)) = ch ((if B.ce i then 1 else 0) = c') * if h : σ ≤ x.1 ∧ x.1 - σ < I then bl1 U Q (eta U n) I (B.a i) j (x.1 - σ) else 0 := by
      rw [← lab i x, mul_left_comm]
      refine congrArg (· * _) ?_
      exact congrArg ch (propext Option.some_inj)
    rw [sum_congr rfl fun i _ => e i]
    unfold Bun.loadS
    rw [if_neg (by show ¬ c'.castSucc = 3; fin_cases c' <;> decide)]
    split_ifs with h
    swap
    · exact sum_eq_zero fun i _ => mul_zero _
    obtain rfl | rfl | rfl : c' = 0 ∨ c' = 1 ∨ c' = 2 := by fin_cases c' <;> simp
    · show _ = B.load U Q (eta U n) I j (0, _)
      rw [load_c0]
      refine sum_congr rfl fun i _ => congrArg (· * _) (congrArg ch (propext ?_))
      by_cases h : B.ce i <;> simp [h]
    · show _ = B.load U Q (eta U n) I j (1, _)
      rw [load_c1]
      refine sum_congr rfl fun i _ => congrArg (· * _) (congrArg ch (propext ?_))
      by_cases h : B.ce i <;> simp [h]
    · show _ = B.load U Q (eta U n) I j (2, _)
      rw [load_c2]
      refine sum_eq_zero fun i _ => ?_
      rw [ch_not (by split_ifs <;> decide), zero_mul]
  · rw [RowD.load_len, univ_eq_empty (α := Empty), sum_empty, add_zero, mul_sum]
    unfold Bun.loadS
    rw [if_pos rfl]
    have key (e : E) : n j * (B.toRow.ed e).elim 0 (fun p => pr (bdS B ok hI0 hI hU hQ0 j) fun ω => ln p.1.1 p.2.1 p.1.2 p.2.2 ω = x) = n j * pr (bdC B ok hI0 hU hQ0 j) (fun ω => ln (B.l e) (B.r e) (B.σ e) (B.τ e) ω = x) := by
      show n j * pr (bdS B ok hI0 hI hU hQ0 j) (fun ω => ln (B.l e) (B.r e) (B.σ e) (B.τ e) ω = x) = _
      unfold bdS
      rw [pr_push]
      simp only [ln_shf]
    rw [sum_congr rfl fun e _ => key e]
    have val (e : E) : n j * pr (bdC B ok hI0 hU hQ0 j) (fun ω => ln (B.l e) (B.r e) (B.σ e) (B.τ e) ω = x) = be1 U Q (eta U n) (B.a (B.l e)) (B.a (B.r e)) j (dfc I (B.σ e) (B.τ e) false x) (dfc I (B.σ e) (B.τ e) true x) := by
      unfold bdC
      rw [shp_len hI0 _ _ _ _ _ (fun t ht i => (f1 t ht i).trans (by omega)) (fun t ht => (mem_Ico.1 ht).1) (ok.ne e) (fun t ht => (f2 t ht _ _).trans (by omega)) (ok.side e)]
      unfold be1 eta tot; ring
    rw [sum_congr rfl fun e _ => val e]
    split_ifs with h
    · rw [load_c3]
    · refine sum_eq_zero fun e _ => ?_
      have s1 : ∀ σ, shR σ ≤ 1 := fun σ => by unfold shR; split <;> omega
      have := s1 (B.σ e); have := s1 (B.τ e)
      have hx : ¬ x.1 < I := h
      have d2 : ∀ β, dfc I (B.σ e) (B.τ e) β x < 2 := fun β => by unfold dfc; split_ifs <;> omega
      unfold be1
      rw [lenW_small (ok.a1 _).1 (ok.a1 _).1 (fun t ht => (mem_Ico.1 ht).1) (d2 _), lenW_small (ok.a1 _).1 (ok.a1 _).1 (fun t ht => (mem_Ico.1 ht).1) (d2 _), add_zero, zero_div, mul_zero]
theorem labW_zero {a Q M x : ℕ} {T : Finset ℕ} {W : ℕ → ℝ} (h : ∀ t ∈ T, a*(t+Q) ≤ M) (hx : M ≤ x) : labW a Q T W x = 0 := by
  refine sum_eq_zero fun t ht => ?_
  rw [filter_eq_empty_iff.2 fun c hc => ?_, card_empty, Nat.cast_zero, zero_div, mul_zero]
  have := h t ht; rw [mem_range] at hc; rw [mul_add] at this; omega

theorem lenW_zero {a a' Q M x : ℕ} {T : Finset ℕ} {W : ℕ → ℝ} (h : ∀ t ∈ T, (a+a')*(t+Q) ≤ M) (hx : M ≤ x) : lenW a a' Q T W x = 0 := by
  refine sum_eq_zero fun t ht => ?_
  rw [filter_eq_empty_iff.2 fun c hc => ?_, card_empty, Nat.cast_zero, zero_div, mul_zero]
  have := h t ht; rw [mem_product, mem_range, mem_range] at hc; rw [mul_add, add_mul a a' Q] at this; omega

include ok in
omit [DecidableEq J] in
/-- Loaded slots are near the ends. -/
theorem load_near (hQ : ∀ j, Q j ≤ 2^j*U) (η : ℕ → ℝ) {j : ℕ} {z : Fin 4 × Fin I} (h : B.load U Q η I j z ≠ 0) :
    if z.1 = 3 then I - 1 - z.2 ≤ 6*(A*(2^j*U)) else z.1 ≠ 2 ∧ (z.2.1 < 3*(A*(2^j*U)) ∨ I-1-z.2 < 3*(A*(2^j*U))) := by
  obtain ⟨f1, f2⟩ := bd_fit ok hQ (j := j)
  by_contra hc
  apply h
  have lab (hh : ¬ (z.2.1 < 3*(A*(2^j*U)) ∨ I-1-z.2 < 3*(A*(2^j*U)))) (i : J) : bl1 U Q η I (B.a i) j z.2 = 0 := by
    unfold bl1
    rw [labW_zero (fun t ht => f1 t ht i) (by omega), labW_zero (fun t ht => f1 t ht i) (by omega), add_zero, zero_div, mul_zero]
  unfold Bun.load
  by_cases c3 : z.1 = 3
  · rw [if_pos c3] at hc
    rw [if_neg (by rw [c3]; decide), if_neg (by rw [c3]; decide), if_neg (by rw [c3]; decide)]
    refine sum_eq_zero fun e _ => ?_
    have s1 : ∀ σ, shR σ ≤ 1 := fun σ => by unfold shR; split <;> omega
    have := s1 (B.σ e); have := s1 (B.τ e)
    have hd : ∀ β, 6*(A*(2^j*U)) ≤ dfc I (B.σ e) (B.τ e) β z.2 := fun β => by unfold dfc; split_ifs <;> omega
    unfold be1
    rw [lenW_zero (fun t ht => f2 t ht _ _) (hd _), lenW_zero (fun t ht => f2 t ht _ _) (hd _), add_zero, zero_div, mul_zero]
  · rw [if_neg c3] at hc
    split_ifs with c0 c1 c2
    · exact sum_eq_zero fun i _ => by rw [lab (fun hh => hc ⟨by rw [c0]; decide, hh⟩), mul_zero]
    · exact sum_eq_zero fun i _ => by rw [lab (fun hh => hc ⟨by rw [c1]; decide, hh⟩), mul_zero]
    · rfl
    · exact absurd (by have := z.1.2; have h1 := fun h => c0 (Fin.ext h); have h2 := fun h => c1 (Fin.ext h); have h3 := fun h => c2 (Fin.ext h); apply Fin.ext; change z.1.1 = 3; change z.1.1 ≠ 0 at h1; change z.1.1 ≠ 1 at h2; change z.1.1 ≠ 2 at h3; omega) c3

omit [DecidableEq J] in
include ok in
theorem loadS_near (hI : I + 2*σ = H) (hQ : ∀ j, Q j ≤ 2^j*U) (η : ℕ → ℝ) {j : ℕ} {z : Fin 4 × Fin H} (h : B.loadS U Q η I σ j z ≠ 0) : z.2.1 < 6*(A*(2^j*U)) + 2*σ + 1 ∨ H-1-z.2 < 6*(A*(2^j*U)) + 2*σ + 1 := by
  unfold Bun.loadS at h
  split_ifs at h with h1 h2 h2
  · have h3 := load_near ok hQ η h
    rw [if_pos rfl] at h3; dsimp only at h3; omega
  · exact absurd rfl h
  · have h3 := load_near ok hQ η h
    rw [if_neg h1] at h3; have := h3.2; dsimp only at this; omega
  · exact absurd rfl h

theorem card_near (M : ℕ) : ((univ : Finset (Fin 4 × Fin H)).filter fun z => z.2.1 < M ∨ H - 1 - z.2 < M).card ≤ 8*M := by
  have h1 : ((univ : Finset (Fin H)).filter fun x : Fin H => x.1 < M ∨ H - 1 - x < M).card ≤ 2*M := by
    rw [← card_map Fin.valEmbedding]
    refine (card_le_card (t := range M ∪ Ico (H-M) H) fun x hx => ?_).trans ((card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]; omega))
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    have := (mem_filter.1 hy).2; have := y.2
    simp only [Fin.valEmbedding_apply, mem_union, mem_range, mem_Ico]; omega
  refine (card_le_card (t := (univ : Finset (Fin 4)) ×ˢ (univ : Finset (Fin H)).filter fun x : Fin H => x.1 < M ∨ H - 1 - x < M) fun z hz => mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩⟩).trans ?_
  rw [card_product, card_univ, Fintype.card_fin]; omega

/-- **Boundary rows of a scale as a family.** -/
def bdFam (hQ : ∀ j, Q j ≤ 2^j*U) (n : ℕ → ℕ) (j : ℕ) (hH : 0 < n j → 6*(A*(2^j*U)) + 1 < I) {cut : ℕ} {q : ℝ} {K Ω : Type} [Fintype Ω] {P : Tr2 H → Law Ω} {base : (Tr2 H → Ω) → Completion.Draw H → Hue}
    {col : Fin 4 × Fin H → (Tr2 H → Ω) → Option K} {al : Fin 4 × Fin H → K → ℝ} (pal : Pal cut q P base col al) (k : K) {N r s₁ : ℕ} {c p₀ : ℝ} (cl : Fin N) (W : Fin N → Fin 4 × Fin H → Prop)
    (hA : 1 ≤ A) (hn : n j ≤ r*(2^j*U)) (hσ : σ ≤ s₁*U) (hr : 64*A + 16*s₁ ≤ r) (hr' : Fintype.card J + Fintype.card E ≤ r) (h56 : 112 ≤ r) (hc : 1 ≤ c) (hcQ : ((2^j*U : ℕ):ℝ) ≤ c*Q j)
    (cap : ∀ z, 0 < B.loadS U Q (eta U n) I σ j z → B.loadS U Q (eta U n) I σ j z ≤ al z k ∧ p₀ ≤ al z k ∧ al z k ≤ 1) : Fam P H N r c p₀ ((2^j*U : ℕ) : ℝ) :=
  rowFam pal k (Fin (n j)) (fun _ => B.toRow) one_pos (fun _ => bdS B ok hI0 hI hU hQ0 j) (dumY h0) (fun _ => cl) W (univ.filter fun z => 0 < B.loadS U Q (eta U n) I σ j z)
    (by rw [Fintype.card_fin]; exact_mod_cast hn)
    (by
      have hU' : 1 ≤ A*(2^j*U) := Nat.mul_pos hA (Nat.mul_pos (pow_pos two_pos _) hU)
      refine le_trans (Nat.cast_le.2 ((card_le_card fun z hz => ?_).trans (card_near (6*(A*(2^j*U)) + 2*σ + 1)))) (?_ : ((8*(6*(A*(2^j*U)) + 2*σ + 1) : ℕ) : ℝ) ≤ _)
      · exact mem_filter.2 ⟨mem_univ _, loadS_near ok hI hQ _ (mem_filter.1 hz).2.ne'⟩
      · have h3 : σ ≤ s₁*(2^j*U) := hσ.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left U (Nat.two_pow_pos j)))
        have h2 : 8*(6*(A*(2^j*U)) + 2*σ + 1) ≤ r*(2^j*U) := by
          calc 8*(6*(A*(2^j*U)) + 2*σ + 1) ≤ 64*(A*(2^j*U)) + 16*(s₁*(2^j*U)) := by omega
            _ = (64*A + 16*s₁)*(2^j*U) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ hr
        exact_mod_cast h2)
    (by rw [Fintype.card_eq_zero (α := Empty), zero_mul, add_zero]; exact hr') h56
    (fun z hz => (cap z (mem_filter.1 hz).2).2.1) (fun z hz => (cap z (mem_filter.1 hz).2).2.2)
    (fun _ e i i' σ τ h => by obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h); rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h2).1]; exact ok.ne e)
    (fun _ e e' i i' σ τ k k' σ' τ' hee h h' => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h); obtain ⟨h3, h4⟩ := Prod.mk.inj (Option.some.inj h')
      rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h2).1, ← (Prod.mk.inj h3).1, ← (Prod.mk.inj h4).1]; exact ok.inj e e' hee)
    (fun ρ => by
      have hH' := hH ρ.pos
      have f := (bd_fit ok hQ (j := j)).1
      have h1 : Spread 1 (1/(Q j : ℝ)) (bdC B ok hI0 hU hQ0 j) := shp_spread hI0 _ _ _ _ _ fun t ht i => (f t ht i).trans (by omega)
      have h1' : Spread 1 (1/(Q j : ℝ)) (bdS B ok hI0 hI hU hQ0 j) := h1.push (by positivity) (shf_inj hI)
      have h2 : Spread (1*1^Fintype.card Empty) (1/(Q j : ℝ)) (rowL (St := Empty) (bdS B ok hI0 hI hU hQ0 j) (dumY h0)) := h1'.glue (Spread.glues (fun s => s.elim) zero_le_one)
      refine h2.mono (by rw [one_pow, mul_one]; exact hc) ?_
      have q0 : (0:ℝ) < Q j := by exact_mod_cast hQ0 j
      rw [div_le_div_iff₀ q0 (pow_pos' hU j), one_mul]; exact hcQ)
    (fun ρ s => by
      have n0 : (0:ℝ) < n j := by exact_mod_cast ρ.pos
      have z0 : ∀ z ∉ univ.filter (fun z => 0 < B.loadS U Q (eta U n) I σ j z), pr (rowL (St := Empty) (bdS B ok hI0 hI hU hQ0 j) (dumY h0)) (fun ω => (B.toRow.f one_pos s).slot ω = some z) = 0 := fun z hz => by
        have h1 := bd_slot ok hI0 hI h0 hU hQ0 hQ n (hH ρ.pos) z
        have h2 : B.loadS U Q (eta U n) I σ j z ≤ 0 := not_lt.1 fun h => hz (mem_filter.2 ⟨mem_univ _, h⟩)
        have h3 : ∑ r, pr (rowL (St := Empty) (bdS B ok hI0 hI hU hQ0 j) (dumY h0)) (fun ω => (B.toRow.f one_pos r).slot ω = some z) ≤ 0 := by
          by_contra h4; exact absurd (h1 ▸ h2) (not_le.2 (mul_pos n0 (not_le.1 h4)))
        exact le_antisymm ((single_le_sum (f := fun r => pr (rowL (St := Empty) (bdS B ok hI0 hI hU hQ0 j) (dumY h0)) (fun ω => (B.toRow.f one_pos r).slot ω = some z)) (fun r _ => pr_nn _) (mem_univ s)).trans h3) (pr_nn _)
      refine le_trans (pr_exists _ fun z ω => z ∉ univ.filter (fun z => 0 < B.loadS U Q (eta U n) I σ j z) ∧ (B.toRow.f one_pos s).slot ω = some z) ((sum_nonpos fun z _ => ?_).trans (by positivity))
      by_cases hz : z ∈ univ.filter (fun z => 0 < B.loadS U Q (eta U n) I σ j z)
      · refine le_of_eq (sum_eq_zero fun ω _ => ?_)
        exact (congrArg _ (ch_not fun h => h.1 hz)).trans (mul_zero _)
      · exact (pr_mono fun ω h => h.2).trans (z0 z hz).le)
    (fun z hz => by
      have hp := (mem_filter.1 hz).2
      by_cases h : 0 < n j
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, bd_slot ok hI0 hI h0 hU hQ0 hQ n (hH h) z]; exact (cap z hp).1
      · haveI : IsEmpty (Fin (n j)) := ⟨fun ρ => h ρ.pos⟩
        rw [univ_eq_empty, sum_empty]; exact hp.le.trans (cap z hp).1)

end law
end LargeTrees.LongChains
