import Mathlib

/-!
# Paths of centres and flows

A path is a tuple `e` of centres. From `s` it visits the labels `lab u s e j`. A weighted sum over paths whose weight is a
product of one factor per step is an iterated `flow` (`path_sum`), so a condition on one step only changes one kernel.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)}

/-- The reflection of `x` in `a` is a label. -/
def ok (x a : Fin (m+1)) : Prop := x.val ≤ 2 * a.val ∧ 2 * a.val ≤ x.val + m

/-- Reflection of `x` in `a`. -/
def nxt (x a : Fin (m+1)) : Fin (m+1) := if h : ok x a then ⟨2 * a.val - x.val, by unfold ok at h; omega⟩ else x

theorem nxt_iff {x a y : Fin (m+1)} : (ok x a ∧ nxt x a = y) ↔ x.val + y.val = 2 * a.val := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [nxt, dif_pos h]
    unfold ok at h
    simp only
    omega
  · intro h
    have h1 : ok x a := by unfold ok; have := y.2; omega
    refine ⟨h1, ?_⟩
    rw [nxt, dif_pos h1]
    exact Fin.ext (by simp only; omega)

/-- Label after `j` steps of the path `e` from `s`. -/
def lab (u : C → Fin (m+1)) (s : Fin (m+1)) {l : ℕ} (e : Fin l → C) : ℕ → Fin (m+1)
  | 0 => s
  | j+1 => if h : j < l then nxt (lab u s e j) (u (e ⟨j, h⟩)) else lab u s e j

/-- One step of a flow with kernel `k x c`. -/
def adv (u : C → Fin (m+1)) (k : Fin (m+1) → C → ℝ) (F : Fin (m+1) → ℝ) (y : Fin (m+1)) : ℝ :=
  ∑ x, F x * ∑ c, if x.val + y.val = 2 * (u c).val then k x c else 0

/-- Iterated flow. -/
def flow (u : C → Fin (m+1)) (K : ℕ → Fin (m+1) → C → ℝ) (F : Fin (m+1) → ℝ) : ℕ → Fin (m+1) → ℝ
  | 0 => F
  | j+1 => adv u (K j) (flow u K F j)

/-- Point mass. -/
def dl (s : Fin (m+1)) : Fin (m+1) → ℝ := fun y => if y = s then 1 else 0

omit [Fintype C] in
theorem lab_snoc {s : Fin (m+1)} {l : ℕ} (e : Fin l → C) (c : C) : ∀ j ≤ l,
    lab u s (Fin.snoc (α:=fun _ => C) e c : Fin (l+1) → C) j = lab u s e j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have h1 : j < l := hj
    simp only [lab, dif_pos h1, dif_pos (show j < l+1 by omega), ih h1.le]
    congr 2
    exact Fin.snoc_castSucc (α:=fun _ => C) c e ⟨j, h1⟩

omit [Fintype C] in
theorem lab_last {s : Fin (m+1)} {l : ℕ} (e : Fin l → C) (c : C) :
    lab u s (Fin.snoc (α:=fun _ => C) e c : Fin (l+1) → C) (l+1) = nxt (lab u s e l) (u c) := by
  simp only [lab, dif_pos (show l < l+1 by omega), lab_snoc e c l le_rfl]
  congr 2
  exact Fin.snoc_last (α:=fun _ => C) c e

theorem sum_snoc {l : ℕ} (f : (Fin (l+1) → C) → ℝ) :
    ∑ e, f e = ∑ e : Fin l → C, ∑ c, f (Fin.snoc (α:=fun _ => C) e c) := by
  rw [← Fintype.sum_prod_type (f:=fun p : (Fin l → C) × C => f (Fin.snoc (α:=fun _ => C) p.1 p.2))]
  refine (Fintype.sum_equiv ⟨fun p : (Fin l → C) × C => (Fin.snoc (α:=fun _ => C) p.1 p.2 : Fin (l+1) → C),
    fun e => (Fin.init (α:=fun _ => C) e, e (Fin.last l)), fun p => ?_, fun e => ?_⟩ _ _ fun p => rfl).symm
  · simp
  · simp

/-- Weight of a path: one factor per step, zero if a step leaves the labels. -/
def wtp (u : C → Fin (m+1)) (K : ℕ → Fin (m+1) → C → ℝ) (s : Fin (m+1)) {l : ℕ} (e : Fin l → C) : ℝ :=
  ∏ j : Fin l, if ok (lab u s e j) (u (e j)) then K j (lab u s e j) (e j) else 0

/-- **Sums over paths are flows.** -/
theorem path_sum (K : ℕ → Fin (m+1) → C → ℝ) (s : Fin (m+1)) (l : ℕ) (y : Fin (m+1)) :
    ∑ e : Fin l → C, (if lab u s e l = y then wtp u K s e else 0) = flow u K (dl s) l y := by
  induction l generalizing y with
  | zero =>
    simp only [lab, flow, dl, wtp, univ_eq_empty, prod_empty, univ_unique, sum_singleton, eq_comm]
  | succ l ih =>
    rw [sum_snoc]
    have h1 (e : Fin l → C) (c : C) : (if lab u s (Fin.snoc (α:=fun _ => C) e c : Fin (l+1) → C) (l+1) = y then
        wtp u K s (Fin.snoc (α:=fun _ => C) e c : Fin (l+1) → C) else 0) =
        ∑ x, (if lab u s e l = x then wtp u K s e else 0) * if x.val + y.val = 2 * (u c).val then K l x c else 0 := by
      rw [sum_eq_single (lab u s e l) (fun x _ hx => by rw [if_neg hx.symm, zero_mul]) (fun h => absurd (mem_univ _) h),
        if_pos rfl, lab_last]
      have h2 : wtp u K s (Fin.snoc (α:=fun _ => C) e c : Fin (l+1) → C) =
          wtp u K s e * if ok (lab u s e l) (u c) then K l (lab u s e l) c else 0 := by
        unfold wtp
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine prod_congr rfl fun j _ => ?_
          rw [Fin.snoc_castSucc, Fin.coe_castSucc, lab_snoc e c j j.2.le]
        · rw [Fin.snoc_last, Fin.val_last, lab_snoc e c l le_rfl]
      rw [h2]
      by_cases h : (lab u s e l).val + y.val = 2 * (u c).val
      · obtain ⟨h3, h4⟩ := nxt_iff.2 h
        rw [if_pos h4, if_pos h3, if_pos h]
      · rw [if_neg h, mul_zero]
        split
        next h4 => rw [if_neg fun h3 => h (nxt_iff.1 ⟨h3, h4⟩), mul_zero]
        next => rfl
    simp only [h1]
    show _ = ∑ x, flow u K (dl s) l x * ∑ c, _
    simp only [← ih, sum_mul, mul_sum]
    rw [sum_congr rfl fun e _ => sum_comm, sum_comm, sum_congr rfl fun x _ => sum_comm]

/-! ### Flow calculus -/

variable {K K' : ℕ → Fin (m+1) → C → ℝ} {F F' : Fin (m+1) → ℝ} {k k' : Fin (m+1) → C → ℝ}

theorem adv_nonneg (hk : ∀ x c, 0 ≤ k x c) (hF : ∀ x, 0 ≤ F x) (y : Fin (m+1)) : 0 ≤ adv u k F y :=
  sum_nonneg fun x _ => mul_nonneg (hF x) (sum_nonneg fun c _ => by split; exact hk x c; exact le_rfl)

theorem adv_mono (hk : ∀ x c, 0 ≤ k x c) (h : ∀ x c, k x c ≤ k' x c) (hF : ∀ x, 0 ≤ F x) (hF' : ∀ x, F x ≤ F' x) (y : Fin (m+1)) :
    adv u k F y ≤ adv u k' F' y := by
  refine sum_le_sum fun x _ => mul_le_mul (hF' x) (sum_le_sum fun c _ => ?_)
    (sum_nonneg fun c _ => by split; exact hk x c; exact le_rfl) ((hF x).trans (hF' x))
  split
  · exact h x c
  · exact le_rfl

theorem flow_nonneg (hK : ∀ j x c, 0 ≤ K j x c) (hF : ∀ x, 0 ≤ F x) (j : ℕ) (y : Fin (m+1)) : 0 ≤ flow u K F j y := by
  induction j generalizing y with
  | zero => exact hF y
  | succ j ih => exact adv_nonneg (hK j) ih y

theorem flow_mono (hK : ∀ j x c, 0 ≤ K j x c) (h : ∀ j x c, K j x c ≤ K' j x c) (hF : ∀ x, 0 ≤ F x) (hF' : ∀ x, F x ≤ F' x)
    (j : ℕ) (y : Fin (m+1)) : flow u K F j y ≤ flow u K' F' j y := by
  induction j generalizing y with
  | zero => exact hF' y
  | succ j ih => exact adv_mono (hK j) (h j) (flow_nonneg hK hF j) ih y

/-- A flow can be stopped and continued. -/
theorem flow_add (K : ℕ → Fin (m+1) → C → ℝ) (F : Fin (m+1) → ℝ) (j n : ℕ) :
    flow u K F (j+n) = flow u (fun i => K (j+i)) (flow u K F j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show adv u (K (j+n)) (flow u K F (j+n)) = _
    rw [ih]; rfl

/-- A flow is the sum of the flows from single labels. -/
theorem flow_sum (F : Fin (m+1) → ℝ) (j : ℕ) (y : Fin (m+1)) : flow u K F j y = ∑ x, F x * flow u K (dl x) j y := by
  induction j generalizing y with
  | zero =>
    show F y = ∑ x, F x * dl x y
    unfold dl
    rw [sum_eq_single y (fun z _ hz => by rw [if_neg hz.symm, mul_zero]) (fun h => absurd (mem_univ _) h), if_pos rfl, mul_one]
  | succ j ih =>
    have h (κ : Fin (m+1) → ℝ) : ∑ z, flow u K F j z * κ z = ∑ x, F x * ∑ z, flow u K (dl x) j z * κ z := by
      simp only [ih, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => mul_assoc _ _ _
    exact h _

end LargeTrees.Rows
