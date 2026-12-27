import LargeTrees.Rows.Smooth

/-!
# Walks with a prescribed end

Centres are restricted to boxes around the midpoints of targets `z 0, z 1, ...`. The walk then stays near the
targets, keeps the product of the box masses, and reaches a prescribed end with weight of order `1/m`.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} {ω : I → ℝ} {G : ℕ → Finset I} {u : I → Fin (m+1)}
  {x : Fin (m+1)} {z r : ℕ → ℕ}

/-- Centres within `r` of `c / 2`. -/
def box (m c r : ℕ) : Finset (Fin (m+1)) := univ.filter fun a => c ≤ 2 * a.val + 2 * r ∧ 2 * a.val ≤ c + 2 * r

theorem mem_box {c r : ℕ} {a : Fin (m+1)} : a ∈ box m c r ↔ c ≤ 2 * a.val + 2 * r ∧ 2 * a.val ≤ c + 2 * r := by
  simp [box]

/-- Boxes around the midpoints of the targets. -/
def bx (m : ℕ) (z r : ℕ → ℕ) (k : ℕ) : Finset (Fin (m+1)) := box m (z k + z (k+1)) (r k)

/-- Distance to the target after `j` steps. -/
def rad (r : ℕ → ℕ) (j : ℕ) : ℕ := 2 * ∑ k ∈ range j, r k

theorem rad_succ (r : ℕ → ℕ) (j : ℕ) : rad r (j+1) = rad r j + 2 * r j := by unfold rad; rw [sum_range_succ, mul_add]

omit [Fintype I] [DecidableEq I] in
theorem push_ne {G : Finset I} {b : Finset (Fin (m+1))} {F : Fin (m+1) → ℝ} {y : Fin (m+1)} (h : push ω G b u F y ≠ 0) :
    ∃ i ∈ G, u i ∈ b ∧ ∃ x, F x ≠ 0 ∧ x.val + y.val = 2 * (u i).val := by
  obtain ⟨i, hi, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨x, _, h2⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h1)
  have h3 : u i ∈ b ∧ x.val + y.val = 2 * (u i).val := Classical.byContradiction fun h => h2 (if_neg h)
  rw [if_pos h3] at h2
  exact ⟨i, hi, h3.1, x, h2, h3.2⟩

omit [Fintype I] [DecidableEq I] in
theorem run_support (hz : z 0 = x.val) (j : ℕ) : ∀ y, run ω G (bx m z r) u x j y ≠ 0 →
    z j ≤ y.val + rad r j ∧ y.val ≤ z j + rad r j ∧ y.val % 2 = x.val % 2 := by
  induction j with
  | zero =>
    intro y h
    have : y = x := Classical.byContradiction fun h1 => h (if_neg h1)
    subst this
    simp [rad, hz]
  | succ j ih =>
    intro y h
    obtain ⟨i, _, h1, x', h2, h3⟩ := push_ne h
    obtain ⟨h4, h5, h6⟩ := ih x' h2
    have h7 := mem_box.1 h1
    rw [rad_succ]
    omega

/-- Mass of a box. -/
def mass (ω : I → ℝ) (G : Finset I) (b : Finset (Fin (m+1))) (u : I → Fin (m+1)) : ℝ :=
  lin ω G (fun a => if a ∈ b then 1 else 0) u

omit [Fintype I] [DecidableEq I] in
/-- **The walk loses no weight** while the targets keep away from both ends. -/
theorem run_mass (hz : z 0 = x.val) (j : ℕ) (hj : ∀ k < j, rad r (k+1) ≤ z (k+1) ∧ z (k+1) + rad r (k+1) ≤ m) :
    ∑ y, run ω G (bx m z r) u x j y = ∏ k ∈ range j, mass ω (G k) (bx m z r k) u := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    rw [prod_range_succ, ← ih fun k hk => hj k (by omega)]
    show ∑ y, push ω (G j) (bx m z r j) u (run ω G (bx m z r) u x j) y = _
    rw [sum_push, sum_mul]
    refine sum_congr rfl fun x' _ => ?_
    by_cases h0 : run ω G (bx m z r) u x j x' = 0
    · rw [h0, zero_mul, zero_mul]
    · congr 1
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨h1, h2, _⟩ := run_support hz j x' h0
      obtain ⟨h3, h4⟩ := hj j (by omega)
      rw [rad_succ] at h3 h4
      by_cases h5 : u i ∈ bx m z r j
      · have h6 := mem_box.1 h5
        rw [if_pos ⟨h5, by omega, by omega⟩]
        simp [h5]
      · rw [if_neg fun h => h5 h.1]
        simp [h5]

omit [Fintype I] [DecidableEq I] in
/-- **Weight at the prescribed end.** -/
theorem Fine.lower {l : ℕ} {ρ μ : ℝ} {t : Fin (m+1)} (h : Fine ω G (bx m z r) u x (l+1) ρ) (hω : ∀ i, 0 ≤ ω i)
    (hG : ∀ j < l+1, ∑ i ∈ G j, ω i = 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1/2) (hz : z 0 = x.val) (hl : z (l+1) = t.val)
    (hp : t.val % 2 = x.val % 2) (hr : rad r l ≤ 2 * r l)
    (hj : ∀ k < l, rad r (k+1) ≤ z (k+1) ∧ z (k+1) + rad r (k+1) ≤ m) (hμ : 0 ≤ μ)
    (hm : ∀ k < l, μ ≤ mass ω (G k) (bx m z r k) u) :
    μ^l / ((m+1 : ℕ) : ℝ) - ρ * (ρ^l + 2/((m+1 : ℕ) : ℝ)) ≤ run ω G (bx m z r) u x (l+1) t := by
  have h2 := (abs_le.1 (h l (by omega) t)).1
  have h3 : top (run ω G (bx m z r) u x l) ≤ ρ^l + 2/((m+1 : ℕ) : ℝ) :=
    sup'_le _ _ fun y _ => h.upper hω (fun j hj => (hG j hj).le) h0 h1 l (by omega) y
  have h4 : feed (bx m z r l) (run ω G (bx m z r) u x l) t = ∑ y, run ω G (bx m z r) u x l y := by
    refine sum_congr rfl fun y _ => ?_
    by_cases h0 : run ω G (bx m z r) u x l y = 0
    · rw [h0]; split <;> rfl
    · obtain ⟨h5, h6, h7⟩ := run_support hz l y h0
      have := y.2; have := t.2
      refine if_pos ⟨⟨(y.val + t.val) / 2, by omega⟩, mem_box.2 ?_, by simp only; omega⟩
      simp only
      omega
  have h5 : μ^l ≤ ∑ y, run ω G (bx m z r) u x l y := by
    rw [run_mass hz l hj]
    have := prod_le_prod (s:=range l) (f:=fun _ => μ) (g:=fun k => mass ω (G k) (bx m z r k) u) (fun _ _ => hμ)
      fun k hk => hm k (mem_range.1 hk)
    simpa using this
  rw [h4, hG l (by omega), one_mul] at h2
  have h6 := div_le_div_of_nonneg_right h5 (show (0:ℝ) ≤ ((m+1 : ℕ) : ℝ) by positivity)
  have h7 := mul_le_mul_of_nonneg_right h3 h0
  linarith

/-- Masses of boxes are close to their means. -/
theorem prob_mass (hω : ∀ i, 0 ≤ ω i) {G : Finset I} {V L : ℝ} (hV : 0 < V) (hG : ∑ i ∈ G, (ω i)^2 ≤ V) (h1 : ∑ i ∈ G, ω i = 1)
    (hL : 0 ≤ L) (b : Finset (Fin (m+1))) :
    prob (product fun _ : I => unif m) (fun u => mass ω G b u < b.card / ((m+1 : ℕ) : ℝ) - √(2*V*L)) ≤ 2*exp (-L) := by
  refine le_trans ?_ (conc (m:=m) (g:=fun a => if a ∈ b then 1 else 0) (M:=1) hω (fun a => by dsimp only; split <;> norm_num)
    (fun a => by dsimp only; split <;> norm_num) hV hG hL)
  simp only [Place.prob_eq]
  refine mono _ fun u => ?_
  split
  next h =>
    rw [if_pos]
    rw [h1, one_mul, one_mul, sum_boole, filter_mem_eq_inter, univ_inter, lt_abs]
    unfold mass at h
    exact .inr (by linarith)
  next => split <;> norm_num

/-- Size of a box. -/
theorem card_box {c r : ℕ} (h1 : 2 * r ≤ c) (h2 : c + 2 * r ≤ 2 * m) : 2 * r ≤ (box m c r).card := by
  have h : ((range (2*r)).image fun k => (c+1)/2 - r + k) ⊆ (box m c r).image Fin.val := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.1 ha
    have := mem_range.1 hk
    exact mem_image.2 ⟨⟨(c+1)/2 - r + k, by omega⟩, mem_box.2 (by simp only; omega), rfl⟩
  have h3 := card_le_card h
  rw [card_image_of_injective _ fun a b h => Nat.add_left_cancel h, card_range] at h3
  exact h3.trans card_image_le

end LargeTrees.Rows
