import LargeTrees.Rows.CentresLikely
import LargeTrees.Rows.ColourConcentration

/-!
# Concentration for random positions and random colours

Tests over copies: site `i` has weight `k i` and position `a i`; a pattern `e` is based at a position `base e` and asks for the objects in `S e`.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour LargeTrees.Round
open scoped Classical

theorem mean_both {A B : Type} [Fintype A] [Fintype B] (p : Law A) (q : Law B) (F : A × B → ℝ) :
    mean (Place.both p q) F = mean p fun a => mean q fun b => F (a, b) := by
  unfold mean Place.both
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => mul_assoc _ _ _

theorem prob_le_one {A : Type} [Fintype A] (p : Law A) (U : A → Prop) : prob p U ≤ 1 := by
  rw [Place.prob_eq]
  exact (RandomTree.Colour.mono p fun x => by split <;> norm_num).trans (constant p 1).le

/-- Two stages. -/
theorem prob_both {A B : Type} [Fintype A] [Fintype B] (p : Law A) (q : Law B) {U : A × B → Prop} {V : A → Prop} {ε₁ ε₂ : ℝ}
    (h0 : 0 ≤ ε₂) (h1 : prob p (fun x => ¬ V x) ≤ ε₁) (h2 : ∀ x, V x → prob q (fun y => U (x, y)) ≤ ε₂) :
    prob (Place.both p q) U ≤ ε₁ + ε₂ := by
  rw [Place.prob_eq, mean_both]
  rw [Place.prob_eq] at h1
  calc _ ≤ mean p fun x => (if ¬ V x then (1:ℝ) else 0) + ε₂ := RandomTree.Colour.mono p fun x => by
        have h3 : (mean q fun b => if U (x, b) then (1:ℝ) else 0) = prob q fun y => U (x, y) := (Place.prob_eq q _).symm
        rw [h3]
        by_cases hV : V x
        · rw [if_neg (not_not.2 hV), zero_add]; exact h2 x hV
        · rw [if_pos hV]; exact (prob_le_one q _).trans (by linarith)
    _ ≤ _ := by rw [RandomTree.Colour.add, constant]; linarith

variable {I E : Type} [Fintype I] [Fintype E] {m : ℕ} {k : I → ℝ} {a : I → Fin (m+1)}

/-- Weight at a position. -/
def occ (k : I → ℝ) (a : I → Fin (m+1)) (w : Fin (m+1)) : ℝ := ∑ i, if a i = w then k i else 0

theorem occ_nonneg (hk : ∀ i, 0 ≤ k i) (w : Fin (m+1)) : 0 ≤ occ k a w := sum_nonneg fun i _ => by split; exact hk i; exact le_rfl

theorem occ_lin (w : Fin (m+1)) : lin k univ (fun x => if x = w then 1 else 0) a = occ k a w :=
  sum_congr rfl fun i _ => by dsimp only; split <;> simp

theorem occ_sum (base : E → Fin (m+1)) (X : E → ℝ) :
    ∑ e, occ k a (base e) * X e = ∑ i, k i * ∑ e, if base e = a i then X e else 0 := by
  unfold occ
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun e _ => ?_
  by_cases h : a i = base e
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), zero_mul, mul_zero]

theorem pr_mem {𝒜 : Type} [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop) (v : Nm m) : 0 ≤ pr P sel v ∧ pr P sel v ≤ 1 := by
  rw [← mean_one P sel v]
  constructor
  · exact (constant (product P) 0).ge.trans (RandomTree.Colour.mono _ fun y => by split <;> norm_num)
  · exact (RandomTree.Colour.mono _ fun y => by split <;> norm_num).trans (constant (product P) 1).le

/-- **Simultaneous tests over copies.** -/
theorem typical_med {κ D Q η ε₀ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hD : 0 < D) (hQ : 0 < Q) (hη : 0 < η) (hε : 0 < ε₀) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop) (I ι E : Type) [Fintype I]
      [DecidableEq I] [Fintype ι] [Fintype E] (k : I → ℝ), (∀ i, 0 ≤ k i) → (∀ i, k i ≤ ((m+1 : ℕ) : ℝ)^(1-κ)) →
      ∑ i, k i ≤ Q * ((m+1 : ℕ) : ℝ) → (Fintype.card ι : ℝ) ≤ 100 * ((m+1 : ℕ) : ℝ)^4 →
      ∀ (base : ι → E → Fin (m+1)) (S : ι → E → Finset (Nm m)) (g : ι → E → ℝ), (∀ i e, 0 ≤ g i e) →
      (∀ i e, g i e ≠ 0 → Apart (S i e)) → (∀ i e, (S i e).card ≤ 5) →
      (∀ i w, ∑ e, (if base i e = w then g i e else 0) ≤ D / ((m+1 : ℕ) : ℝ)) → (∀ i v, infl (S i) (g i) v ≤ D / ((m+1 : ℕ) : ℝ)) →
      prob (Place.both (product fun _ : I => unif m) (product P)) (fun z => ¬ ((∀ w, occ k z.1 w ≤ (Q+1) * ((m+1 : ℕ) : ℝ)^(1-κ/3)) ∧
        ∀ i, |val (S i) (fun e => occ k z.1 (base i e) * g i e) (drawn sel z.2) -
          (∑ j, k j) / ((m+1 : ℕ) : ℝ) * avg (S i) (g i) (pr P sel)| ≤ η)) ≤ ε₀ := by
  let B := Q + 60 * (Q+1) * Q * D^2 / η^2
  have hB : 0 < B := by positivity
  obtain ⟨m₀, h₀⟩ := large_enough (K:=201) hκ hκ1 hB (show 0 < η/(2*D) by positivity) hε 1
  refine ⟨m₀, fun m hm 𝒜 _ P sel I ι E _ _ _ _ k hk hk1 hkQ hι base S g hg hS hS5 hbase hinf => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h₀ m hm
  set N : ℝ := ((m+1 : ℕ) : ℝ) with hNd
  have hN1 : (1:ℝ) ≤ N := by rw [hNd]; exact_mod_cast Nat.succ_pos m
  have hN : 0 < N := by linarith
  have e1 : N^(κ/3) = (N^(-(κ/3)))⁻¹ := by rw [rpow_neg hN.le, inv_inv]
  have e2 : N^(1-κ/3) = N * N^(-(κ/3)) := by rw [sub_eq_add_neg, rpow_add hN, rpow_one]
  have e3 : N^(1-κ) = N * (N^(-(κ/3)))^3 := by
    rw [sub_eq_add_neg, rpow_add hN, rpow_one, ← rpow_natCast, ← rpow_mul hN.le]
    congr 2
    push_cast
    ring
  rw [e1] at a1
  rw [e2]
  rw [e3] at hk1
  set δ := N^(-(κ/3))
  have hδ : 0 < δ := rpow_pos_of_pos hN _
  obtain ⟨-, b2, -⟩ := (le_min_iff.1 a2).imp_right le_min_iff.1
  let Λ := ((1+4 : ℕ) : ℝ) * log N
  have hΛ : 0 ≤ Λ := mul_nonneg (Nat.cast_nonneg _) (log_nonneg hN1)
  have a1' : 2 * B * Λ * δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right a1 hδ.le
    rwa [inv_mul_cancel₀ hδ.ne'] at this
  have hNδ : 1 ≤ N * δ := by
    have := mul_le_mul_of_nonneg_left a4 hN.le
    rwa [mul_one_div_cancel hN.ne'] at this
  have hexp : exp (-Λ) = 1 / N^5 := by
    rw [exp_neg, one_div]
    congr 1
    rw [show Λ = log (N^5) by rw [log_pow], exp_log (by positivity)]
  have hQB : Q ≤ B := le_add_of_nonneg_right (by positivity)
  -- squares of the site weights
  let V := Q * N * (N * δ^3)
  have hV : 0 < V := by positivity
  have hkV : ∑ i ∈ (univ : Finset I), (k i)^2 ≤ V := by
    calc _ ≤ ∑ i, k i * (N * δ^3) := sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hk1 i) (hk i)
      _ ≤ V := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
  have hroot : √(2*V*Λ) ≤ N * δ := by
    rw [sqrt_le_left (by positivity)]
    have h1 : 2 * Q * Λ * δ ≤ 1 := le_trans (by gcongr) a1'
    calc 2*V*Λ = (2*Q*Λ*δ) * (N*δ)^2 := by ring
      _ ≤ 1 * (N*δ)^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (N*δ)^2 := one_mul _
  let h (i : ι) (w : Fin (m+1)) : ℝ := ∑ e, if base i e = w then g i e * ∏ v ∈ S i e, pr P sel v else 0
  have pp (i e) : 0 ≤ ∏ v ∈ S i e, pr P sel v ∧ ∏ v ∈ S i e, pr P sel v ≤ 1 :=
    ⟨prod_nonneg fun v _ => (pr_mem P sel v).1, prod_le_one (fun v _ => (pr_mem P sel v).1) fun v _ => (pr_mem P sel v).2⟩
  have hh0 (i w) : 0 ≤ h i w := sum_nonneg fun e _ => by split; exact mul_nonneg (hg i e) (pp i e).1; exact le_rfl
  have hh1 (i w) : h i w ≤ D / N := (sum_le_sum fun e _ => by
    split
    · exact mul_le_of_le_one_right (hg i e) (pp i e).2
    · exact le_rfl).trans (hbase i w)
  have hhs (i) : ∑ w, h i w = avg (S i) (g i) (pr P sel) := by
    rw [sum_comm]
    exact sum_congr rfl fun e _ => by rw [sum_ite_eq, if_pos (mem_univ _)]
  let U₁ (x : I → Fin (m+1)) : Prop := ∀ w, |occ k x w - (∑ j, k j) / N| ≤ N * δ
  let U₂ (x : I → Fin (m+1)) : Prop := ∀ i, |lin k univ (h i) x - (∑ j, k j) / N * avg (S i) (g i) (pr P sel)| ≤ D * δ
  have p1 : prob (product fun _ : I => unif m) (fun x => ¬ U₁ x) ≤ N * (2 * exp (-Λ)) := by
    refine (union_bound _ _ (fun w x => 1 * √(2*V*Λ) < |lin k univ (fun x => if x = w then 1 else 0) x -
      (∑ i, k i) * (∑ a : Fin (m+1), if a = w then (1:ℝ) else 0) / ((m+1 : ℕ) : ℝ)|) fun x hx => ?_).trans
      ((sum_le_card_nsmul _ _ (2 * exp (-Λ)) fun w _ => conc hk (fun x => by split <;> norm_num) (fun x => by split <;> norm_num) hV hkV hΛ).trans_eq
        (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]))
    simp only [U₁] at hx
    push_neg at hx
    obtain ⟨w, hw⟩ := hx
    refine ⟨w, ?_⟩
    dsimp only
    rw [occ_lin, sum_ite_eq', if_pos (mem_univ _), mul_one, one_mul]
    exact hroot.trans_lt hw
  have p2 : prob (product fun _ : I => unif m) (fun x => ¬ U₂ x) ≤ 100 * N^4 * (2 * exp (-Λ)) := by
    refine (union_bound _ _ (fun i x => D / N * √(2*V*Λ) < |lin k univ (h i) x - (∑ i, k i) * (∑ a, h i a) / ((m+1 : ℕ) : ℝ)|) fun x hx => ?_).trans
      ((sum_le_card_nsmul _ _ (2 * exp (-Λ)) fun i _ => conc hk (hh0 i) (hh1 i) hV hkV hΛ).trans
        (by rw [card_univ, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hι (by positivity)))
    simp only [U₂] at hx
    push_neg at hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, ?_⟩
    dsimp only
    rw [hhs, ← hNd, mul_div_right_comm]
    refine lt_of_le_of_lt ?_ hi
    calc D / N * √(2*V*Λ) ≤ D / N * (N * δ) := mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = D * δ := by field_simp; ring
  have p3 := prob_and _ p1 p2
  refine (prob_both _ _ (V:=fun x => U₁ x ∧ U₂ x) (ε₂:=100 * N^4 * (2 * exp (-Λ))) (by positivity) p3 fun x hx => ?_).trans ?_
  · obtain ⟨x1, x2⟩ := hx
    have hocc (w) : occ k x w ≤ (Q+1) * (N * δ) := by
      have h1 := (abs_le.1 (x1 w)).2
      have h2 : (∑ j, k j) / N ≤ Q := (div_le_iff₀ hN).2 hkQ
      have h3 := mul_le_mul_of_nonneg_left hNδ hQ.le
      linarith only [h1, h2, h3]
    have h0 (w) := occ_nonneg (a:=x) hk w
    have key := typical_sq P sel S (fun i e => occ k x (base i e) * g i e) (ρ:=(Q+1)*D*δ) (D:=Q*D) (K:=5) (by positivity) (by positivity) (by norm_num)
      (fun i e => mul_nonneg (h0 _) (hg i e)) (fun i e he => hS i e (right_ne_zero_of_mul he)) hS5 (fun i => by
        rw [occ_sum]
        calc _ ≤ ∑ i, k i * (D/N) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbase i _) (hk j)
          _ ≤ Q * N * (D/N) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
          _ = Q * D := by field_simp; ring) (fun i v => by
        calc _ ≤ ∑ e, (Q+1) * (N*δ) * (if v ∈ S i e then g i e else 0) := sum_le_sum fun e _ => by
              split
              · exact mul_le_mul_of_nonneg_right (hocc _) (hg i e)
              · rw [mul_zero]
          _ ≤ (Q+1) * (N*δ) * (D/N) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hinf i v) (by positivity)
          _ = (Q+1)*D*δ := by field_simp; ring) (η:=η/2) (by positivity)
    refine le_trans ?_ (key.trans (mul_le_mul hι (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) zero_le_two) (by positivity) (by positivity)))
    · simp only [Place.prob_eq]
      refine RandomTree.Colour.mono _ fun y => ?_
      by_cases hy : ∀ i, |val (S i) (fun e => occ k x (base i e) * g i e) (drawn sel y) -
          avg (S i) (fun e => occ k x (base i e) * g i e) (pr P sel)| ≤ η/2
      · suffices h9 : ∀ i, |val (S i) (fun e => occ k x (base i e) * g i e) (drawn sel y) - (∑ j, k j) / N * avg (S i) (g i) (pr P sel)| ≤ η by
          rw [if_neg (not_not.2 hy), if_neg (not_not.2 ⟨hocc, h9⟩)]
        intro i
        have h1 : avg (S i) (fun e => occ k x (base i e) * g i e) (pr P sel) = lin k univ (h i) x := by
          unfold avg
          rw [show ∑ e, occ k x (base i e) * g i e * ∏ v ∈ S i e, pr P sel v = ∑ e, occ k x (base i e) * (g i e * ∏ v ∈ S i e, pr P sel v) from
            sum_congr rfl fun e _ => mul_assoc _ _ _, occ_sum]
          rfl
        have h2 := hy i
        rw [h1] at h2
        have h3 := x2 i
        have h4 : D * δ ≤ η/2 := by
          have := mul_le_mul_of_nonneg_left b2 hD.le
          calc D * δ ≤ D * (η/(2*D)) := this
            _ = η/2 := by field_simp; ring
        calc _ ≤ _ := abs_sub_le _ (lin k univ (h i) x) _
          _ ≤ η := by linarith only [h2, h3, h4]
      · rw [if_pos hy]; split <;> norm_num
    · rw [le_div_iff₀ (by positivity)]
      have h1 : 60 * (Q+1) * Q * D^2 / η^2 ≤ B := le_add_of_nonneg_left hQ.le
      have h2 : 2 * (60 * (Q+1) * Q * D^2 / η^2) * Λ * δ ≤ 1 := le_trans (by gcongr) a1'
      have h3 : 2 * (60 * (Q+1) * Q * D^2 / η^2) * Λ * δ * η^2 = 120 * (Q+1) * Q * D^2 * Λ * δ := by
        have h5 : 60 * (Q+1) * Q * D^2 / η^2 * η^2 = 60 * (Q+1) * Q * D^2 := div_mul_cancel₀ _ (by positivity)
        calc _ = 2 * (60 * (Q+1) * Q * D^2 / η^2 * η^2) * Λ * δ := by ring
          _ = _ := by rw [h5]; ring
      have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg η)
      rw [h3, one_mul] at h4
      push_cast
      linarith only [h4]
  · rw [hexp]
    refine le_trans (le_of_eq_of_le ?_ (?_ : (2 * N + 400 * N^4) / N^5 ≤ 402 / N)) ((div_le_div_of_nonneg_right (by norm_num) hN.le).trans a3)
    · ring
    · rw [div_le_div_iff₀ (by positivity) hN]
      have h1 : N^2 ≤ N^5 := pow_le_pow_right₀ hN1 (by norm_num)
      nlinarith only [h1]

end LargeTrees.Rows
