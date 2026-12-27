import LargeTrees.Rows.Draw

/-!
# Colour concentration with small total influence

`typical` asks for influences `O(1/m)`. Paths through repeated parents have influences up to a small power of `m`,
but bounded total. `typical_sq` needs only a bound `ρ` on every influence, a bound `D` on the total weight, and
bounded pattern sizes.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour LargeTrees.Round
open scoped Classical

variable {m : ℕ} {𝒜 : Type} [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop)
  {E : Type} [Fintype E] {S : E → Finset (Nm m)} {b : E → ℝ} {ρ D : ℝ} {K : ℕ}

/-- Influence of an object. -/
def infl (S : E → Finset (Nm m)) (b : E → ℝ) (v : Nm m) : ℝ := ∑ e, if v ∈ S e then b e else 0

theorem sum_infl (hK : ∀ e, (S e).card ≤ K) (hb : ∀ e, 0 ≤ b e) (hD : ∑ e, b e ≤ D) : ∑ v, infl S b v ≤ K * D := by
  unfold infl
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun e => K * b e) fun e _ => ?_) (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hK e)) (hb e)

omit [Fintype 𝒜] in
theorem val_changes' (hb : ∀ e, 0 ≤ b e) :
    Changes (fun y : Fin (m+1) → 𝒜 => val S b (drawn sel y)) fun x => ∑ p : Fin 3, infl S b (p, x) := by
  intro x y a a'
  unfold val
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [infl]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  by_cases h : ∃ p : Fin 3, (p, x) ∈ S e
  · obtain ⟨p, hp⟩ := h
    have h1 : b e ≤ ∑ p : Fin 3, if (p, x) ∈ S e then b e else 0 := by
      refine le_trans (by dsimp only; rw [if_pos hp]) (single_le_sum (f:=fun p : Fin 3 => if (p, x) ∈ S e then b e else 0)
        (fun q _ => by dsimp only; split; exact hb e; exact le_rfl) (mem_univ p))
    refine le_trans ?_ h1
    rw [abs_le]
    have := hb e
    constructor <;> split <;> split <;> linarith
  · have h1 (c : 𝒜) : S e ⊆ drawn sel (update y x c) ↔ S e ⊆ drawn sel y := by
      refine forall₂_congr fun v hv => ?_
      have : v.2 ≠ x := fun he => h ⟨v.1, by rw [← he]; exact hv⟩
      simp only [drawn, mem_filter, mem_univ, true_and, update_of_ne this]
    simp only [h1, sub_self, abs_zero]
    exact sum_nonneg fun p _ => by split; exact hb e; exact le_rfl

/-- **Concentration with bounded total influence.** -/
theorem typical_sq {ι : Type} [Fintype ι] (S : ι → E → Finset (Nm m)) (b : ι → E → ℝ) (hρ : 0 < ρ) (hD : 0 < D) (hK0 : 0 < K)
    (hb : ∀ i e, 0 ≤ b i e) (hS : ∀ i e, b i e ≠ 0 → Apart (S i e)) (hK : ∀ i e, (S i e).card ≤ K)
    (hbD : ∀ i, ∑ e, b i e ≤ D) (hi : ∀ i v, infl (S i) (b i) v ≤ ρ) {η : ℝ} (hη : 0 ≤ η) :
    prob (product P) (fun y => ¬ ∀ i, |val (S i) (b i) (drawn sel y) - avg (S i) (b i) (pr P sel)| ≤ η) ≤
      Fintype.card ι * (2 * exp (-(η^2 / (6*ρ*K*D)))) := by
  refine (union_bound _ _ (fun i y => η ≤ |val (S i) (b i) (drawn sel y) - avg (S i) (b i) (pr P sel)|) fun y hy => ?_).trans ?_
  · push_neg at hy
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, hi.le⟩
  refine (sum_le_card_nsmul _ _ (2 * exp (-(η^2 / (6*ρ*K*D)))) fun i _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul])
  have hB : (0:ℝ) < 3*ρ*K*D := by have : (0:ℝ) < K := Nat.cast_pos.2 hK0; positivity
  have h := two_sided P (val_changes' sel (S:=S i) (b:=b i) (hb i)) (t:=η/(3*ρ*K*D)) (by positivity) η
  rw [mean_val P sel (hS i)] at h
  have i0 (v) : 0 ≤ infl (S i) (b i) v := sum_nonneg fun e _ => by split; exact hb i e; exact le_rfl
  have hs : ∑ x : Fin (m+1), (∑ p : Fin 3, infl (S i) (b i) (p, x))^2 ≤ 3*ρ*K*D := by
    have h1 : ∑ x : Fin (m+1), ∑ p : Fin 3, infl (S i) (b i) (p, x) ≤ K*D := by
      rw [sum_comm, ← Fintype.sum_prod_type (f:=fun v : Nm m => infl (S i) (b i) v)]
      exact sum_infl (hK i) (hb i) (hbD i)
    calc ∑ x : Fin (m+1), (∑ p : Fin 3, infl (S i) (b i) (p, x))^2
        ≤ ∑ x : Fin (m+1), 3*ρ * ∑ p : Fin 3, infl (S i) (b i) (p, x) := sum_le_sum fun x _ => by
          rw [sq]
          refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun p _ => i0 _)
          refine (sum_le_card_nsmul _ _ ρ fun p _ => hi i (p, x)).trans_eq ?_
          rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ ≤ 3*ρ*(K*D) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  unfold prob
  refine (le_of_eq ?_).trans (h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) two_pos.le))
  · exact congrArg _ (funext fun y => by congr)
  · have h1 := mul_le_mul_of_nonneg_left hs (sq_nonneg (η/(3*ρ*K*D)))
    have h2 : (η/(3*ρ*K*D))^2 * (3*ρ*K*D) = η/(3*ρ*K*D)*η := by field_simp; ring
    have h3 : η^2 / (6*ρ*K*D) = η/(3*ρ*K*D)*η/2 := by field_simp; ring
    rw [h3]
    linarith

end LargeTrees.Rows
