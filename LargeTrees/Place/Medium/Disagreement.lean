import LargeTrees.Place.CoreTests

/-!
# The disagreement set is spread out

`disc_all`: core objects, labels near the ends, repair labels, uncovered undrawn objects and deep objects together satisfy `Disc`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function LargeTrees.Rows LargeTrees.Place.Med RandomTree.Colour
open scoped Classical

variable {m T J J₀ Y : ℕ} {P : Fin T → Fin (m+1)} {w : Fin T → ℝ} {C E : Type} [Fintype C] {σ : C → Fin T}

theorem tst_tw (hw : ∀ j, w j = ((univ.filter fun c => σ c = j).card : ℝ)) (x : Fin 4 × Fin (m+1)) (V : Finset (Nm m)) :
    tst (fun c => P (σ c)) V x = ∑ v, tw P w x v * ind (v ∈ V) := by
  rw [tw_sum]
  have h1 (j : Fin T) : w j * ind (∃ v, fnd x (P j) = some v ∧ v ∈ V) = ∑ c : C, if σ c = j then ind (∃ v, fnd x (P (σ c)) = some v ∧ v ∈ V) else 0 := by
    rw [hw, ← sum_filter, sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2], sum_const, nsmul_eq_mul]
  rw [sum_congr rfl fun j _ => h1 j, sum_comm]
  unfold tst
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun c _ => ?_
  rw [sum_ite_eq, if_pos (mem_univ _), ind_eq]
  exact if_congr ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩ rfl rfl

/-- Objects at regular depth. -/
def Reg (J J₀ Y : ℕ) (v : Nm m) : Prop := v.1 ≠ 0 ∧ ¬ Deep J Y v ∧ ¬ Nr J₀ v

theorem deep_dp (h : 2*J + 4*Y ≤ m) {v : Nm m} (hv : Deep J Y v) : m ≤ 4 * dp v := by
  obtain ⟨i, y⟩ := v
  have hy := Nat.lt_succ_iff.1 y.2
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2 <;> subst h1
  · rw [dp, if_neg (show ¬ (1 : Fin 3) = 2 by decide)]; dsimp only; omega
  · rw [dp, if_pos rfl]; dsimp only; omega

theorem card_ind (V : Finset (Nm m)) : (V.card : ℝ) = ∑ v, ind (v ∈ V) := by
  have h1 : ∑ v, ind (v ∈ V) = ∑ v, if v ∈ V then (1:ℝ) else 0 := sum_congr rfl fun v _ => ind_eq _
  rw [h1, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]

theorem disc_all {As V Us₀ Rp G₀ : Finset (Nm m)} {O : E → Finset (Nm m)} {M : Finset E} {ε ε' : ℝ} (hw : ∀ j, w j = ((univ.filter fun c => σ c = j).card : ℝ))
    (hJm : 2*J + 4*Y ≤ m) (hJ0 : J₀ ≤ J) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hV : ∀ z ∈ V, z ∈ Us₀ ∨ (z.1 = 1 ∧ Nr J₀ z) ∨ z ∈ Rp ∨ (z ∉ G₀ ∧ (∀ e ∈ M, z ∉ O e) ∧ z.1 ≠ 0 ∧ (z.1 = 2 → 1 ≤ z.2.val ∧ z.2.val + J ≤ m)))
    (n1 : (Us₀.card : ℝ) ≤ ε * J) (n2 : ∑ v : Nm m, ind (v.1 = 1 ∧ Nr J₀ v) ≤ ε * J) (n3 : (Rp.card : ℝ) ≤ ε * J)
    (n4 : ∑ v : Nm m, ind (Reg J J₀ Y v) * ind (v ∉ G₀ ∧ ∀ e ∈ M, v ∉ O e) ≤ ε * J) (n5 : ∑ v : Nm m, ind (Deep J Y v) ≤ ε' * m)
    (t1 : ∀ x, cen x ∈ As → ∑ v, tw P w x v * ind (v ∈ Us₀) ≤ ε * J) (t2 : ∀ x, cen x ∈ As → ∑ v, tw P w x v * ind (v.1 = 1 ∧ Nr J₀ v) ≤ ε * J)
    (t3 : ∀ x, cen x ∈ As → ∑ v, tw P w x v * ind (v ∈ Rp) ≤ ε * J)
    (t4 : ∀ x, cen x ∈ As → ∑ v, tw P w x v * ind (Reg J J₀ Y v) * ind (v ∉ G₀ ∧ ∀ e ∈ M, v ∉ O e) ≤ ε * J)
    (t5 : ∀ x, cen x ∈ As → ∑ v, tw P w x v * ind (Deep J Y v) ≤ ε' * m) :
    Disc (fun c => P (σ c)) J (4*ε + 4*ε') As V := by
  have w0 (j) : 0 ≤ w j := by rw [hw]; exact Nat.cast_nonneg _
  let F := V.filter fun v => ¬ Deep J Y v
  let D := V.filter fun v => Deep J Y v
  have key {v} (hv : v ∈ F) : ind (v ∈ F) ≤ ind (v ∈ Us₀) + ind (v.1 = 1 ∧ Nr J₀ v) + ind (v ∈ Rp) + ind (Reg J J₀ Y v) * ind (v ∉ G₀ ∧ ∀ e ∈ M, v ∉ O e) := by
    have a1 := ind_nonneg (v ∈ Us₀)
    have a2 := ind_nonneg (v.1 = 1 ∧ Nr J₀ v)
    have a3 := ind_nonneg (v ∈ Rp)
    have a4 := mul_nonneg (ind_nonneg (Reg J J₀ Y v)) (ind_nonneg (v ∉ G₀ ∧ ∀ e ∈ M, v ∉ O e))
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    rw [ind_pos hv]
    rcases hV v h1 with h | h | h | ⟨h3, h4, h5, h6⟩
    · rw [ind_pos h] at a1 ⊢; linarith only [a2, a3, a4]
    · rw [ind_pos h] at a2 ⊢; linarith only [a1, a3, a4]
    · rw [ind_pos h] at a3 ⊢; linarith only [a1, a2, a4]
    · by_cases h7 : v.1 = 1 ∧ Nr J₀ v
      · rw [ind_pos h7] at a2 ⊢; linarith only [a1, a3, a4]
      · have h8 : Reg J J₀ Y v := by
          refine ⟨h5, h2, fun h8 => ?_⟩
          have hi : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by generalize v.1 = i; fin_cases i <;> simp
          rcases hi with hi | hi | hi
          · exact h5 hi
          · exact h7 ⟨hi, h8⟩
          · have h9 := h6 hi
            refine h2 (.inr ⟨hi, ?_⟩)
            unfold Nr at h8; omega
        rw [ind_pos h8, ind_pos (show v ∉ G₀ ∧ ∀ e ∈ M, v ∉ O e from ⟨h3, h4⟩), mul_one] at a4 ⊢; linarith only [a1, a2, a3]
  have key' (v) : ind (v ∈ F) ≤ ind (v ∈ Us₀) + ind (v.1 = 1 ∧ Nr J₀ v) + ind (v ∈ Rp) + ind (Reg J J₀ Y v) * ind (v ∉ G₀ ∧ ∀ e ∈ M, v ∉ O e) := by
    by_cases hv : v ∈ F
    · exact key hv
    · rw [ind_neg hv]
      have a1 := ind_nonneg (v ∈ Us₀)
      have a2 := ind_nonneg (v.1 = 1 ∧ Nr J₀ v)
      have a3 := ind_nonneg (v ∈ Rp)
      have a4 := mul_nonneg (ind_nonneg (Reg J J₀ Y v)) (ind_nonneg (v ∉ G₀ ∧ ∀ e ∈ M, v ∉ O e))
      linarith only [a1, a2, a3, a4]
  have f1 : (F.card : ℝ) ≤ 4*ε * J := by
    rw [card_ind]
    refine (sum_le_sum fun v _ => key' v).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← card_ind, ← card_ind]
    linarith only [n1, n2, n3, n4]
  have f2 : ∀ x, cen x ∈ As → tst (fun c => P (σ c)) F x ≤ 4*ε * J := fun x hx => by
    rw [tst_tw hw]
    refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (key' v) (tw_nonneg w0 v)).trans ?_
    simp only [mul_add, ← mul_assoc]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
    linarith only [t1 x hx, t2 x hx, t3 x hx, t4 x hx]
  have hDi (v) : ind (v ∈ D) ≤ ind (Deep J Y v) := ind_mono fun h => (mem_filter.1 h).2
  have d1 : (D.card : ℝ) ≤ ε' * m := by rw [card_ind]; exact (sum_le_sum fun v _ => hDi v).trans n5
  have d2 : ∀ x, cen x ∈ As → tst (fun c => P (σ c)) D x ≤ ε' * m := fun x hx => by
    rw [tst_tw hw]
    exact (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hDi v) (tw_nonneg w0 v)).trans (t5 x hx)
  exact ((Disc.flat f1 f2 (by positivity) (by omega)).union (Disc.deep (fun v hv => deep_dp hJm (mem_filter.1 hv).2) d1 d2 hε')).mono subset_rfl
    (fun v hv => by
      by_cases h : Deep J Y v
      · exact mem_union_right _ (mem_filter.2 ⟨hv, h⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hv, h⟩)) le_rfl

/-- Tests at the ends. -/
theorem Spr.ends {Us₀ : Finset (Nm m)} {cn : Fin T → Finset (Fin 4 × ℤ × ℤ)} {a b Rl Mt : ℝ} (h : Spr P w Us₀ cn a b Rl Mt) (x : Fin 4 × Fin (m+1)) :
    ∑ v, tw P w x v * ind (v.1 = 1 ∧ Nr J₀ v) ≤ 4 * (a + b * (3*J₀ : ℕ)) := by
  have h1 := h.wn (x:=x) J₀ 1 0
  have h2 := h.wn (x:=x) J₀ 1 (m + 1 - J₀)
  have h3 : ∑ v, tw P w x v * ind (v.1 = 1 ∧ Nr J₀ v) ≤ ∑ v, tw P w x v * ind (v.1 = 1 ∧ 0 ≤ v.2.val ∧ v.2.val < 0 + 3*J₀) +
      ∑ v, tw P w x v * ind (v.1 = 1 ∧ m + 1 - J₀ ≤ v.2.val ∧ v.2.val < m + 1 - J₀ + 3*J₀) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((ind_mono ?_).trans (ind_or _ _)) (tw_nonneg h.w0 v)
    rintro ⟨h4, h5⟩
    unfold Nr at h5
    have := v.2.2
    by_cases h6 : v.2.val < J₀
    · exact .inl ⟨h4, Nat.zero_le _, by omega⟩
    · exact .inr ⟨h4, by omega, by omega⟩
  linarith only [h1, h2, h3]

/-- Tests at deep objects. -/
theorem Spr.deeps {Us₀ : Finset (Nm m)} {cn : Fin T → Finset (Fin 4 × ℤ × ℤ)} {a b Rl Mt : ℝ} (h : Spr P w Us₀ cn a b Rl Mt) (x : Fin 4 × Fin (m+1)) (hYJ : 2*Y + 2 ≤ J) :
    ∑ v, tw P w x v * ind (Deep J Y v) ≤ 4 * (a + b * (3*J : ℕ)) := by
  have h1 := h.wn (x:=x) J 1 ((m - J - 2*Y)/2)
  have h2 := h.wn (x:=x) J 2 0
  have h3 : ∑ v, tw P w x v * ind (Deep J Y v) ≤ ∑ v, tw P w x v * ind (v.1 = 1 ∧ (m - J - 2*Y)/2 ≤ v.2.val ∧ v.2.val < (m - J - 2*Y)/2 + 3*J) +
      ∑ v, tw P w x v * ind (v.1 = 2 ∧ 0 ≤ v.2.val ∧ v.2.val < 0 + 3*J) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((ind_mono ?_).trans (ind_or _ _)) (tw_nonneg h.w0 v)
    have := v.2.2
    rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
    · exact .inl ⟨h4, by omega, by omega⟩
    · exact .inr ⟨h4, Nat.zero_le _, by omega⟩
  linarith only [h1, h2, h3]

theorem ends_card : ∑ v : Nm m, ind (v.1 = 1 ∧ Nr J₀ v) ≤ 2 * J₀ := by
  let S := univ.filter fun v : Nm m => v.1 = 1 ∧ Nr J₀ v
  have h1 : ∑ v : Nm m, ind (v.1 = 1 ∧ Nr J₀ v) = (S.card : ℝ) := by
    rw [card_ind]; exact sum_congr rfl fun v _ => by simp only [S, mem_filter, mem_univ, true_and]
  have h2 : S.card ≤ (range J₀ ∪ Ico (m+1-J₀) (m+1)).card := card_le_card_of_injOn (fun v => v.2.val) (fun v hv => by
    have h3 := (mem_filter.1 hv).2.2
    unfold Nr at h3
    dsimp only
    rw [mem_union, mem_range, mem_Ico]
    have := v.2.2
    omega) fun v hv u hu h => Prod.ext ((mem_filter.1 hv).2.1.trans (mem_filter.1 hu).2.1.symm) (Fin.ext h)
  have h3 : S.card ≤ 2 * J₀ := h2.trans ((card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]; omega))
  rw [h1]; exact_mod_cast h3

theorem deep_card (hYJ : 2*Y + 2 ≤ J) : ∑ v : Nm m, ind (Deep J Y v) ≤ 4 * J := by
  let S := univ.filter fun v : Nm m => Deep J Y v
  have h1 : ∑ v : Nm m, ind (Deep J Y v) = (S.card : ℝ) := by
    rw [card_ind]; exact sum_congr rfl fun v _ => by simp only [S, mem_filter, mem_univ, true_and]
  have h2 : S ⊆ ((Ico ((m - J - 2*Y)/2) ((m - J - 2*Y)/2 + 3*J)).image fun y => (ob 1 y : Nm m)) ∪ (range J).image fun d => ob 2 d := by
    intro v hv
    have h4 : v = ob v.1 v.2.val := (ob_fin _ _).symm
    have := v.2.2
    rw [mem_union, mem_image, mem_image]
    rcases (mem_filter.1 hv).2 with ⟨h3, h5⟩ | ⟨h3, h5⟩
    · exact .inl ⟨v.2.val, mem_Ico.2 ⟨by omega, by omega⟩, by rw [← h3]; exact h4.symm⟩
    · exact .inr ⟨v.2.val, mem_range.2 h5, by rw [← h3]; exact h4.symm⟩
  have h3 : S.card ≤ 4 * J := (card_le_card h2).trans ((card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by rw [Nat.card_Ico, card_range]; omega)))
  rw [h1]; exact_mod_cast h3

end LargeTrees.Place
