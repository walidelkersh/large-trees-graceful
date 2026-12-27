import LargeTrees.Rows.Jobs
import LargeTrees.Rows.Medium.PotentialSpread

/-!
# Spread on lengths and copies
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)}

/-- Total value of a potential on the rows inside `I`. -/
def Sg (u : C → Fin (m+1)) (I : Finset (Md C m)) (pot : Md C m → ℝ) : ℝ := ∑ e ∈ rowsM u I, |tot pot e|

/-- What the set `I` of ordinary objects must satisfy. -/
structure MFull (u : C → Fin (m+1)) (I : Finset (Md C m)) (M g W : ℝ) : Prop where
  copies : ((univ.filter fun c : C => pc c ∈ I).card : ℝ) ≤ M
  lab : ∀ pot : Md C m → ℝ, ∀ A : Finset (Fin (m+1)), (∀ s ∈ A, lb s ∈ I) → (∀ s ∈ A, ∀ t ∈ A, s.val % 2 = t.val % 2) →
    ∑ s ∈ A, ∑ t ∈ A, |pot (lb s) - pot (lb t)| ≤ W * Sg u I pot
  len : ∀ d d' : Fin (m+1), ln d ∈ I → ln d' ∈ I → d.val % 2 = d'.val % 2 → g ≤ ((univ.filter fun c : C => pc c ∈ I ∧
    ((u c).val + d.val ≤ m ∧ lb (pl (u c) d) ∈ I) ∧ (u c).val + d'.val ≤ m ∧ lb (pl (u c) d') ∈ I).card : ℝ)
  cop : ∀ c : C, pc c ∈ I → ∀ b : ℕ, b < 2 → g ≤ ((univ.filter fun y : Fin (m+1) => lb y ∈ I ∧ ln (dst y (u c)) ∈ I ∧ y.val % 2 = b).card : ℝ)

variable {I : Finset (Md C m)} {M g W : ℝ}

theorem Sg_nonneg (pot : Md C m → ℝ) : 0 ≤ Sg u I pot := sum_nonneg fun _ _ => abs_nonneg _

/-- Rows of a length and a copy. -/
theorem sum_psi_pl (pot : Md C m → ℝ) :
    ∑ c : C, ∑ d : Fin (m+1), (if (u c).val + d.val ≤ m then psi u I pot (pl (u c) d) c else 0) ≤ Sg u I pot := by
  refine (sum_le_sum fun c _ => ?_).trans (sum_psi I pot)
  rw [← sum_filter]
  have hi : Set.InjOn (fun d => pl (u c) d) (univ.filter fun d : Fin (m+1) => (u c).val + d.val ≤ m) := by
    intro d hd d' hd' h
    have h1 := (mem_filter.1 (mem_coe.1 hd)).2
    have h2 := (mem_filter.1 (mem_coe.1 hd')).2
    have h3 := congrArg Fin.val h
    simp only [pl] at h3
    exact Fin.ext (by omega)
  rw [← sum_image (f:=fun x => psi u I pot x c) hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => psi_nonneg _ _ _ _

theorem dst_pl {a d : Fin (m+1)} (h : a.val + d.val ≤ m) : dst (pl a d) a = d := Fin.ext (by simp only [dst, pl]; omega)

theorem psi_eq (pot : Md C m → ℝ) {x : Fin (m+1)} {c : C} (h0 : pc c ∈ I) (h1 : lb x ∈ I) (h2 : ln (dst x (u c)) ∈ I) :
    psi u I pot x c = |pot (pc c) + pot (lb x) + pot (ln (dst x (u c)))| := by
  unfold psi; rw [if_pos (rw'_mem h0 h1 h2)]; rfl

/-- **Lengths of one parity.** -/
theorem MFull.len_spread (h : MFull u I M g W) (hg : 0 < g) (pot : Md C m → ℝ) {D : Finset (Fin (m+1))} (hD : ∀ d ∈ D, ln d ∈ I)
    (hp : ∀ d ∈ D, ∀ d' ∈ D, d.val % 2 = d'.val % 2) :
    ∑ d ∈ D, ∑ d' ∈ D, |pot (ln d) - pot (ln d')| ≤ (2 * ((m+1 : ℕ) : ℝ) + M * W) / g * Sg u I pot := by
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have hDc : (D.card : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by
    have := card_le_univ D
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  let K : Finset C := univ.filter fun c => pc c ∈ I
  let good (c : C) (d : Fin (m+1)) : Prop := (u c).val + d.val ≤ m ∧ lb (pl (u c) d) ∈ I
  let ρ (c : C) (d : Fin (m+1)) : ℝ := if (u c).val + d.val ≤ m then psi u I pot (pl (u c) d) c else 0
  have hρ (c d) : 0 ≤ ρ c d := by dsimp only [ρ]; split; exact psi_nonneg _ _ _ _; exact le_rfl
  have hρs : ∑ c ∈ K, ∑ d ∈ D, ρ c d ≤ Sg u I pot :=
    ((sum_le_sum fun c _ => sum_le_sum_of_subset_of_nonneg (subset_univ D) fun d _ _ => hρ c d).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ K) fun c _ _ => sum_nonneg fun d _ => hρ c d)).trans (sum_psi_pl pot)
  have h1 (d) (hd : d ∈ D) (d') (hd' : d' ∈ D) : g * |pot (ln d) - pot (ln d')| ≤
      ∑ c ∈ K, (ρ c d + ρ c d' + if good c d ∧ good c d' then |pot (lb (pl (u c) d)) - pot (lb (pl (u c) d'))| else 0) := by
    refine (mul_le_mul_of_nonneg_right (h.len d d' (hD d hd) (hD d' hd') (hp d hd d' hd')) (abs_nonneg _)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    have h2 : (univ.filter fun c : C => pc c ∈ I ∧ ((u c).val + d.val ≤ m ∧ lb (pl (u c) d) ∈ I) ∧ (u c).val + d'.val ≤ m ∧ lb (pl (u c) d') ∈ I) ⊆ K :=
      fun c hc => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.1⟩
    refine (sum_le_sum fun c hc => ?_).trans (sum_le_sum_of_subset_of_nonneg h2 fun c _ _ =>
      add_nonneg (add_nonneg (hρ c d) (hρ c d')) (by split; exact abs_nonneg _; exact le_rfl))
    obtain ⟨-, h3, h4, h5⟩ := mem_filter.1 hc
    have e1 := dst_pl h4.1
    have e2 := dst_pl h5.1
    rw [if_pos (show good c d ∧ good c d' from ⟨h4, h5⟩)]
    dsimp only [ρ]
    rw [if_pos h4.1, if_pos h5.1, psi_eq pot h3 h4.2 (by rw [e1]; exact hD d hd), psi_eq pot h3 h5.2 (by rw [e2]; exact hD d' hd'), e1, e2]
    have h6 : pot (ln d) - pot (ln d') = (pot (pc c) + pot (lb (pl (u c) d)) + pot (ln d)) - (pot (pc c) + pot (lb (pl (u c) d')) + pot (ln d')) -
      (pot (lb (pl (u c) d)) - pot (lb (pl (u c) d'))) := by ring
    rw [h6]
    exact (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
  have h2 (c : C) : ∑ d ∈ D, ∑ d' ∈ D, (if good c d ∧ good c d' then |pot (lb (pl (u c) d)) - pot (lb (pl (u c) d'))| else 0) ≤ W * Sg u I pot := by
    let D' := D.filter (good c)
    have hi : Set.InjOn (fun d => pl (u c) d) D' := by
      intro d hd d' hd' h
      have h1 := (mem_filter.1 (mem_coe.1 hd)).2.1
      have h2 := (mem_filter.1 (mem_coe.1 hd')).2.1
      have h3 := congrArg Fin.val h
      simp only [pl] at h3
      exact Fin.ext (by omega)
    have h3 : ∑ d ∈ D, ∑ d' ∈ D, (if good c d ∧ good c d' then |pot (lb (pl (u c) d)) - pot (lb (pl (u c) d'))| else 0) =
        ∑ s ∈ D'.image (fun d => pl (u c) d), ∑ t ∈ D'.image (fun d => pl (u c) d), |pot (lb s) - pot (lb t)| := by
      rw [sum_image hi, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases h4 : good c d
      · rw [if_pos h4, sum_image hi, sum_filter]
        refine sum_congr rfl fun d' _ => ?_
        by_cases h5 : good c d'
        · rw [if_pos ⟨h4, h5⟩, if_pos h5]
        · rw [if_neg fun h6 => h5 h6.2, if_neg h5]
      · rw [if_neg h4]
        exact sum_eq_zero fun d' _ => if_neg fun h5 => h4 h5.1
    rw [h3]
    refine h.lab pot _ (fun s hs => ?_) fun s hs t ht => ?_
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hs
      exact (mem_filter.1 hd).2.2
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hs
      obtain ⟨d', hd', rfl⟩ := mem_image.1 ht
      obtain ⟨a1, a2, -⟩ := mem_filter.1 hd
      obtain ⟨b1, b2, -⟩ := mem_filter.1 hd'
      have := hp d a1 d' b1
      simp only [pl]
      omega
  have hS := Sg_nonneg (u:=u) (I:=I) pot
  have hW : 0 ≤ W * Sg u I pot := (h.lab pot ∅ (by simp) (by simp)).trans' (by simp)
  rw [div_mul_eq_mul_div, le_div_iff₀ hg, mul_comm, mul_sum]
  calc _ = ∑ d ∈ D, ∑ d' ∈ D, g * |pot (ln d) - pot (ln d')| := sum_congr rfl fun d _ => mul_sum _ _ _
    _ ≤ ∑ d ∈ D, ∑ d' ∈ D, ∑ c ∈ K, (ρ c d + ρ c d' + if good c d ∧ good c d' then |pot (lb (pl (u c) d)) - pot (lb (pl (u c) d'))| else 0) :=
        sum_le_sum fun d hd => sum_le_sum fun d' hd' => h1 d hd d' hd'
    _ = ∑ c ∈ K, (∑ d ∈ D, ∑ d' ∈ D, ρ c d + ∑ d ∈ D, ∑ d' ∈ D, ρ c d' +
          ∑ d ∈ D, ∑ d' ∈ D, if good c d ∧ good c d' then |pot (lb (pl (u c) d)) - pot (lb (pl (u c) d'))| else 0) := by
        have h5 (d) : ∑ d' ∈ D, ∑ c ∈ K, (ρ c d + ρ c d' + if good c d ∧ good c d' then |pot (lb (pl (u c) d)) - pot (lb (pl (u c) d'))| else 0) =
          ∑ c ∈ K, ∑ d' ∈ D, (ρ c d + ρ c d' + if good c d ∧ good c d' then |pot (lb (pl (u c) d)) - pot (lb (pl (u c) d'))| else 0) := sum_comm
        rw [sum_congr rfl fun d _ => h5 d, sum_comm]
        simp only [sum_add_distrib]
    _ ≤ ∑ c ∈ K, (D.card * ∑ d ∈ D, ρ c d + D.card * ∑ d ∈ D, ρ c d + W * Sg u I pot) := sum_le_sum fun c _ => by
        refine add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) (h2 c)
        · simp only [sum_const, nsmul_eq_mul, mul_sum]
        · rw [sum_const, nsmul_eq_mul]
    _ = 2 * D.card * ∑ c ∈ K, ∑ d ∈ D, ρ c d + K.card * (W * Sg u I pot) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * ((m+1 : ℕ) : ℝ) * Sg u I pot + M * (W * Sg u I pot) := add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hDc zero_le_two) hρs (sum_nonneg fun c _ => sum_nonneg fun d _ => hρ c d) (by positivity))
        (mul_le_mul_of_nonneg_right h.copies hW)
    _ = _ := by ring

end LargeTrees.Rows
