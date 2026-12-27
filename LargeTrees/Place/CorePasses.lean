import LargeTrees.Place.CoreTests

/-!
# The placed core passes the tests

`core_spr`: weights carried by sites with windows of size at least `c₂` turn the two bounds of `core_place` into `Spr`. `cnew_hx`: a test that asks about an unused object never meets
an object made by the site itself.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune LargeTrees.Rows Function
open scoped Classical

variable {m T : ℕ} {G : SimpleGraph (Fin (m+1))} {X₀ C : Finset (Fin (m+1))} {f₀ : Fin (m+1) → Fin (m+1)} {vt : Fin T → Fin (m+1)} {Bs : ℕ → Finset (Fin (m+1))}
  {g : Fin T → Fin (m+1)} {co : Fin T → Prop}

theorem cnew_card (h : COrd G X₀ C vt Bs) (j : Fin T) : (cnew G vt Bs f₀ j g).card ≤ 10 := by
  have h1 := h.prev j
  have h2 := card_biUnion_le_card_mul (previous G (Bs j.val) (vt j)) (fun p => lobs ((clab vt f₀ g p).val : ℤ)) 4 fun p _ => lobs_card _
  have h3 : ({(0, 1, 0), (1, 2, 0)} : Finset (Fin 4 × ℤ × ℤ)).card ≤ 2 := card_le_two
  have h4 := card_union_le ({(0, 1, 0), (1, 2, 0)} : Finset (Fin 4 × ℤ × ℤ)) ((previous G (Bs j.val) (vt j)).biUnion fun p => lobs ((clab vt f₀ g p).val : ℤ))
  show (_ ∪ _ : Finset (Fin 4 × ℤ × ℤ)).card ≤ 10
  omega

/-- **From the core placement to the tests.** -/
theorem core_spr (h : COrd G X₀ C vt Bs) {P : Fin T → Fin (m+1)} {w : Fin T → ℝ} {cw : Fin T → ℝ} {W M R c₂ : ℝ} (hw : ∀ j, 0 ≤ w j) (hc₂ : 0 < c₂) (hco : ∀ j, w j ≠ 0 → c₂ ≤ if co j then ((m+1 : ℕ) : ℝ) else cw j) (hM : ∑ j, w j ≤ M) (hW : 0 ≤ W)
    (hwin : ∀ y : Wy m, ∑ j, w j * ind (P j ∈ wdw y) ≤ W + 2 * ∑ j, w j * ((y.2.val : ℝ) / (if co j then ((m+1 : ℕ) : ℝ) else cw j)))
    (hrel : ∀ (i : Fin 3) (α be t : ℤ), (α = 1 ∨ α = 2) → be ∈ Bes →
      ∑ j, w j * ind (∃ o ∈ Uo G C (clab vt f₀ g), o.1 = i ∧ α * (o.2.val : ℤ) + be * ((P j).val : ℤ) = t) ≤ R + ∑ j, w j * ind (own G vt Bs f₀ g j (tg i α) be t)) :
    Spr P w (Uo G C (clab vt f₀ g)) (fun j => cnew G vt Bs f₀ j g) W (2 * M / c₂) R M := by
  have hM0 : 0 ≤ M := (sum_nonneg fun j _ => hw j).trans hM
  refine ⟨hw, hM, hW, by positivity, fun A n => ?_, hrel, cnew_card h⟩
  let y : Wy m := (⟨min A.toNat m, by omega⟩, ⟨min n (m+1), by omega⟩)
  have h1 : ∑ j, w j * ind (A ≤ ((P j).val : ℤ) ∧ ((P j).val : ℤ) < A + n) ≤ ∑ j, w j * ind (P j ∈ wdw y) := by
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ind_mono fun ⟨h2, h3⟩ => mem_filter.2 ⟨mem_univ _, ?_, ?_⟩) (hw j)
    · show min A.toNat m ≤ (P j).val
      have := (P j).isLt
      omega
    · show (P j).val < min A.toNat m + min n (m+1)
      have := (P j).isLt
      omega
  have h2 : ∑ j, w j * ((y.2.val : ℝ) / (if co j then ((m+1 : ℕ) : ℝ) else cw j)) ≤ M * ((n : ℝ) / c₂) := by
    refine le_trans (sum_le_sum (g:=fun j => w j * ((n : ℝ) / c₂)) fun j _ => ?_) ?_
    · by_cases hj : w j = 0
      · simp only [hj, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast (min_le_left n (m+1) : min n (m+1) ≤ n)) hc₂ (hco j hj)) (hw j)
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hM (by positivity)
  refine h1.trans ((hwin y).trans ?_)
  have h3 : 2 * M / c₂ * n = 2 * (M * ((n : ℝ) / c₂)) := by ring
  rw [h3]
  linarith only [h2]

/-- **Unused objects.** -/
theorem cnew_hx (h : COrd G X₀ C vt Bs) {x : Fin 4 × Fin (m+1)} (hx : cen x ∉ Uo G C (clab vt f₀ g)) (hx0 : cen x ≠ ((2 : Fin 3), (0 : Fin (m+1)))) :
    ∀ j, ∀ n ∈ cnew G vt Bs f₀ j g, ∀ l ∈ lns x, ¬ (n.1 = tg (knd x) 1 ∧ n.2.1 = l.1 ∧ n.2.2 = l.2) := by
  rintro j n hn l hl ⟨h1, h2, h3⟩
  have hn' : (n = (0, 1, 0) ∨ n = (1, 2, 0)) ∨ ∃ p ∈ C, n ∈ lobs ((clab vt f₀ g p).val : ℤ) := by
    rcases mem_union.1 hn with hn | hn
    · exact .inl ((mem_insert.1 hn).imp id mem_singleton.1)
    · obtain ⟨p, hp, hn⟩ := mem_biUnion.1 hn
      exact .inr ⟨p, h.sub j.2.le (mem_inter.1 hp).1, hn⟩
  obtain ⟨i, y⟩ := x
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · -- the length to the label `y`
    have ht : tg (knd ((0 : Fin 4), y)) 1 = 2 := by simp [knd, tg]
    rw [ht] at h1
    rcases hn' with (rfl | rfl) | ⟨p, hp, hn⟩
    · exact absurd h1 (show ¬ (0 : Fin 4) = 2 by decide)
    · exact absurd h1 (show ¬ (1 : Fin 4) = 2 by decide)
    · refine hx ?_
      rw [cen0]
      refine mem_filter.2 ⟨mem_univ _, .inl ⟨rfl, mem_image.2 ⟨p, hp, Fin.ext ?_⟩⟩⟩
      simp only [lobs, mem_insert, mem_singleton] at hn
      simp only [lns, if_true, mem_insert, mem_singleton] at hl
      show (clab vt f₀ g p).val = y.val
      rcases hn with rfl | rfl | rfl | rfl <;> rcases hl with rfl | rfl <;> dsimp only at h1 h2 h3
      · omega
      · omega
      · omega
      · omega
      all_goals exact absurd h1 (show ¬ (3 : Fin 4) = 2 by decide)
  all_goals
    rcases hn' with (rfl | rfl) | ⟨p, hp, hn⟩
  · have hl : l = (1, (y.val : ℤ)) := by simpa [lns] using hl
    subst hl
    exact hx0 (cen1.trans (Prod.ext rfl (Fin.ext (by dsimp only at h3; show y.val = 0; omega))))
  · exact absurd h1 (by simp [knd, tg])
  · simp only [lobs, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact absurd h1 (by simp [knd, tg])
  · have hl : l = (1, -(y.val : ℤ)) := by simpa [lns] using hl
    subst hl
    exact hx0 (cen2.trans (Prod.ext rfl (Fin.ext (by dsimp only at h3; show y.val = 0; omega))))
  · exact absurd h1 (by simp [knd, tg])
  · simp only [lobs, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact absurd h1 (by simp [knd, tg])
  · have hl : l = (2, -(y.val : ℤ)) := by simpa [lns] using hl
    subst hl
    exact absurd h2 (by norm_num)
  · exact absurd h1 (by simp [knd, tg])
  · simp only [lobs, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact absurd h1 (by simp [knd, tg])

end LargeTrees.Place
