import LargeTrees.Rows.Medium.Draw

/-!
# A typical draw of positions and colours

Everything the tiling of a medium pile needs from the draw, with high probability.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour
open scoped Classical

/-- Sizes for the paths. -/
theorem size_ex {l : ℕ} (hl : 3 ≤ l) : ∃ β : ℝ, 0 < β ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (r : ℕ) (lo hi Δ : ℤ), β * ((m+1 : ℕ) : ℝ) ≤ r ∧ Size m l r lo hi Δ := by
  obtain ⟨k, hk⟩ : ∃ k, k = 15 * l + 61 := ⟨_, rfl⟩
  have hk0 : 0 < k := by omega
  have hl0 : 0 < l := by omega
  have hkl : 0 < k * l := Nat.mul_pos hk0 hl0
  have hD : 0 < 200 * (k * l) := by positivity
  have hE : (0:ℝ) < ((400 * (k * l) : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  refine ⟨1 / (400 * (k * l) : ℕ), one_div_pos.2 hE, 800 * (k * l) + 200 * k, fun m hm => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = m / (200 * (k * l)) := ⟨_, rfl⟩
  have h1 : r * (200 * (k * l)) ≤ m := by rw [hr]; exact Nat.div_mul_le_self _ _
  have h2 : m < (r+1) * (200 * (k * l)) := by rw [hr, mul_comm]; exact Nat.lt_mul_div_succ m hD
  refine ⟨r, 9 * m / 25, 33 * m / 50, 8 * ((l * r : ℕ) : ℤ) + 1, ?_, ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hE]
    have : m + 1 ≤ 400 * (k * l) * r := by nlinarith only [h2, hm]
    exact_mod_cast this
  · obtain ⟨A, hA⟩ : ∃ A : ℕ, A = l * r := ⟨_, rfl⟩
    have h3 : 200 * (k * A) ≤ m := by rw [hA]; linarith only [h1, show r * (200 * (k * l)) = 200 * (k * (l * r)) by ring]
    have h4 : A ≤ k * A := Nat.le_mul_of_pos_left _ (by omega)
    have h5 : 61 ≤ k := by omega
    have h6 : 61 * A ≤ k * A := Nat.mul_le_mul_right _ h5
    have h7 : 200 * k ≤ m := by omega
    rw [← hA]
    refine ⟨hl, by omega, by omega, by omega, by omega, ?_⟩
    rw [← hk]
    have h8 : ((k : ℕ) : ℤ) * (4 * (8 * (A : ℤ) + 1) + 1) = 32 * ((k * A : ℕ) : ℤ) + 5 * k := by push_cast; ring
    rw [h8]
    omega

variable {C : Type} [Fintype C] {m : ℕ}

/-- **What a typical draw satisfies.** -/
structure Typ (m J : ℕ) (q τ K : ℝ) (pd : ℕ → ℝ) (p : Nm m → ℝ) (u : C → Fin (m+1)) (θ : C → ℝ) (Gc : ℕ → Finset C) (l p' r : ℕ) (lo hi Δ : ℤ)
    (cl c₁ ε c₀ O : ℝ) (G : Finset (Nm m)) : Prop where
  load : MLoad m J q τ (1 + (2*K+5)*τ^2) pd p ((10*K+24)*τ^2) O (oc u) G
  up : ∀ s, T (wt m J q τ (1 + (2*K+5)*τ^2) pd) s G ≤ 1 - 2*τ^2
  list : MList u J (Gc (2*l)) cl univ G
  cen : Centres u θ Gc (2*l+1) p' l r ε c₀
  upp : Upp u θ Gc (2*l+1) p'
  k₀ : Keeps u θ (fun j => Gc (0+j)) l r lo hi Δ c₁ univ G
  k₁ : Keeps u θ (fun j => Gc (l+j)) l r lo hi Δ c₁ univ G
  mass : ∀ k : ℕ, J ≤ 3 * k → ((univ.filter fun c => (u c).val ≤ 2 * k).card : ℝ) ≤ 6 * k
  edge : ∀ d : Fin (m+1), ∑ c, ∑ y : Fin (m+1), (if dst y (u c) = d ∧ 1 ≤ y.val then 1 - EL (wt m J q τ (1 + (2*K+5)*τ^2) pd) p (1, y) + 3*τ^2 else 0) ≤
    (22*K+55)*τ^2*m

theorem ks_univ {I : Type} [Fintype I] [DecidableEq I] (σ : C → I) (a : I → Fin (m+1)) : occ (ks σ univ) a = oc fun c => a (σ c) := by
  funext w
  rw [occ_ks]
  unfold oc cps
  congr 2
  ext c; simp

theorem ks_fun {I : Type} [Fintype I] [DecidableEq I] (σ : C → I) (a : I → Fin (m+1)) (F : Fin (m+1) → ℝ) :
    ∑ w, occ (ks σ univ) a w * F w = ∑ c, F (a (σ c)) := by
  rw [ks_univ]
  unfold oc
  have h (w : Fin (m+1)) : ((univ.filter fun c => a (σ c) = w).card : ℝ) * F w = ∑ c, if a (σ c) = w then F w else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => by rw [sum_ite_eq, if_pos (mem_univ _)]

theorem two_at (y d : Fin (m+1)) : (univ.filter fun w : Fin (m+1) => dst y w = d).card ≤ 2 := by
  refine (card_le_card (t:=({pl y d, mi y d} : Finset (Fin (m+1)))) fun w hw => ?_).trans card_le_two
  have h2 := congrArg Fin.val (mem_filter.1 hw).2
  simp only [dst] at h2
  have := w.2
  rw [mem_insert, mem_singleton]
  by_cases h3 : w.val < y.val
  · right; exact Fin.ext (by simp only [mi]; omega)
  · left; exact Fin.ext (by simp only [pl]; omega)

theorem two_lab' (w d : Fin (m+1)) : (univ.filter fun y : Fin (m+1) => dst y w = d).card ≤ 2 := by
  refine (card_le_card (t:=({pl w d, mi w d} : Finset (Fin (m+1)))) fun y hy => ?_).trans card_le_two
  rw [mem_insert, mem_singleton]
  rcases dst_cases (mem_filter.1 hy).2 with ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact .inl h
  · exact .inr h

/-- An event of the first stage. -/
theorem prob_fst {A B : Type} [Fintype A] [Fintype B] (p : Law A) (q : Law B) {V : A → Prop} {ε₁ : ℝ} (h : prob p (fun x => ¬ V x) ≤ ε₁) :
    prob (Place.both p q) (fun z => ¬ V z.1) ≤ ε₁ :=
  (prob_both p q (V:=V) le_rfl h fun x hx => by
    rw [Place.prob_eq]; simp only [hx, not_true_eq_false, if_false]; exact (constant q 0).le).trans (add_zero _).le

/-- An event of the second stage. -/
theorem prob_snd {A B : Type} [Fintype A] [Fintype B] (p : Law A) (q : Law B) {V : B → Prop} {ε₁ : ℝ} (h0 : 0 ≤ ε₁) (h : prob q (fun x => ¬ V x) ≤ ε₁) :
    prob (Place.both p q) (fun z => ¬ V z.2) ≤ ε₁ :=
  (prob_both p q (V:=fun _ => True) h0 (by rw [Place.prob_eq]; simp only [not_true_eq_false, if_false]; exact (constant p 0).le) fun _ _ => h).trans (zero_add _).le

theorem sum_edge {δ : Fin (m+1) → ℝ} (h0 : ∀ y, 1 ≤ y.val → 0 ≤ δ y) (h1 : ∀ y, 1 ≤ y.val → δ y ≤ 4) (d : Fin (m+1)) :
    (∀ w, 0 ≤ (∑ y : Fin (m+1), if dst y w = d ∧ 1 ≤ y.val then δ y else 0) ∧ (∑ y : Fin (m+1), if dst y w = d ∧ 1 ≤ y.val then δ y else 0) ≤ 8) ∧
      ∑ w, (∑ y : Fin (m+1), if dst y w = d ∧ 1 ≤ y.val then δ y else 0) ≤ 2 * ∑ y : Fin (m+1), if 1 ≤ y.val then δ y else 0 := by
  have hn (y w : Fin (m+1)) : 0 ≤ if dst y w = d ∧ 1 ≤ y.val then δ y else 0 := by
    split
    · next h => exact h0 y h.2
    · exact le_rfl
  refine ⟨fun w => ⟨sum_nonneg fun y _ => hn y w, ?_⟩, ?_⟩
  · calc _ ≤ ∑ y : Fin (m+1), (if dst y w = d then (4:ℝ) else 0) := sum_le_sum fun y _ => by
          split
          · next h => rw [if_pos h.1]; exact h1 y h.2
          · split <;> norm_num
      _ = ((univ.filter fun y : Fin (m+1) => dst y w = d).card : ℝ) * 4 := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ 2 * 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast two_lab' w d) (by norm_num)
      _ = 8 := by norm_num
  · rw [sum_comm, mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : 1 ≤ y.val
    · rw [if_pos hy]
      calc _ = ((univ.filter fun w : Fin (m+1) => dst y w = d).card : ℝ) * δ y := by
            rw [← nsmul_eq_mul, ← sum_const, sum_filter]
            exact sum_congr rfl fun w _ => if_congr (and_iff_left hy) rfl rfl
        _ ≤ 2 * δ y := mul_le_mul_of_nonneg_right (by exact_mod_cast two_at y d) (h0 y hy)
    · rw [if_neg hy, mul_zero]
      exact (sum_eq_zero fun w _ => if_neg fun h => hy h.2).le

end LargeTrees.Rows
