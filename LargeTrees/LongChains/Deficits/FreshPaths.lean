import LargeTrees.LongChains.Colouring.ConflictThinning
import LargeTrees.LongChains.Gadgets.LengthSwaps
import LargeTrees.Place.Offsets

/-!
# Classes 3/4: exact corrections inside fresh paths

A fresh path has independent uniform labels on `[0,20n)` inside. A bounded density factor changes its label load by any small zero-sum function
(reweighting vertex 3 while its neighbours are central), and its lengths `≤ 16n` by any small zero-sum function (swaps at the edges 6–7, 10–11).
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset Function RandomTree.Colour
open scoped Classical

section tools
variable {I A : Type} [Fintype A] [Fintype I] [DecidableEq I]

/-- Integrate one coordinate last. -/
theorem mean_out (P : I → Law A) (i : I) (H : A → (I → A) → ℝ) (h : ∀ a ω x, H a (update ω i x) = H a ω) :
    mean (product P) (fun ω => H (ω i) ω) = mean (P i) fun a => mean (product P) (H a) := by
  rw [← resample P i (fun ω => H (ω i) ω)]
  simp only [update_self, h]
  exact exchange _ _ _

theorem mean_quad (P : I → Law A) {i j k l : I} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (g : A → A → A → A → ℝ) :
    mean (product P) (fun ω => g (ω i) (ω j) (ω k) (ω l)) = mean (P i) fun a => mean (P j) fun b => mean (P k) fun c => mean (P l) fun d => g a b c d := by
  refine (mean_out P i (fun a ω => g a (ω j) (ω k) (ω l)) fun a ω x => by beta_reduce; rw [update_of_ne hij.symm, update_of_ne hik.symm, update_of_ne hil.symm]).trans (congrArg _ (funext fun a => ?_))
  refine (mean_out P j (fun b ω => g a b (ω k) (ω l)) fun b ω x => by beta_reduce; rw [update_of_ne hjk.symm, update_of_ne hjl.symm]).trans (congrArg _ (funext fun b => ?_))
  refine (mean_out P k (fun c ω => g a b c (ω l)) fun c ω x => by beta_reduce; rw [update_of_ne hkl.symm]).trans (congrArg _ (funext fun c => ?_))
  exact mean_coord P l _

/-- A factor of mean zero, independent of the rest. -/
theorem mean_zero (P : I → Law A) {F R : (I → A) → ℝ} {a b : Finset I} (hF : Depends a F) (hR : Depends b R) (hd : Disjoint a b) (h0 : mean (product P) F = 0) :
    mean (product P) (fun ω => F ω * R ω) = 0 := by rw [Round.mean_mul_indep P hF hR hd, h0, zero_mul]

theorem mean_unif {M : ℕ} (hM : 0 < M) (F : ℕ → ℝ) : mean (Place.unif M hM) (fun a => F a) = (∑ x ∈ range M, F x) / M := by
  simp only [mean, Place.unif, ← mul_sum, Fin.sum_univ_eq_sum_range F M]; ring

end tools

namespace Fresh
variable {n q : ℕ}

/-- Position `j` of a path with `q+14` vertices. -/
def vt (q j : ℕ) (h : j < q + 14) : Fin (q+14) := ⟨j, h⟩

theorem vt_ne {i j : ℕ} {h : i < q+14} {h' : j < q+14} (hij : i ≠ j) : vt q i h ≠ vt q j h' := fun e => hij (Fin.mk.inj e)

/-- The central indicator, normalized. -/
def cen (n x : ℕ) : ℝ := if 6*n ≤ x ∧ x < 14*n then 5/2 else 0

theorem sum_cen (n : ℕ) : ∑ x ∈ range (20*n), cen n x = 20*n := by
  have h : (range (20*n)).filter (fun x => 6*n ≤ x ∧ x < 14*n) = Ico (6*n) (14*n) := by ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  simp only [cen]
  rw [← sum_filter, h, sum_const, Nat.card_Ico, nsmul_eq_mul, show 14*n - 6*n = 8*n by omega]; push_cast; ring

theorem cen_nn (n x : ℕ) : 0 ≤ cen n x := by unfold cen; split <;> norm_num
theorem cen_le (n x : ℕ) : cen n x ≤ 5/2 := by unfold cen; split <;> norm_num

def GU (n q : ℕ) (U : ℕ → ℝ) (ω : Fin (q+14) → Fin (20*n)) : ℝ := U (ω (vt q 3 (by omega))) * (cen n (ω (vt q 2 (by omega))) * cen n (ω (vt q 4 (by omega))))

def Gg (n q : ℕ) (g : Quad → ℝ) (ω : Fin (q+14) → Fin (20*n)) : ℝ :=
  (20*n)^4 * g ((ω (vt q 6 (by omega)) : ℕ), (ω (vt q 7 (by omega)) : ℕ), (ω (vt q 10 (by omega)) : ℕ), (ω (vt q 11 (by omega)) : ℕ))

/-- The central average is one. -/
theorem cen_avg (hM : 0 < 20*n) : (∑ x ∈ range (20*n), cen n x) / (20*n) = 1 := by rw [sum_cen]; exact div_self (by exact_mod_cast hM.ne')

variable (hM : 0 < 20*n) (P : Fin (q+14) → Law (Fin (20*n))) (hP : ∀ j : Fin (q+14), 1 ≤ j.1 → j.1 ≤ q+12 → P j = Place.unif (20*n) hM)
include hP

theorem mean_at (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ q+12) (F : ℕ → ℝ) : mean (P (vt q j (by omega))) (fun a => F a) = (∑ x ∈ range (20*n), F x) / (20*n) := by
  rw [hP _ h1 h2, mean_unif]; push_cast; rfl

/-- The factor `GU` only sees vertex 3. -/
theorem GU_zero {U : ℕ → ℝ} (hU : ∑ x ∈ range (20*n), U x = 0) {R : (Fin (q+14) → Fin (20*n)) → ℝ} {b : Finset (Fin (q+14))} (hR : Depends b R) (hb : vt q 3 (by omega) ∉ b) :
    mean (product P) (fun ω => GU n q U ω * R ω) = 0 := by
  have h : ∀ ω : Fin (q+14) → Fin (20*n), GU n q U ω * R ω = U (ω (vt q 3 (by omega))) * (cen n (ω (vt q 2 (by omega))) * cen n (ω (vt q 4 (by omega))) * R ω) := fun ω => by unfold GU; ring
  simp only [h]
  refine mean_zero P (F := fun ω => U (ω (vt q 3 (by omega)))) (a := {vt q 3 (by omega)}) (b := insert (vt q 2 (by omega)) (insert (vt q 4 (by omega)) b))
    (fun x y hxy => by simp only [hxy _ (mem_singleton_self _)])
    (fun x y hxy => by
      simp only [hxy _ (mem_insert_self _ _), hxy _ (mem_insert_of_mem (mem_insert_self _ _)), hR x y fun i hi => hxy i (mem_insert_of_mem (mem_insert_of_mem hi))]) ?_ ?_
  · rw [disjoint_singleton_left, mem_insert, mem_insert]
    rintro (h | h | h)
    · exact vt_ne (by omega) h
    · exact vt_ne (by omega) h
    · exact hb h
  · rw [mean_coord P (vt q 3 (by omega)) fun a => U a, mean_at hM P hP 3 (by omega) (by omega), hU, zero_div]

theorem mean_24 (F F' : ℕ → ℝ) : mean (product P) (fun ω => F (ω (vt q 2 (by omega))) * F' (ω (vt q 4 (by omega)))) = (∑ x ∈ range (20*n), F x) / (20*n) * ((∑ x ∈ range (20*n), F' x) / (20*n)) := by
  rw [Round.mean_mul_indep P (F := fun ω => F (ω (vt q 2 (by omega)))) (G := fun ω => F' (ω (vt q 4 (by omega)))) (a := {vt q 2 (by omega)}) (b := {vt q 4 (by omega)})
    (fun x y hxy => by simp only [hxy _ (mem_singleton_self _)]) (fun x y hxy => by simp only [hxy _ (mem_singleton_self _)]) (disjoint_singleton.2 (vt_ne (by omega))),
    mean_coord P (vt q 2 (by omega)) fun a => F a, mean_coord P (vt q 4 (by omega)) fun a => F' a, mean_at hM P hP 2 (by omega) (by omega), mean_at hM P hP 4 (by omega) (by omega)]

/-- Vertex 3 integrated last. -/
theorem mean_U3 (U : ℕ → ℝ) (F F' : ℕ → ℕ → ℝ) :
    mean (product P) (fun ω => U (ω (vt q 3 (by omega))) * (F (ω (vt q 3 (by omega))) (ω (vt q 2 (by omega))) * F' (ω (vt q 3 (by omega))) (ω (vt q 4 (by omega))))) =
      (∑ y ∈ range (20*n), U y * ((∑ x ∈ range (20*n), F y x) / (20*n) * ((∑ x ∈ range (20*n), F' y x) / (20*n)))) / (20*n) := by
  refine (mean_out P (vt q 3 (by omega)) (fun a ω => U a * (F a (ω (vt q 2 (by omega))) * F' a (ω (vt q 4 (by omega))))) fun a ω x => by
    beta_reduce; rw [update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega))]).trans ?_
  have h : ∀ a : Fin (20*n), mean (product P) (fun ω => U a * (F a (ω (vt q 2 (by omega))) * F' a (ω (vt q 4 (by omega))))) =
      U a * ((∑ x ∈ range (20*n), F a x) / (20*n) * ((∑ x ∈ range (20*n), F' a x) / (20*n))) := fun a => by
    rw [RandomTree.Colour.mul (product P) (fun ω => F a (ω (vt q 2 (by omega))) * F' a (ω (vt q 4 (by omega)))) (U a), mean_24 hM P hP]
  simp only [h]
  exact mean_at hM P hP 3 (by omega) (by omega) fun y => U y * ((∑ x ∈ range (20*n), F y x) / (20*n) * ((∑ x ∈ range (20*n), F' y x) / (20*n)))

/-- Label load of `GU`. -/
theorem labels_U {U : ℕ → ℝ} (hU : ∑ x ∈ range (20*n), U x = 0) (f : ℕ → ℝ) :
    mean (product P) (fun ω => GU n q U ω * ∑ j, f (ω j)) = (∑ x ∈ range (20*n), U x * f x) / (20*n) := by
  simp only [mul_sum]
  rw [mean_sum, sum_eq_single (vt q 3 (by omega))]
  · have h := mean_U3 hM P hP (fun y => U y * f y) (fun _ => cen n) fun _ => cen n
    simp only [cen_avg hM, mul_one] at h
    rw [← h]; congr 1; funext ω; unfold GU; ring
  · intro j _ hj
    exact GU_zero hM P hP hU (b := {j}) (fun x y hxy => by rw [hxy _ (mem_singleton_self _)]) fun h => hj (mem_singleton.1 h).symm
  · intro h; exact absurd (mem_univ _) h

/-- Lengths changed by `GU`. -/
def vU (n : ℕ) (U : ℕ → ℝ) (d : ℕ) : ℝ := 2/(20*n)^2 * ∑ y ∈ range (20*n), ∑ x ∈ range (20*n), U y * cen n x * if Nat.dist x y = d then 1 else 0

omit hP in
theorem vU_sum (U φ : ℕ → ℝ) : ∑ d ∈ range (16*n+1), vU n U d * φ d = 2/(20*n)^2 * ∑ y ∈ range (20*n), ∑ x ∈ range (20*n), U y * cen n x * φ (Nat.dist x y) := by
  have h : ∀ d, vU n U d * φ d = 2/(20*n)^2 * ∑ y ∈ range (20*n), ∑ x ∈ range (20*n), U y * cen n x * (if Nat.dist x y = d then 1 else 0) * φ d := fun d => by
    rw [vU, mul_assoc, sum_mul]; congr 1; exact sum_congr rfl fun y _ => sum_mul _ _ _
  rw [sum_congr rfl fun d _ => h d, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx hy
  by_cases hc : 6*n ≤ x ∧ x < 14*n
  · simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (by rw [mem_range]; unfold Nat.dist; omega)]
  · simp [cen, hc]

theorem lengths_U {U : ℕ → ℝ} (hU : ∑ x ∈ range (20*n), U x = 0) (φ : ℕ → ℝ) :
    mean (product P) (fun ω => GU n q U ω * ∑ e : Fin (q+13), φ (Nat.dist (ω e.castSucc) (ω e.succ))) = ∑ d ∈ range (16*n+1), vU n U d * φ d := by
  have n0 : (0:ℝ) < 20*n := by exact_mod_cast hM
  rw [vU_sum]
  simp only [mul_sum]
  rw [mean_sum, ← sum_subset (subset_univ {(⟨2, by omega⟩ : Fin (q+13)), ⟨3, by omega⟩}), sum_pair (by simp [Fin.ext_iff])]
  · have h2 := mean_U3 hM P hP U (fun y x => cen n x * φ (Nat.dist x y)) fun _ => cen n
    have h3 := mean_U3 hM P hP U (fun _ => cen n) fun y x => cen n x * φ (Nat.dist x y)
    simp only [cen_avg hM, mul_one, one_mul] at h2 h3
    have e2 : (fun ω : Fin (q+14) → Fin (20*n) => GU n q U ω * φ (Nat.dist (ω (Fin.castSucc ⟨2, by omega⟩)) (ω (Fin.succ ⟨2, by omega⟩)))) =
        fun ω => U (ω (vt q 3 (by omega))) * (cen n (ω (vt q 2 (by omega))) * φ (Nat.dist (ω (vt q 2 (by omega))) (ω (vt q 3 (by omega)))) * cen n (ω (vt q 4 (by omega)))) := by
      funext ω; unfold GU; show _ * φ (Nat.dist (ω (vt q 2 (by omega))) (ω (vt q 3 (by omega)))) = _; ring
    have e3 : (fun ω : Fin (q+14) → Fin (20*n) => GU n q U ω * φ (Nat.dist (ω (Fin.castSucc ⟨3, by omega⟩)) (ω (Fin.succ ⟨3, by omega⟩)))) =
        fun ω => U (ω (vt q 3 (by omega))) * (cen n (ω (vt q 2 (by omega))) * (cen n (ω (vt q 4 (by omega))) * φ (Nat.dist (ω (vt q 4 (by omega))) (ω (vt q 3 (by omega)))))) := by
      funext ω; unfold GU; show _ * φ (Nat.dist (ω (vt q 3 (by omega))) (ω (vt q 4 (by omega)))) = _; rw [Nat.dist_comm (ω (vt q 3 (by omega)))]; ring
    rw [e2, e3, h2, h3]
    simp only [mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    field_simp; ring
  · intro e _ he
    refine GU_zero hM P hP hU (b := {e.castSucc, e.succ}) (fun x y hxy => by rw [hxy _ (mem_insert_self _ _), hxy _ (mem_insert_of_mem (mem_singleton_self _))]) fun h => he ?_
    simp only [mem_insert, mem_singleton, vt, Fin.ext_iff, Fin.coe_castSucc, Fin.val_succ] at h ⊢
    omega

/-! ### Swaps -/

theorem mean_g4 (G : ℕ → ℕ → ℕ → ℕ → ℝ) : mean (product P) (fun ω => G (ω (vt q 6 (by omega))) (ω (vt q 7 (by omega))) (ω (vt q 10 (by omega))) (ω (vt q 11 (by omega)))) =
    (∑ a ∈ range (20*n), ∑ b ∈ range (20*n), ∑ c ∈ range (20*n), ∑ d ∈ range (20*n), G a b c d) / (20*n)^4 := by
  have e4 : ∀ a b c : ℕ, mean (P (vt q 11 (by omega))) (fun d => G a b c d) = (∑ d ∈ range (20*n), G a b c d) / (20*n) := fun a b c => mean_at hM P hP 11 (by omega) (by omega) _
  have e3 : ∀ a b : ℕ, mean (P (vt q 10 (by omega))) (fun c => (∑ d ∈ range (20*n), G a b c d) / (20*n)) = (∑ c ∈ range (20*n), (∑ d ∈ range (20*n), G a b c d) / (20*n)) / (20*n) :=
    fun a b => mean_at hM P hP 10 (by omega) (by omega) fun c => (∑ d ∈ range (20*n), G a b c d) / (20*n)
  have e2 : ∀ a : ℕ, mean (P (vt q 7 (by omega))) (fun b => (∑ c ∈ range (20*n), (∑ d ∈ range (20*n), G a b c d) / (20*n)) / (20*n)) =
      (∑ b ∈ range (20*n), (∑ c ∈ range (20*n), (∑ d ∈ range (20*n), G a b c d) / (20*n)) / (20*n)) / (20*n) :=
    fun a => mean_at hM P hP 7 (by omega) (by omega) fun b => (∑ c ∈ range (20*n), (∑ d ∈ range (20*n), G a b c d) / (20*n)) / (20*n)
  have e1 := mean_at hM P hP 6 (by omega) (by omega) fun a => (∑ b ∈ range (20*n), (∑ c ∈ range (20*n), (∑ d ∈ range (20*n), G a b c d) / (20*n)) / (20*n)) / (20*n)
  refine (mean_quad P (vt_ne (by omega)) (vt_ne (by omega)) (vt_ne (by omega)) (vt_ne (by omega)) (vt_ne (by omega)) (vt_ne (by omega)) fun a b c d => G a b c d).trans ?_
  simp only [e4, e3, e2]
  rw [e1]
  simp only [← sum_div, div_div]
  congr 1; ring

theorem mean_g (g F : Quad → ℝ) : mean (product P) (fun ω => Gg n q g ω *
    F ((ω (vt q 6 (by omega)) : ℕ), (ω (vt q 7 (by omega)) : ℕ), (ω (vt q 10 (by omega)) : ℕ), (ω (vt q 11 (by omega)) : ℕ))) = ∑ x ∈ Swap.box n, g x * F x := by
  have n0 : (0:ℝ) < 20*n := by exact_mod_cast hM
  have h := mean_g4 hM P hP fun a b c d => (20*n)^4 * g (a, b, c, d) * F (a, b, c, d)
  unfold Gg
  rw [h]
  simp only [Swap.box, sum_product, mul_assoc, ← mul_sum]
  field_simp

/-- The factor `Gg` only sees the four swap vertices. -/
theorem Gg_zero {g : Quad → ℝ} (h0 : ∑ x ∈ Swap.box n, g x = 0) {R : (Fin (q+14) → Fin (20*n)) → ℝ} {b : Finset (Fin (q+14))} (hR : Depends b R)
    (hb : ∀ i ∈ b, i.1 ≠ 6 ∧ i.1 ≠ 7 ∧ i.1 ≠ 10 ∧ i.1 ≠ 11) : mean (product P) (fun ω => Gg n q g ω * R ω) = 0 := by
  refine mean_zero P (a := {vt q 6 (by omega), vt q 7 (by omega), vt q 10 (by omega), vt q 11 (by omega)}) (fun x y hxy => ?_) hR ?_ ?_
  · unfold Gg
    rw [hxy (vt q 6 (by omega)) (by simp), hxy (vt q 7 (by omega)) (by simp), hxy (vt q 10 (by omega)) (by simp), hxy (vt q 11 (by omega)) (by simp)]
  · refine disjoint_left.2 fun i hi hib => ?_
    have h := hb i hib
    simp only [mem_insert, mem_singleton, vt, Fin.ext_iff] at hi
    omega
  · have h := mean_g hM P hP g fun _ => 1
    simp only [mul_one] at h
    rw [h, h0]

variable {g : Quad → ℝ} (p1 : ∀ φ : ℕ → ℝ, ∑ x ∈ Swap.box n, g x * φ x.1 = 0) (p2 : ∀ φ : ℕ → ℝ, ∑ x ∈ Swap.box n, g x * φ x.2.2.1 = 0)
  (p3 : ∀ φ : ℕ → ℝ, ∑ x ∈ Swap.box n, g x * (φ x.2.1 + φ x.2.2.2) = 0)
include p1 p2 p3

/-- Swaps keep all labels. -/
theorem labels_g (f : ℕ → ℝ) : mean (product P) (fun ω => Gg n q g ω * ∑ j, f (ω j)) = 0 := by
  have h0 : ∑ x ∈ Swap.box n, g x = 0 := by simpa using p1 fun _ => 1
  simp only [mul_sum]
  rw [mean_sum, ← sum_subset (subset_univ {vt q 6 (by omega), vt q 7 (by omega), vt q 10 (by omega), vt q 11 (by omega)})]
  · rw [sum_insert (by simp [vt]), sum_insert (by simp [vt]), sum_pair (by simp [vt])]
    rw [mean_g hM P hP g fun x => f x.1, mean_g hM P hP g fun x => f x.2.1, mean_g hM P hP g fun x => f x.2.2.1, mean_g hM P hP g fun x => f x.2.2.2, p1 f, p2 f, zero_add, zero_add,
      ← sum_add_distrib]
    rw [← p3 f]; exact sum_congr rfl fun x _ => by ring
  · intro j _ hj
    refine Gg_zero hM P hP h0 (b := {j}) (fun x y hxy => by rw [hxy _ (mem_singleton_self _)]) fun i hi => ?_
    rw [mem_singleton] at hi; subst hi
    simp only [mem_insert, mem_singleton, vt, Fin.ext_iff] at hj; omega

/-- Swaps change the lengths by `v`. -/
theorem lengths_g {v : ℕ → ℝ} (p4 : ∀ φ : ℕ → ℝ, ∑ x ∈ Swap.box n, g x * (φ (Nat.dist x.1 x.2.1) + φ (Nat.dist x.2.2.1 x.2.2.2)) = ∑ D ∈ range (16*n+1), v D * φ D) (φ : ℕ → ℝ) :
    mean (product P) (fun ω => Gg n q g ω * ∑ e : Fin (q+13), φ (Nat.dist (ω e.castSucc) (ω e.succ))) = ∑ d ∈ range (16*n+1), v d * φ d := by
  have h0 : ∑ x ∈ Swap.box n, g x = 0 := by simpa using p1 fun _ => 1
  simp only [mul_sum]
  rw [mean_sum, ← sum_subset (subset_univ {(⟨5, by omega⟩ : Fin (q+13)), ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩})]
  · rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_pair (by simp)]
    -- outer edges at `a` and `a'`
    have t5 : mean (product P) (fun ω => Gg n q g ω * φ (Nat.dist (ω (Fin.castSucc ⟨5, by omega⟩)) (ω (Fin.succ ⟨5, by omega⟩)))) = 0 := by
      refine (mean_out P (vt q 5 (by omega)) (fun a ω => Gg n q g ω * φ (Nat.dist a (ω (vt q 6 (by omega))))) fun a ω x => by
        beta_reduce; unfold Gg; rw [update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega))]).trans ?_
      have h : ∀ a : Fin (20*n), mean (product P) (fun ω => Gg n q g ω * φ (Nat.dist a (ω (vt q 6 (by omega))))) = 0 := fun a =>
        (mean_g hM P hP g fun x => φ (Nat.dist a x.1)).trans (p1 fun y => φ (Nat.dist a y))
      simp only [h, constant]
    have t9 : mean (product P) (fun ω => Gg n q g ω * φ (Nat.dist (ω (Fin.castSucc ⟨9, by omega⟩)) (ω (Fin.succ ⟨9, by omega⟩)))) = 0 := by
      refine (mean_out P (vt q 9 (by omega)) (fun a ω => Gg n q g ω * φ (Nat.dist a (ω (vt q 10 (by omega))))) fun a ω x => by
        beta_reduce; unfold Gg; rw [update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega))]).trans ?_
      have h : ∀ a : Fin (20*n), mean (product P) (fun ω => Gg n q g ω * φ (Nat.dist a (ω (vt q 10 (by omega))))) = 0 := fun a =>
        (mean_g hM P hP g fun x => φ (Nat.dist a x.2.2.1)).trans (p2 fun y => φ (Nat.dist a y))
      simp only [h, constant]
    -- outer edges at `y` and `y'`
    have t7 : mean (product P) (fun ω => Gg n q g ω * φ (Nat.dist (ω (Fin.castSucc ⟨7, by omega⟩)) (ω (Fin.succ ⟨7, by omega⟩)))) =
        (∑ a ∈ range (20*n), ∑ x ∈ Swap.box n, g x * φ (Nat.dist x.2.1 a)) / (20*n) := by
      refine (mean_out P (vt q 8 (by omega)) (fun a ω => Gg n q g ω * φ (Nat.dist (ω (vt q 7 (by omega))) a)) fun a ω x => by
        beta_reduce; unfold Gg; rw [update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega))]).trans ?_
      have h : ∀ a : Fin (20*n), mean (product P) (fun ω => Gg n q g ω * φ (Nat.dist (ω (vt q 7 (by omega))) a)) = ∑ x ∈ Swap.box n, g x * φ (Nat.dist x.2.1 a) := fun a =>
        mean_g hM P hP g fun x => φ (Nat.dist x.2.1 a)
      simp only [h]
      exact mean_at hM P hP 8 (by omega) (by omega) fun a => ∑ x ∈ Swap.box n, g x * φ (Nat.dist x.2.1 a)
    have t11 : mean (product P) (fun ω => Gg n q g ω * φ (Nat.dist (ω (Fin.castSucc ⟨11, by omega⟩)) (ω (Fin.succ ⟨11, by omega⟩)))) =
        (∑ a ∈ range (20*n), ∑ x ∈ Swap.box n, g x * φ (Nat.dist x.2.2.2 a)) / (20*n) := by
      refine (mean_out P (vt q 12 (by omega)) (fun a ω => Gg n q g ω * φ (Nat.dist (ω (vt q 11 (by omega))) a)) fun a ω x => by
        beta_reduce; unfold Gg; rw [update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega)), update_of_ne (vt_ne (by omega))]).trans ?_
      have h : ∀ a : Fin (20*n), mean (product P) (fun ω => Gg n q g ω * φ (Nat.dist (ω (vt q 11 (by omega))) a)) = ∑ x ∈ Swap.box n, g x * φ (Nat.dist x.2.2.2 a) := fun a =>
        mean_g hM P hP g fun x => φ (Nat.dist x.2.2.2 a)
      simp only [h]
      exact mean_at hM P hP 12 (by omega) (by omega) fun a => ∑ x ∈ Swap.box n, g x * φ (Nat.dist x.2.2.2 a)
    have s711 : ∑ a ∈ range (20*n), ∑ x ∈ Swap.box n, g x * φ (Nat.dist x.2.1 a) + ∑ a ∈ range (20*n), ∑ x ∈ Swap.box n, g x * φ (Nat.dist x.2.2.2 a) = 0 := by
      rw [← sum_add_distrib]
      refine sum_eq_zero fun a _ => ?_
      rw [← sum_add_distrib, ← p3 fun y => φ (Nat.dist y a)]
      exact sum_congr rfl fun x _ => by ring
    -- the swapped edges
    have t6 : mean (product P) (fun ω => Gg n q g ω * φ (Nat.dist (ω (Fin.castSucc ⟨6, by omega⟩)) (ω (Fin.succ ⟨6, by omega⟩)))) = ∑ x ∈ Swap.box n, g x * φ (Nat.dist x.1 x.2.1) :=
      mean_g hM P hP g fun x => φ (Nat.dist x.1 x.2.1)
    have t10 : mean (product P) (fun ω => Gg n q g ω * φ (Nat.dist (ω (Fin.castSucc ⟨10, by omega⟩)) (ω (Fin.succ ⟨10, by omega⟩)))) = ∑ x ∈ Swap.box n, g x * φ (Nat.dist x.2.2.1 x.2.2.2) :=
      mean_g hM P hP g fun x => φ (Nat.dist x.2.2.1 x.2.2.2)
    rw [t5, t6, t7, t9, t10, t11, ← p4 φ]
    simp only [mul_add, sum_add_distrib]
    have := congrArg (· / (20*(n:ℝ))) s711
    simp only [add_div, zero_div] at this
    linarith
  · intro e _ he
    refine Gg_zero hM P hP h0 (b := {e.castSucc, e.succ}) (fun x y hxy => by rw [hxy _ (mem_insert_self _ _), hxy _ (mem_insert_of_mem (mem_singleton_self _))]) fun i hi => ?_
    simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.coe_castSucc, Fin.val_succ] at hi he
    omega

omit hP p1 p2 p3 in
theorem abs_vU (h20 : 0 < 20*n) {U : ℕ → ℝ} {ε : ℝ} (hU : ∀ x, |U x| ≤ ε) (d : ℕ) : |vU n U d| ≤ 10*ε/(20*n) := by
  have n0 : (0:ℝ) < 20*n := by exact_mod_cast h20
  have e0 : 0 ≤ ε := (abs_nonneg _).trans (hU 0)
  have h1 : ∀ y ∈ range (20*n), |∑ x ∈ range (20*n), U y * cen n x * (if Nat.dist x y = d then 1 else 0)| ≤ 5*ε := fun y _ => by
    have hc : ((range (20*n)).filter fun x => Nat.dist x y = d).card ≤ 2 := by
      refine (card_le_card (t := {y+d, y-d}) fun x hx => ?_).trans card_le_two
      have := (mem_filter.1 hx).2
      unfold Nat.dist at this
      rw [mem_insert, mem_singleton]; omega
    calc |∑ x ∈ range (20*n), U y * cen n x * (if Nat.dist x y = d then 1 else 0)| ≤ ∑ x ∈ range (20*n), (ε * (5/2)) * (if Nat.dist x y = d then 1 else 0) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (cen_nn n x)]
          split
          · rw [abs_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul (hU y) (cen_le n x) (cen_nn n x) e0) zero_le_one
          · simp
      _ = ε * (5/2) * ((range (20*n)).filter fun x => Nat.dist x y = d).card := by rw [← mul_sum, sum_boole]
      _ ≤ ε * (5/2) * 2 := by gcongr; exact_mod_cast hc
      _ = _ := by ring
  rw [vU, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2/(20*n)^2)]
  calc 2/(20*(n:ℝ))^2 * |∑ y ∈ range (20*n), ∑ x ∈ range (20*n), U y * cen n x * (if Nat.dist x y = d then 1 else 0)|
      ≤ 2/(20*n)^2 * (∑ y ∈ range (20*n), 5*ε) := by gcongr; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h1)
    _ = 10*ε/(20*n) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp; ring

omit hP p1 p2 p3 in
theorem sum_vU {U : ℕ → ℝ} (hU : ∑ x ∈ range (20*n), U x = 0) : ∑ d ∈ range (16*n+1), vU n U d = 0 := by
  have h := vU_sum (n := n) U fun _ => 1
  simp only [mul_one, ← mul_sum, ← sum_mul, hU, zero_mul, mul_zero] at h
  exact h

end Fresh

open Fresh in
/-- **Exact correction by fresh paths.** Small zero-sum changes of the labels and of the lengths `≤ 16n` are attained by a density factor `1 + G`, `|G| ≤ 12000 ε`. -/
theorem fresh_corr {n q : ℕ} (hM : 0 < 20*n) (P : Fin (q+14) → Law (Fin (20*n))) (hP : ∀ j : Fin (q+14), 1 ≤ j.1 → j.1 ≤ q+12 → P j = Place.unif (20*n) hM)
    {a t : ℕ → ℝ} {ε : ℝ} (ha : ∀ x, |a x| ≤ ε/(20*n)) (ha0 : ∑ x ∈ range (20*n), a x = 0) (ht : ∀ d, |t d| ≤ ε/(20*n)) (ht0 : ∑ d ∈ range (16*n+1), t d = 0) :
    ∃ G : (Fin (q+14) → Fin (20*n)) → ℝ, (∀ ω, |G ω| ≤ 12000*ε) ∧ Depends (univ.filter fun j : Fin (q+14) => 2 ≤ j.1 ∧ j.1 ≤ 11) G ∧
      (∀ f : ℕ → ℝ, mean (product P) (fun ω => G ω * ∑ j, f (ω j)) = ∑ x ∈ range (20*n), a x * f x) ∧
      ∀ φ : ℕ → ℝ, mean (product P) (fun ω => G ω * ∑ e : Fin (q+13), φ (Nat.dist (ω e.castSucc) (ω e.succ))) = ∑ d ∈ range (16*n+1), t d * φ d := by
  have n0 : (0:ℝ) < 20*n := by exact_mod_cast hM
  have n1 : (0:ℝ) < n := by linarith
  have e0 : 0 ≤ ε := by
    have := (abs_nonneg _).trans (ha 0); rwa [le_div_iff₀ n0, zero_mul] at this
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℝ, U = fun x => 20*n * a x := ⟨_, rfl⟩
  have hUe : ∀ x, |U x| ≤ ε := fun x => by
    rw [hU]; show |20*(n:ℝ) * a x| ≤ ε
    rw [abs_mul, abs_of_pos n0]; have := ha x; rwa [le_div_iff₀ n0, mul_comm] at this
  have hU0 : ∑ x ∈ range (20*n), U x = 0 := by rw [hU, ← mul_sum, ha0, mul_zero]
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, v = fun d => t d - vU n U d := ⟨_, rfl⟩
  have hv0 : ∑ D ∈ range (16*n+1), v D = 0 := by rw [hv, sum_sub_distrib, ht0, sum_vU hU0, sub_zero]
  have hve : ∀ D, |v D| ≤ 11*ε/(20*n) := fun D => by
    rw [hv]; show |t D - vU n U D| ≤ _; refine (abs_sub _ _).trans ((add_le_add (ht D) (abs_vU hM hUe D)).trans_eq ?_); ring
  obtain ⟨g, g1, p1, p2, p3, p4⟩ := swap_corr (n := n) (by omega) hve hv0
  refine ⟨fun ω => GU n q U ω + Gg n q g ω, fun ω => ?_, fun x y h => ?_, fun f => ?_, fun φ => ?_⟩
  · have h1 : |GU n q U ω| ≤ ε * (5/2 * (5/2)) := by
      unfold GU
      rw [abs_mul, abs_mul, abs_of_nonneg (cen_nn _ _), abs_of_nonneg (cen_nn _ _)]
      exact mul_le_mul (hUe _) (mul_le_mul (cen_le _ _) (cen_le _ _) (cen_nn _ _) (by norm_num)) (mul_nonneg (cen_nn _ _) (cen_nn _ _)) e0
    have h2 : |Gg n q g ω| ≤ (20*n)^4 * (11*ε/(20*n) / (8*n^3)) := by
      unfold Gg
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (g1 _) (by positivity)
    have h3 : (20*(n:ℝ))^4 * (11*ε/(20*n) / (8*n^3)) = 11000*ε := by field_simp; ring
    rw [h3] at h2
    exact (abs_add _ _).trans (by linarith)
  · have e : ∀ (j : ℕ) (hj : j < q+14), 2 ≤ j → j ≤ 11 → x (vt q j hj) = y (vt q j hj) := fun j hj h1 h2 => h _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
    simp only [GU, Gg, e 2 _ (by norm_num) (by norm_num), e 3 _ (by norm_num) (by norm_num), e 4 _ (by norm_num) (by norm_num), e 6 _ (by norm_num) (by norm_num), e 7 _ (by norm_num) (by norm_num),
      e 10 _ (by norm_num) (by norm_num), e 11 _ (by norm_num) (by norm_num)]
  · have h : (fun ω : Fin (q+14) → Fin (20*n) => (GU n q U ω + Gg n q g ω) * ∑ j, f (ω j)) = fun ω => GU n q U ω * ∑ j, f (ω j) + Gg n q g ω * ∑ j, f (ω j) := by funext ω; ring
    rw [h, RandomTree.Colour.add (product P), labels_U hM P hP hU0 f, labels_g hM P hP p1 p2 p3 f, add_zero, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [hU]; field_simp; ring
  · have h : (fun ω : Fin (q+14) → Fin (20*n) => (GU n q U ω + Gg n q g ω) * ∑ e : Fin (q+13), φ (Nat.dist (ω e.castSucc) (ω e.succ))) =
        fun ω => GU n q U ω * ∑ e : Fin (q+13), φ (Nat.dist (ω e.castSucc) (ω e.succ)) + Gg n q g ω * ∑ e : Fin (q+13), φ (Nat.dist (ω e.castSucc) (ω e.succ)) := by funext ω; ring
    rw [h, RandomTree.Colour.add (product P), lengths_U hM P hP hU0 φ, lengths_g hM P hP p1 p2 p3 p4 φ, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => by rw [hv]; ring

end LargeTrees.LongChains
