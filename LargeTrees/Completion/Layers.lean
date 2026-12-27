import LargeTrees.Completion.Prices

/-! D.3 §4 in dual order. First make prices equal on the label class,
then within each length class, then within each pair class. The one-slot
bound controls the effect on the sum of absolute row prices. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def grade : Part → ℕ
  | .label => 0
  | .ed | .od => 1
  | .ep | .op => 2

def Stable (U : Finset (Slot n)) (k : ℕ) (p : Price n) :=
  ∀ s ∈ U, ∀ t ∈ U, part s = part t → grade (part s) < k → p s = p t

def Control (U : Finset (Slot n)) (k : ℕ) (K : ℝ) :=
  ∀ p : Price n, Stable U k p → ∃ f : Price n,
    (∀ s ∈ U, 0 ≤ f s) ∧ (∑ s ∈ U, f s) ≤ K * energy U p ∧
    ∀ s ∈ U, ∀ t ∈ U, part s = part t → grade (part s) = k →
      (n:ℝ)^6 * |p s - p t| ≤ f s + f t

def progressCost (B K : ℝ) := B + (2*K)*(1+28*B)
def classCost (K : ℝ) := progressCost (progressCost (progressCost 0 K) K) K

variable {U : Finset (Slot n)} {p q : Price n} {K B : ℝ} {k : ℕ}

theorem paths_over (U : Finset (Slot n)) : over U (paths U) := by
  intro z hz
  exact pair_mem (⟨z,hz⟩ : PathIn U)

theorem visits_upper (hu : Separated U) (s : Slot n) :
    (((paths U).filter (fun z => s ∈ face z)).card:ℝ) ≤ 28*(n:ℝ)^6 := by
  have h := through_bound (a:=s) hu ((paths_over U).mono
    (filter_subset (fun z : Row n => s ∈ face z) (paths U))) fun _ hz => (mem_filter.mp hz).2
  exact_mod_cast h

theorem sum_over_paths (hu : Separated U) (d : Price n) (hd : ∀ s, 0 ≤ d s) :
    (∑ z ∈ paths U, ∑ s ∈ face z, d s) ≤ 28*(n:ℝ)^6*(∑ s ∈ U, d s) := by
  have he (z : Row n) (hz : z ∈ paths U) :
      (∑ s ∈ face z, d s) = ∑ s ∈ U, if s ∈ face z then d s else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_filter.mp hz).2.1]
  rw [sum_congr rfl he, sum_comm, mul_sum]
  apply sum_le_sum
  intro s _
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (visits_upper hu s) (hd s)

theorem error_triangle (U : Finset (Slot n)) (p q r : Price n) :
    errorSum U p r ≤ errorSum U p q + errorSum U q r := by
  rw [errorSum,errorSum,errorSum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem energy_change (hu : Separated U) (p q : Price n) :
    energy U q ≤ energy U p + 28*(n:ℝ)^6 * errorSum U p q := by
  apply le_trans _ (add_le_add (le_refl (energy U p)) (sum_over_paths hu (fun s => |p s-q s|)
    (fun _ => abs_nonneg _)))
  unfold energy
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have ht : |charge p (face z) - charge q (face z)| ≤ ∑ s ∈ face z, |p s - q s| := by
    rw [charge,charge,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hh := abs_sub_le (charge q (face z)) (charge p (face z)) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at hh
  linarith

theorem cheapest (U : Finset (Slot n)) (f : Price n) :
    ∃ a : Tariff, ∀ s ∈ U, ∃ t ∈ U, part t = part s ∧ f t ≤ f s ∧ p t = a (part s) := by
  have hh (j : Part) : ∃ a : ℝ, ∀ s ∈ group U j,
      ∃ t ∈ U, part t = j ∧ f t ≤ f s ∧ p t = a := by
    by_cases h : (group U j).Nonempty
    · obtain ⟨t,ht,hf⟩ := exists_min_image (group U j) f h
      exact ⟨p t,fun s hs => ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2,hf s hs,rfl⟩⟩
    exact ⟨0,fun s hs => False.elim (h ⟨s,hs⟩)⟩
  choose a ha using hh
  exact ⟨a,fun s hs => ha _ s (mem_filter.mpr ⟨hs,rfl⟩)⟩

theorem Control.step (h : Control U k K) (hp : Stable U k p) :
    ∃ q, Stable U (k+1) q ∧ (n:ℝ)^6 * errorSum U p q ≤ 2*K * energy U p := by
  obtain ⟨f,hf,hs,hp'⟩ := h p hp
  obtain ⟨a,ha⟩ := cheapest (p:=p) U f
  let q := fun s => if grade (part s) = k then a (part s) else p s
  refine ⟨q,?_,?_⟩
  · intro s hs t ht he hg
    by_cases hj : grade (part s) = k
    · simp only [q,← he,if_pos hj]
    simpa only [q,← he,if_neg hj] using hp s hs t ht he (by omega)
  calc
    _ ≤ ∑ s ∈ U, 2*f s := by
      rw [errorSum,mul_sum]
      apply sum_le_sum
      intro s hsu
      by_cases hj : grade (part s) = k
      · obtain ⟨t,ht,he,hmin,hq⟩ := ha s hsu
        simp only [q,if_pos hj,← hq]
        linarith only [hp' _ hsu _ ht he.symm hj,hmin]
      simp only [q,if_neg hj,sub_self,abs_zero,mul_zero]
      exact mul_nonneg (by norm_num) (hf s hsu)
    _ ≤ _ := by rw [← mul_sum]; linarith

theorem Control.advance (h : Control U k K) (hu : Separated U) (hk : 0 ≤ K)
    (hq : ∃ q, Stable U k q ∧ (n:ℝ)^6 * errorSum U p q ≤ B * energy U p) :
    ∃ r, Stable U (k+1) r ∧ (n:ℝ)^6 * errorSum U p r ≤ progressCost B K * energy U p := by
  obtain ⟨q,hs,he⟩ := hq
  obtain ⟨r,hr,hr'⟩ := h.step hs
  refine ⟨r,hr,?_⟩
  have hq' : energy U q ≤ (1+28*B)*energy U p :=
    by linarith only [energy_change hu p q,he]
  have ht := mul_le_mul_of_nonneg_left (error_triangle U p q r) (pow_nonneg (Nat.cast_nonneg n) 6)
  unfold progressCost
  linarith only [ht,he,hr',mul_le_mul_of_nonneg_left hq' (show 0 ≤ 2*K by positivity)]

theorem Stable.classes (h : Stable U 3 p) : ∃ α : Tariff, ∀ s ∈ U, p s = α (part s) := by
  obtain ⟨a,ha⟩ := cheapest (p:=p) U 0
  refine ⟨a,?_⟩
  intro s hs
  obtain ⟨t,ht,he,_,hp⟩ := ha s hs
  exact (h _ hs _ ht he.symm (by cases part s <;> decide)).trans hp

theorem class_bound (hu : Separated U) (hk : 0 ≤ K) (h : ∀ k, k < 3 → Control U k K) (p : Price n) :
    ∃ α : Tariff, (n:ℝ)^6 * errorSum U p (α ∘ part) ≤ classCost K * energy U p := by
  have ht : ∃ q, Stable U 0 q ∧ (n:ℝ)^6 * errorSum U p q ≤ 0 * energy U p :=
    ⟨p,fun _ _ _ _ _ h => by omega,by simp [errorSum]⟩
  have h₁ := (h 0 (by decide)).advance hu hk ht
  have h₂ := (h 1 (by decide)).advance hu hk h₁
  obtain ⟨q,hs,he⟩ := (h 2 (by decide)).advance hu hk h₂
  obtain ⟨a,ha⟩ := hs.classes
  refine ⟨a,?_⟩
  have hx : errorSum U p (a ∘ part) = errorSum U p q :=
    sum_congr rfl fun s hsu => by rw [comp_apply,ha s hsu]
  rw [hx]
  exact he

theorem classCost_nonneg (hk : 0 ≤ K) : 0 ≤ classCost K := by
  unfold classCost progressCost
  positivity

end LargeTrees.Completion
