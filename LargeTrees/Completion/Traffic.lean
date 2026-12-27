import LargeTrees.Completion.Layers

/-! D.3 §4. The role of Dumas's Graceful/Correction.traffic and
Comparisons is played here by sums of absolute charges. A price
difference is tested on a list of pairs of rows. Injectivity on
each side bounds the total by the corresponding two row sums.
Partitioning by the alternative slot pays for summing over pivots. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

abbrev Tag (n : ℕ) := Row n → Slot n

def slice (Z : Finset (Row n)) (f : Tag n) (s : Slot n) :=
  Z.filter fun z => f z = s

def cost (p : Price n) (Z : Finset (Row n)) := ∑ z ∈ Z, |charge p (face z)|

def CompareRows (U : Finset (Slot n)) (k : ℕ) (s t : Slot n)
    (Z Y : Finset (Row n)) (a : ℝ) :=
  ∃ (I : Type) (A : Finset I) (x y : I → Row n), a ≤ A.card ∧
    Set.InjOn x A ∧ Set.InjOn y A ∧
    (∀ i ∈ A, x i ∈ Z ∧ y i ∈ Y ∧ ∀ p : Price n, Stable U k p →
      charge p (face (x i)) - charge p (face (y i)) = p s - p t)

def Via (U : Finset (Slot n)) (k : ℕ) (s u : Slot n) (f g : Tag n) (a : ℝ) :=
  CompareRows U k s u (slice (slice (paths U) f s) g u)
    (slice (slice (paths U) g s) f u) a

def DirectRich (U : Finset (Slot n)) (k : ℕ) (f : Tag n) (c : ℝ) :=
  ∀ s ∈ U, ∀ t ∈ U, part s = part t → grade (part s) = k → s ≠ t →
    CompareRows U k s t (slice (paths U) f s) (slice (paths U) f t) (c*(n:ℝ)^6)

def PivotRich (U : Finset (Slot n)) (k : ℕ) (f g : Tag n) (c : ℝ) :=
  ∀ s ∈ U, ∀ t ∈ U, part s = part t → grade (part s) = k → s ≠ t →
    ∃ R : Finset (Slot n), c*n ≤ R.card ∧ ∀ u ∈ R,
      Via U k s u f g (c*(n:ℝ)^5) ∧ Via U k t u f g (c*(n:ℝ)^5)

def fee (U : Finset (Slot n)) (p : Price n) (f : Tag n) (s : Slot n) :=
  cost p (slice (paths U) f s)

variable {U : Finset (Slot n)} {k : ℕ} {s t : Slot n}
  {Z Y : Finset (Row n)} {p : Price n} {a c K : ℝ} {f g : Tag n}

theorem cost_nonneg (p : Price n) (Z : Finset (Row n)) : 0 ≤ cost p Z := sum_nonneg fun _ _ => abs_nonneg _

theorem cost_partition (p : Price n) (Z : Finset (Row n)) (f : Tag n) (A : Finset (Slot n)) :
    ∑ s ∈ A, cost p (slice Z f s) ≤ cost p Z := by
  unfold cost slice
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)).trans ?_
  exact (sum_fiberwise Z f (fun z => |charge p (face z)|)).le

theorem cost_subfamily {I : Type} {A : Finset I} {x : I → Row n} (p : Price n)
    (h : Set.InjOn x A) (hm : ∀ i ∈ A, x i ∈ Z) :
    ∑ i ∈ A, |charge p (face (x i))| ≤ cost p Z := by
  have h' : A.image x ⊆ Z := image_subset_iff.mpr hm
  unfold cost
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h' (fun _ _ _ => abs_nonneg _))
  rw [sum_image h]

theorem CompareRows.estimate (h : CompareRows U k s t Z Y a) (hp : Stable U k p) :
    a*|p s-p t| ≤ cost p Z + cost p Y := by
  obtain ⟨I,A,x,y,ha,hx,hy,he⟩ := h
  apply (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans
  apply le_trans _ (add_le_add (cost_subfamily p hx (fun i hi => (he i hi).1))
    (cost_subfamily p hy (fun i hi => (he i hi).2.1)))
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← (he i hi).2.2 p hp]
  exact abs_sub _ _

theorem via_cost {R : Finset (Slot n)}
    (h : ∀ u ∈ R, Via U k s u f g a) (hp : Stable U k p) :
    (∑ u ∈ R, a*|p s-p u|) ≤ fee U p f s + fee U p g s := by
  apply le_trans (sum_le_sum fun u hu => (CompareRows.estimate (h u hu) hp)) _
  rw [sum_add_distrib]
  exact add_le_add (cost_partition p _ g R) (cost_partition p _ f R)

theorem DirectRich.control (h : DirectRich U k f c) (hc : 0 < c) : Control U k (1/c) := by
  intro p hp
  have hf (s) : 0 ≤ fee U p f s / c := div_nonneg (cost_nonneg _ _) hc.le
  refine ⟨fun s => fee U p f s / c,fun s _ => hf s,?_,?_⟩
  · simp only [div_eq_mul_inv,← sum_mul,one_mul]
    rw [mul_comm c⁻¹]
    exact mul_le_mul_of_nonneg_right (cost_partition p (paths U) f U) (by positivity)
  intro s hs t ht he hk
  by_cases hst : s = t
  · rw [hst,sub_self,abs_zero,mul_zero]
    exact add_nonneg (hf _) (hf _)
  rw [← add_div,le_div_iff₀ hc]
  convert (h s hs t ht he hk hst).estimate hp using 1
  ring

theorem PivotRich.control (h : PivotRich U k f g c) (hc : 0 < c) : Control U k (2/(c*c)) := by
  intro p hp
  have hc' := mul_pos hc hc
  have hf (s) : 0 ≤ (fee U p f s + fee U p g s)/(c*c) :=
    div_nonneg (add_nonneg (cost_nonneg _ _) (cost_nonneg _ _)) hc'.le
  refine ⟨fun s => (fee U p f s + fee U p g s)/(c*c),fun s _ => hf s,?_,?_⟩
  · simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
    rw [mul_right_comm, two_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add
      (cost_partition p (paths U) f U) (cost_partition p (paths U) g U)) (by positivity)
  intro s hs t ht he hk
  by_cases hst : s = t
  · rw [hst,sub_self,abs_zero,mul_zero]
    exact add_nonneg (hf _) (hf _)
  obtain ⟨R,hR,hr⟩ := h s hs t ht he hk hst
  rw [← add_div,le_div_iff₀ hc']
  refine le_trans ?_ (add_le_add
    (via_cost (R:=R) (fun u hu => (hr u hu).1) hp)
    (via_cost (R:=R) (fun u hu => (hr u hu).2) hp))
  rw [← sum_add_distrib]
  calc
    _ = c*n * (c*(n:ℝ)^5*|p s-p t|) := by ring
    _ ≤ R.card * (c*(n:ℝ)^5*|p s-p t|) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ ≤ _ := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro u _
      rw [← mul_add,abs_sub_comm (p t)]
      exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)

theorem Control.mono (h : Control U k c) (hl : c ≤ K) : Control U k K := by
  intro p hp
  obtain ⟨d,hd,hd',he⟩ := h p hp
  exact ⟨d,hd,hd'.trans (mul_le_mul_of_nonneg_right hl (energy_nonneg _ _)),he⟩

end LargeTrees.Completion
