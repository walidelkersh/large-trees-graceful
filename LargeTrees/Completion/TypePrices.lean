import LargeTrees.Completion.Layers

/-! D.3 §4. The active type prices determine the distance to the
two-parameter space of neutral prices. This implements the dual of
the three-column (or two-column) class correction in the preprint. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def typeRows (U : Finset (Slot n)) (t : Form) :=
  (paths U).filter fun z => profile (face z) = typeVec t

def DenseTypes (U : Finset (Slot n)) (m : Mode) (c : ℝ) :=
  ∀ t, active m t → c * (n:ℝ)^7 ≤ (typeRows U t).card

def repairCost (c K : ℝ) := classCost K + 6 * ((1 + 28*classCost K)/c)
variable {U : Finset (Slot n)} {m : Mode} {c K D δ C : ℝ}

theorem Supported.live_of_mem (hs : Supported m (profile U)) {s : Slot n} (h : s ∈ U) : live m (part s) := by
  by_contra he
  have hh : group U (part s) = ∅ := card_eq_zero.mp (hs (part s) (by simpa using he))
  have hm : s ∈ group U (part s) := mem_filter.mpr ⟨h,rfl⟩
  simp [hh] at hm

theorem tariff_bound (α : Tariff) (h : ∀ t, active m t → |bill α (typeVec t)| ≤ D)
    (j : Part) (hj : live m j) :
    |α j - neutral (α .label) (α .ed) j| ≤ 2*D := by
  cases m with
  | even =>
    have h₀ := h .e0 rfl
    have h₂ := h .e2 rfl
    norm_num [bill_eq,typeVec,combine,abs_le] at h₀ h₂
    cases j <;> simp [live] at hj <;> simp [neutral,abs_le] <;>
      (try constructor) <;> linarith
  | both =>
    have h₀ := h .e0 rfl
    have h₂ := h .e2 rfl
    have h₁ := h .o1 rfl
    norm_num [bill_eq,typeVec,combine,abs_le] at h₀ h₂ h₁
    cases j <;> simp [neutral,abs_le] <;> (try constructor) <;> linarith
  | odd =>
    have h₁ := h .o1 rfl
    have h₃ := h .o3 rfl
    norm_num [bill_eq,typeVec,combine,abs_le] at h₁ h₃
    cases j <;> simp [live] at hj <;> simp [neutral,abs_le] <;>
      (try constructor) <;> linarith

theorem DenseTypes.bill_bound (h : DenseTypes U m c) (α : Tariff) (t : Form) (ht : active m t) :
    c*(n:ℝ)^7 * |bill α (typeVec t)| ≤ energy U (α ∘ part) := by
  apply (mul_le_mul_of_nonneg_right (h t ht) (abs_nonneg _)).trans
  rw [← nsmul_eq_mul,← sum_const]
  have hs : typeRows U t ⊆ paths U := filter_subset _ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun z => |charge (α ∘ part) (face z)|)
    hs (fun _ _ _ => abs_nonneg _))
  exact sum_le_sum fun z hz => by rw [charge_classes,(mem_filter.mp hz).2]

theorem DenseTypes.error (h : DenseTypes U m c) (hs : Supported m (profile U)) (hu : U.card ≤ 3*n)
    (hn : 0 < n) (hc : 0 < c) (α : Tariff) :
    (n:ℝ)^6 * errorSum U (α ∘ part) (neutral (α .label) (α .ed) ∘ part) ≤
      6 * (energy U (α ∘ part) / c) := by
  let E := energy U (α ∘ part)
  let M := E / (c*(n:ℝ)^7)
  have hE : 0 ≤ E := energy_nonneg U _
  have hM : 0 ≤ M := by unfold M; positivity
  have ht (t) (ha : active m t) : |bill α (typeVec t)| ≤ M := by
    unfold M
    rw [le_div_iff₀ (by positivity : 0 < c*(n:ℝ)^7),mul_comm]
    exact h.bill_bound α t ha
  have hx : errorSum U (α ∘ part) (neutral (α .label) (α .ed) ∘ part) ≤
      (U.card:ℝ) * (2*M) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul U _ _ fun _ hi => tariff_bound α ht _ (hs.live_of_mem hi)
  have hv : (U.card:ℝ) ≤ 3*n := by exact_mod_cast hu
  apply (mul_le_mul_of_nonneg_left
    (hx.trans (mul_le_mul_of_nonneg_right hv (by positivity))) (by positivity : 0 ≤ (n:ℝ)^6)).trans
  apply le_of_eq
  unfold M E
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

theorem repairCost_pos (hc : 0 < c) (hk : 0 ≤ K) : 0 < repairCost c K := by
  have := classCost_nonneg hk
  unfold repairCost
  positivity

theorem DenseTypes.prices (h : DenseTypes U m c) (hs : Supported m (profile U)) (hu : U.card ≤ 3*n)
    (hn : 0 < n) (hc : 0 < c) (hp : Separated U) (hk : 0 ≤ K)
    (hK : ∀ k, k < 3 → Control U k K) : PriceBound U (repairCost c K) := by
  intro p
  obtain ⟨α,hα⟩ := class_bound hp hk hK p
  refine ⟨α .label,α .ed,?_⟩
  let t := α ∘ part (n:=n)
  let r := neutral (α .label) (α .ed) ∘ part (n:=n)
  have he : energy U t ≤ (1+28*classCost K)*energy U p := by
    unfold t
    linarith only [energy_change hp p (α ∘ part),hα]
  have hd := div_le_div_of_nonneg_right he hc.le
  rw [mul_div_right_comm _ (energy U p)] at hd
  have h₀ := mul_le_mul_of_nonneg_left (error_triangle U p t r)
    (show 0 ≤ (n:ℝ)^6 by positivity)
  change (n:ℝ)^6 * errorSum U p r ≤ _
  have h₁ : (n:ℝ)^6 * errorSum U t r ≤ 6*(energy U t / c) := h.error hs hu hn hc α
  change (n:ℝ)^6 * errorSum U p t ≤ _ at hα
  unfold repairCost
  linarith only [h₀,hα,h₁,hd]

theorem DenseTypes.matching (h : DenseTypes U m c) (hs : Supported m (profile U)) (hu : U.card ≤ 3*n)
    (hn : 0 < n) (hc : 0 < c) (hp : Separated U) (hk : 0 ≤ K)
    (hK : ∀ k, k < 3 → Control U k K) (hb : Balanced (profile U))
    (hw : Start U (1/repairCost c K) C) : FractionalMatching U C := by
  have hr := repairCost_pos hc hk
  exact (h.prices hs hu hn hc hp hk hK).matching hb hn (by positivity)
    (by rw [div_mul_cancel₀ _ hr.ne']) hw

end LargeTrees.Completion
