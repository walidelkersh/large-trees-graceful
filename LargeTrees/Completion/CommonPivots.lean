import LargeTrees.Completion.HalfBuild

/-! D.3 §§3–4. Reserve both forced resources in advance. First
construct one half avoiding its partner's forced resource. Then
construct the second avoiding all the first half. This supplies
the disjointness needed for the integral chain in Templates as well
as two families for the fractional argument of Graceful/Comparisons. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def PivotPlan (U : Finset (Slot n)) (k : ℕ) (f g : Tag n) (s t : Slot n)
    (a : ℝ) (u : Slot n) :=
  ∃ F G : Bag n, amount G ≤ 1 ∧
    F + G + unitSlot s + unitSlot t + unitSlot u ≤ bag U ∧
    CanBuildHalf U k f g s u a F ∧ CanBuildHalf U k f g t u a G

def AtPivot (U : Finset (Slot n)) (k : ℕ) (f g : Tag n) (s t : Slot n)
    (c : ℝ) (u : Slot n) :=
  Family U k k s u (leg f g s u) (c*(n:ℝ)^5) ∧
  Family U k k t u (leg f g t u) (c*(n:ℝ)^5)

variable {a c : ℝ} {U : Finset (Slot n)} {k : ℕ} {f g : Tag n} {s t u : Slot n}

theorem PivotPlan.realize (hp : PivotPlan U k f g s t a u) (hk : k ≤ 1)
    (ha : 0 < a) (hn : 0 < n) (hc : c ≤ a^5) :
    (∃ D, TwoPatches U k k s t D) ∧ AtPivot U k f g s t c u := by
  obtain ⟨F,G,hG,hjoint,hs,ht⟩ := hp
  have hs' := hs (G + unitSlot t) (by convert hjoint using 1; ac_rfl)
    (by rw [amount_add,amount_unit]; omega)
  obtain ⟨B,⟨x,y,hB⟩,hb⟩ := hs'.select ha hn
  have ht' := ht (B + unitSlot s) (by convert hb using 1; ac_rfl)
    (by rw [amount_add,amount_unit,hB.size]; omega)
  obtain ⟨C,hC,hc'⟩ := ht'.select ha hn
  refine ⟨⟨B + C + unitSlot u,u,B,C,⟨x,y,hB⟩,hC,rfl,?_⟩,hs'.family hc,ht'.family hc⟩
  convert hc' using 1
  ac_rfl

theorem pivot_lists (hp : Many (a*n) (PivotPlan U k f g s t a)) (hk : k ≤ 1)
    (ha : 0 < a) (hn : 0 < n) (h₁ : c ≤ a) (h₅ : c ≤ a^5) :
    (∃ D, TwoPatches U k k s t D) ∧
    ∃ R : Finset (Slot n), c*n ≤ R.card ∧ ∀ u ∈ R, AtPivot U k f g s t c u := by
  obtain ⟨R,hR,h⟩ := hp
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < a*n).trans_le hR))
  have hh (v) (hv : v ∈ R) := (h v hv).realize hk ha hn h₅
  exact ⟨(hh u hu).1,R,(mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)).trans hR,
    fun v hv => (hh v hv).2⟩

theorem own_capacity {D B : Bag n} (h : D + B + unitSlot s + unitSlot u ≤ bag U) :
    B + unitSlot s + unitSlot u ≤ bag U := by
  rw [add_assoc D,add_assoc D] at h
  exact le_trans le_add_self h

end LargeTrees.Completion
