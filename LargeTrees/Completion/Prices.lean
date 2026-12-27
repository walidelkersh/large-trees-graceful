import LargeTrees.Completion.Dual
import LargeTrees.Completion.Round

/-! Price identities and the application of the dual criterion to D.3.
The two-dimensional space of prices below vanishes on every legal row
and on all balanced inventories. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Rounding RandomTree.Fractional

abbrev Price (n : ℕ) := Slot n → ℝ
abbrev Tariff := Part → ℝ

def charge (p : Price n) (S : Finset (Slot n)) := ∑ s ∈ S, p s
def energy (U : Finset (Slot n)) (p : Price n) :=
  ∑ z ∈ paths U, |charge p (face z)|
def errorSum (U : Finset (Slot n)) (p q : Price n) :=
  ∑ s ∈ U, |p s - q s|
def bill (α : Tariff) (v : Inventory) : ℝ := ∑ j, v j * α j
def neutral (b d : ℝ) : Tariff
  | .ep | .op => -(6*b+7*d)
  | .label => b
  | .ed | .od => d
def restrictPrice (U : Finset (Slot n)) (p : Price n) := fun i : ↥U => p i.val

def PriceBound (U : Finset (Slot n)) (K : ℝ) :=
  ∀ p : Price n, ∃ b d : ℝ,
    (n:ℝ)^6 * errorSum U p (neutral b d ∘ part) ≤ K * energy U p

def Start (U : Finset (Slot n)) (δ C : ℝ) :=
  ∃ w : PathIn U → ℝ, (∀ z, 1/(n:ℝ)^6 ≤ w z ∧ w z + 1/(n:ℝ)^6 ≤ C/(n:ℝ)^6) ∧
    ∀ i, |1 - load (block U) w i| ≤ δ

variable {U : Finset (Slot n)} {K C δ : ℝ}

theorem bill_eq (α : Tariff) (v : Inventory) :
    bill α v = v .ep*α .ep + v .op*α .op + v .label*α .label +
      v .ed*α .ed + v .od*α .od := by
  rw [bill,show (univ : Finset Part) = {.ep,.op,.label,.ed,.od} by decide]
  simp [add_assoc]

theorem charge_classes (α : Tariff) (S : Finset (Slot n)) :
    charge (α ∘ part) S = bill α (profile S) := by
  rw [charge,← sum_fiberwise S part,bill]
  apply sum_congr rfl
  intro j _
  change (∑ i ∈ group S j, α (part i)) = _
  have he : (∑ i ∈ group S j, α (part i)) = ∑ _ ∈ group S j, α j :=
    sum_congr rfl fun _ hi => congrArg α (mem_filter.mp hi).2
  rw [he,sum_const,nsmul_eq_mul]
  rfl

theorem neutral_bill {v : Inventory} (hv : Balanced v) (b d : ℝ) : bill (neutral b d) v = 0 := by
  have h₁ : (v .label:ℝ) = 6*((v .ep:ℝ)+v .op) := by
    exact_mod_cast hv.positions
  have h₂ : (v .ed:ℝ) + v .od = 7*((v .ep:ℝ)+v .op) := by
    exact_mod_cast hv.lengths
  rw [bill_eq]
  simp only [neutral]
  linarith only [congrArg (fun x : ℝ => x*b) h₁,congrArg (fun x : ℝ => x*d) h₂]

theorem value_row (p : Price n) (z : PathIn U) :
    value (matrix (block U)) (restrictPrice U p) z = charge p (face z.val) := by
  have he : (block U z).image Subtype.val = face z.val := within_image (legal z).1
  rw [charge,← he,sum_image Subtype.val_injective.injOn]
  simp only [value,dot,matrix,inc,ite_mul,one_mul,zero_mul,← sum_filter,filter_univ_mem,
    restrictPrice]

theorem variation_eq (p : Price n) : variation (matrix (block U)) (restrictPrice U p) = energy U p := by
  simp only [variation,value_row]
  exact sum_attach (paths U) (fun z => |charge p (face z)|)

theorem price_error (p q : Price n) :
    (∑ i : ↥U, |restrictPrice U p i - restrictPrice U q i|) = errorSum U p q := sum_attach U (fun i => |p i - q i|)

theorem neutral_row (b d : ℝ) (z : PathIn U) : charge (neutral b d ∘ part) (face z.val) = 0 := by
  have h := (tiled_path z).inventory_balanced
  rw [inventory_bag] at h
  rw [charge_classes,neutral_bill h]

theorem neutral_residual (hb : Balanced (profile U)) (b d : ℝ) (w : PathIn U → ℝ) :
    dot (restrictPrice U (neutral b d ∘ part)) (1 - loads (matrix (block U)) w) = 0 := by
  rw [dot_sub,dot_loads]
  have h : dot (restrictPrice U (neutral b d ∘ part)) 1 = 0 := by
    simp only [dot,Pi.one_apply,one_mul,restrictPrice]
    refine (sum_attach U (neutral b d ∘ part)).trans ?_
    exact (charge_classes _ _).trans (neutral_bill hb b d)
  simp only [h,value_row,neutral_row,mul_zero,sum_const_zero,sub_zero]

theorem extend_price (p : ↥U → ℝ) : ∃ q : Price n, restrictPrice U q = p := by
  refine ⟨fun i => if h : i ∈ U then p ⟨i,h⟩ else 0,?_⟩
  funext i
  simp [restrictPrice,i.property]

theorem energy_nonneg (U : Finset (Slot n)) (p : Price n) : 0 ≤ energy U p := sum_nonneg fun _ _ => abs_nonneg _

theorem PriceBound.matching (hh : PriceBound U K) (hb : Balanced (profile U)) (hn : 0 < n)
    (hδ : 0 ≤ δ) (hk : δ*K ≤ 1) (hs : Start U δ C) : FractionalMatching U C := by
  obtain ⟨w,hw,he⟩ := hs
  have h₀ : 0 < (n:ℝ)^6 := by positivity
  have herr : ∀ i, |((1:↥U → ℝ) - loads (matrix (block U)) w) i| ≤ δ := by
    intro i
    rw [Pi.sub_apply,Pi.one_apply,load_eq]
    exact he i
  have hprice (p : ↥U → ℝ) : ∃ p' : ↥U → ℝ,
      dot p' (1 - loads (matrix (block U)) w) = 0 ∧
      δ*(∑ i, |p i - p' i|) ≤ 1/(n:ℝ)^6 * variation (matrix (block U)) p := by
    obtain ⟨p,rfl⟩ := extend_price p
    obtain ⟨b,d,h⟩ := hh p
    refine ⟨_,neutral_residual hb b d w,?_⟩
    rw [price_error,variation_eq,div_mul_eq_mul_div,one_mul,le_div_iff₀ h₀]
    linarith only [mul_le_mul_of_nonneg_left h hδ,
      mul_le_mul_of_nonneg_right hk (energy_nonneg U p)]
  obtain ⟨u,hu,hu'⟩ := correct_modulo hw (by positivity) herr hprice
  refine ⟨u,hu,?_⟩
  intro i
  have hi := congrFun hu' i
  rw [load_eq] at hi
  exact hi

end LargeTrees.Completion
