import LargeTrees.Completion.Pools
import LargeTrees.Completion.Tiling

/-! D.3 §3. Short intervals of prescribed parity suffice for
all four choices. The interior pool test uses a subinterval of C.
Compare the central injection in Completion.Counting. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def band (n r : ℕ) (j : Fin 2) := (univ : Finset (Fin n)).filter
  fun x => r ≤ x.val ∧ x.val ≤ r+n/25 ∧ x.val % 2 = j.val
def bit (x : Fin n) : Fin 2 := ⟨x.val%2, Nat.mod_lt _ (by decide)⟩

variable {x y : Fin n} {r : ℕ} {j : Fin 2}

theorem band_spec (h : x ∈ band n r j) :
    r ≤ x.val ∧ x.val ≤ r+n/25 ∧ x.val % 2 = j.val := (mem_filter.mp h).2

theorem band_large (hn : 200 ≤ n) (hr : r+n/25 < n) (j : Fin 2) :
    n ≤ 200*(band n r j).card := by
  let f : Fin (n/100) → Fin n := fun i =>
    ⟨2*((r+1)/2)+j.val+2*i.val,by omega⟩
  have hf : ∀ i ∈ univ, f i ∈ band n r j := by
    intro i _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [f]
    omega
  have hi : Injective f := by
    intro i k he
    have he' := congrArg Fin.val he
    simp only [f] at he'
    exact Fin.ext (by omega)
  have hl := card_le_card_of_injOn f hf hi.injOn
  rw [card_univ,Fintype.card_fin] at hl
  omega

theorem band_central (hn : 200 ≤ n) (hx : x ∈ band n (n/2) j) : x ∈ centralSet n := by
  have := band_spec hx
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem bit_band (hx : x ∈ band n r j) : bit x = j := Fin.ext (band_spec hx).2.2

theorem gap_even (x y : Fin n) (he : bit x = bit y) : oddLen (gap x y) = 0 := by
  rw [gap_parity]
  have he' : x.val % 2 = y.val % 2 := congrArg Fin.val he
  omega

theorem gap_odd (x y : Fin n) (he : bit x ≠ bit y) : oddLen (gap x y) = 1 := by
  rw [gap_parity]
  have he' : x.val % 2 ≠ y.val % 2 := fun h => he (Fin.ext h)
  omega

end LargeTrees.Completion
