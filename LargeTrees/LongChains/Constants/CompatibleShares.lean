import Mathlib

/-!
# Classes 3/4: the shares are compatible

**`shares_ok`**: with strings of length `q = 500`, `K = 1022`, `L = 108000 K` and `a ≈ 2q'` all conditions of `gen_ok` on the shares hold at once, as soon as labels and lengths of the main window leave a gap between `530a` and `1000a`.
In Class 4 `ζL = 15/16 ζD`; the finish needs `1 - ζD` small against `r₀²` with `r₀ ≤ η`.
-/

noncomputable section
namespace LargeTrees.LongChains

/-- The conditions of `gen_ok` from the shares of a layout. Every hole has two strings (`a` is almost `2q'`), its inner packets are 3 (edges: 3.5) for each string, and a share `β/2` of the window stays free for the packets outside the rows. -/
theorem shares_ok {a D lam η η₂ η₃ q' ζD β : ℝ} (β0 : 0 < β) (hβ : β ≤ q'/100) (a1 : 2*q' ≤ a + β/100) (hη : η ≤ q'/100) (g2 : η₂ ≤ β/20) (g3 : η₃ ≤ β/20)
    (l1 : 1 - 1000*a ≤ lam + 14*(108000*1022 : ℕ)*a) (l2 : lam + 14*(108000*1022 : ℕ)*a + 517*a ≤ 1 - β/2) (d1 : 1 - 1000*a ≤ D + 14*(108000*1022 : ℕ)*a) (d2 : D + 14*(108000*1022 : ℕ)*a + 517.5*a ≤ 1 - β/2)
    (z1 : 1 - 1000*a ≤ ζD) (z2 : ζD ≤ 1 - 6*η₂) :
    lam + 14*(108000*1022 : ℕ)*a + ((500:ℕ)+14)*a + 12*η ≤ 1 ∧ lam + 14*(108000*1022 : ℕ)*a + ((500:ℕ)+13)*a + 8*q' + 5*η₃ ≤ 1 ∧ 1 + η ≤ lam + 14*(108000*1022 : ℕ)*a + 1022*a ∧
    D + 14*(108000*1022 : ℕ)*a + ((500:ℕ)+14)*a + 12*η ≤ 1 ∧ D + 14*(108000*1022 : ℕ)*a + ((500:ℕ)+14)*a + 7*q' + 8*η₂ ≤ 1 ∧ 1 + 10*η ≤ D + 14*(108000*1022 : ℕ)*a + 2*((500:ℕ)+10)*a ∧
    900*q' + ((500:ℕ)+30)*a + 10*η ≤ 1022*a ∧ 2*(((500:ℕ):ℝ)+11) ≤ 1022 ∧ ζD + 6*η₂ ≤ 1 ∧ 1 + 10*η ≤ ζD + 2*((500:ℕ)+10)*a ∧ 108000*(1022:ℝ) ≤ (108000*1022 : ℕ) := by
  push_cast at l1 l2 d1 d2 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end LargeTrees.LongChains
