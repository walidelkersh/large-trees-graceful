import LargeTrees.BoundedSkeleton.MergeSeeds

/-!
# Preparing two seeds for joining at their tips (Younso, `fixed.tex`, "Starting tree")

"Adjust one tail by an odd extension of `4s+1` vertices if needed so that the two tail lengths plus
one have parity `L₁`. Orient both tips low, at ranks `x, y` with cuts `c, d`. Append even paths of
half-widths `d+x+1, c+y+1` respectively and invert both bands of each seed. Both tips now have rank
`z = c+d`. Extend the second by `2q`, `q > z`, invert it and complement. Its high tip has offset `z`
from the cut ... increase `q` until the resulting first chain has length `b₁ ≥ 2D` congruent to `L₁`
modulo four."

Here the chain length is `t + s + 1` (both tails and the joining edge). The block join itself is done
on the chain representation (`BoundedSkeleton/StartingTree.lean`).
-/

namespace LargeTrees.BoundedSkeleton

open Multiset
open scoped Classical

section TipJoin

variable {V : Type*} {T : SimpleGraph V}

/-- Odd fix: the tail grows by `4n + 1` and the tip stays low. -/
theorem Seed.oddFix {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) (hy : ρ t < a) :
    ∃ f' t' ρ' n' a', Seed T C r f' t' ρ' n' a' ∧ ρ' t' < a' ∧ t' = t + (4 * n + 1) ∧
      n' = 5 * n + 1 := by
  have ha := S.alpha.cut_le
  have hyt := S.ρ_lt (le_refl t)
  obtain ⟨ρ', S', h', -⟩ := S.appendOdd hy (v := 2 * n) (by omega)
  refine ⟨_, _, _, _, _, S'.complement, ?_, by ring, by ring⟩
  simp only [Function.comp, compl]
  rw [h']
  omega

/-- Even append of half-width `d + x + 1` at a low tip `x`, then inversion: the tip moves to `a + d`. -/
theorem Seed.lowTo {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) (hy : ρ t < a) (d : ℕ) :
    ∃ f' t' ρ' n' a', Seed T C r f' t' ρ' n' a' ∧ ρ' t' = a + d ∧ ρ' t' < a' ∧
      t' = t + 2 * (d + ρ t + 1) ∧ n' = n + 2 * (d + ρ t + 1) ∧ a' = d + ρ t + 1 + a := by
  obtain ⟨ρ', S', h', -⟩ := S.appendEven hy (v := d + ρ t + 1) (by omega)
  have key : (inv (n + 2 * (d + ρ t + 1)) (d + ρ t + 1 + a) ∘ ρ') (t + 2 * (d + ρ t + 1)) = a + d := by
    simp only [Function.comp, inv]
    rw [h']
    split_ifs <;> omega
  refine ⟨_, _, _, _, _, S'.invert, key, by rw [key]; omega, rfl, rfl, rfl⟩

/-- Even append of half-width `q` at a low tip, inversion, complement: the tip is high at offset
`ρ t` above the new cut. -/
theorem Seed.highAt {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) (hy : ρ t < a) {q : ℕ} (hq : ρ t < q) :
    ∃ f' t' ρ' n' c, Seed T C r f' t' ρ' n' c ∧ ρ' t' = c + ρ t ∧ t' = t + 2 * q ∧
      n' = n + 2 * q := by
  have ha := S.alpha.cut_le
  obtain ⟨ρ', S', h', -⟩ := S.appendEven hy hq
  refine ⟨_, _, _, _, _, S'.invert.complement, ?_, rfl, rfl⟩
  simp only [Function.comp, inv, compl]
  rw [h']
  split_ifs <;> omega

/-- **Tip preparation.** Two seeds become a pair `(A, B)` with `A`'s tip low at rank `x` and `B`'s
tip high at rank `c + x` (`c` = cut of `B`), so that a block join of `A` into `B` at `c` joins the
tips; the joined chain has `t + s + 1 ≥ 2D` edges and any prescribed residue modulo four. -/
theorem Seed.tipPrep {CA CB : Finset V} {rA rB : V} {fA fB : V → ℕ} {tA tB : ℕ}
    {ρA ρB : ℕ → ℕ} {nA aA nB aB : ℕ} (SA : Seed T CA rA fA tA ρA nA aA)
    (SB : Seed T CB rB fB tB ρB nB aB) (D r : ℕ) :
    ∃ f t ρ n₁ a₁ g s σ n₂ c, Seed T CA rA f t ρ n₁ a₁ ∧ Seed T CB rB g s σ n₂ c ∧
      ρ t < a₁ ∧ σ s = c + ρ t ∧ 2 * D ≤ t + s + 1 ∧ (t + s + 1) % 4 = r % 4 ∧
      n₁ + n₂ ≤ 256 * (nA + nB + D + 1) := by
  obtain ⟨fA1, tA1, ρA1, nA1, aA1, A1, hnA1, -, hA1⟩ := SA.orient SA.root True True
  obtain ⟨fB1, tB1, ρB1, nB1, aB1, B1, hnB1, -, hB1⟩ := SB.orient SB.root True True
  replace hA1 := hA1.2 trivial
  replace hB1 := hB1.2 trivial
  obtain ⟨fA2, tA2, ρA2, nA2, aA2, A2, hA2, hnA2, hpar⟩ : ∃ f t ρ n a, Seed T CA rA f t ρ n a ∧
      ρ t < a ∧ n ≤ 5 * nA1 + 1 ∧ (t + tB1 + 1) % 2 = r % 2 := by
    by_cases h : (tA1 + tB1 + 1) % 2 = r % 2
    · exact ⟨_, _, _, _, _, A1, hA1, by omega, h⟩
    · obtain ⟨f', t', ρ', n', a', S', hy', ht', hn'⟩ := A1.oddFix hA1
      exact ⟨f', t', ρ', n', a', S', hy', by omega, by omega⟩
  have hxA := A2.ρ_lt (le_refl tA2)
  have hyB := B1.ρ_lt (le_refl tB1)
  have hcA := A2.alpha.cut_le
  have hcB := B1.alpha.cut_le
  obtain ⟨fA3, tA3, ρA3, nA3, aA3, A3, hzA, hA3, htA3, hnA3, -⟩ := A2.lowTo hA2 aB1
  obtain ⟨fB3, tB3, ρB3, nB3, aB3, B3, hzB, hB3, htB3, hnB3, -⟩ := B1.lowTo hB1 aA2
  obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q, aA2 + aB1 + 1 + D ≤ q ∧ q ≤ aA2 + aB1 + 2 + D ∧
      (tA3 + tB3 + 2 * q + 1) % 4 = r % 4 := by
    by_cases h : (tA3 + tB3 + 2 * (aA2 + aB1 + 1 + D) + 1) % 4 = r % 4
    · exact ⟨_, le_rfl, by omega, h⟩
    · exact ⟨aA2 + aB1 + 2 + D, by omega, le_rfl, by omega⟩
  obtain ⟨fB4, tB4, ρB4, nB4, c, B4, hzB4, htB4, hnB4⟩ := B3.highAt hB3 (q := q) (by omega)
  exact ⟨_, _, _, _, _, _, _, _, _, _, A3, B4, hA3, by omega, by omega, by omega, by omega⟩

end TipJoin

end LargeTrees.BoundedSkeleton
