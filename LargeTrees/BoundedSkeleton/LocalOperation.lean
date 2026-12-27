import LargeTrees.BoundedSkeleton.TwoBands

/-!
# The local path operation (Younso, `fixed.tex`, "A local path operation")

For `0 ≤ x < y`, `H ≥ 100 (y + 10)`, `w = 2H`: join `U_{w+x}` to `U_{w+y}` using both bands on
`[0, w)`, the sums `[0, 2w)` and one same-side difference `y - x`. Cuts `0 < A < B < C < w` with
`B = H + x - δ/2 + t`, `2C = A + 2H + y + t`; steps `(3,4), (0,1), (2,2)` from the first endpoint and
`(1,3)` from the second. With `δ = 2` (`localOp2`) block zero starts with the alternating indices
`0, 1, -1, -2, 1, 2, 2, 0` and is extended by `f` and `e`; the result is two paths `P₁` (ending at `U_1`)
and `P₂` (starting at `V_1`) which, with a previously built path from `V_a` to `U_{-3-a}`
(`a ∈ {-1, -2}`, either orientation) in between, use the additional sums `-1` and `0` (the paper's
"sum `-1`" plus the absorbed link).

Replayed by computer (16,257 cases) before formalization.
-/

namespace LargeTrees.BoundedSkeleton

open Multiset

/-- **F.3, `δ = 0`.** -/
theorem localOp0 {x y H t A : ℤ} (hx : 0 ≤ x) (hxy : x < y) (hH : 100 * (y + 10) ≤ H)
    (ht1 : 1 ≤ t) (ht2 : t ≤ y - x) (hA1 : 79 * H ≤ 100 * A) (hA2 : 100 * A ≤ 81 * H)
    (hpar : (A + y + t) % 2 = 0) :
    ∃ p₁ p₂ C, 2 * C = A + 2 * H + y + t ∧ PD (p₁ ++ p₂) (false, 2 * H + x) (false, 2 * H + y)
      ({(false, 2 * H + x)} + {(false, 2 * H + y)} + bands 0 (2 * H))
      (Finset.Ico 0 (4 * H)).val {y - x} ∧ (∃ q, p₁ = q ++ [(false, C + x)]) ∧
      ∃ q, p₂ = (true, 2 * A - 1 - (C + x)) :: q := by
  obtain ⟨C, hC⟩ : ∃ C, 2 * C = A + 2 * H + y + t := ⟨(A + 2 * H + y + t) / 2, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B, B = H + x + t := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = C + x - A := ⟨_, rfl⟩
  obtain ⟨p3, h3⟩ := band_PD true (lo := C) (hi := 2 * H) (ent := 2 * H - 1 - x)
    (by omega) (by omega)
  obtain ⟨p0, h0⟩ := band_PD true (lo := 0) (hi := A) (ent := 2 * A - 1 - (C + x))
    (by omega) (by omega)
  obtain ⟨p2, h2⟩ := band_PD true (lo := B) (hi := C) (ent := 2 * B - 1 - e)
    (by omega) (by omega)
  obtain ⟨p1, h1⟩ := band_PD true (lo := A) (hi := B) (ent := 2 * C - 1 - (2 * H + y))
    (by omega) (by omega)
  rw [Bool.not_true, show C + 2 * H - 1 - (2 * H - 1 - x) = C + x by ring] at h3
  rw [Bool.not_true, show (0 : ℤ) + A - 1 - (2 * A - 1 - (C + x)) = e by omega] at h0
  rw [Bool.not_true, show B + C - 1 - (2 * B - 1 - e) = H + y by omega] at h2
  rw [Bool.not_true, show A + B - 1 - (2 * C - 1 - (2 * H + y)) = H + x by omega] at h1
  have P := ((PD.single (false, 2 * H + x)).join h3).join
    ((h0.join h2).join (h1.reverse.join (PD.single (false, 2 * H + y))))
  obtain ⟨q3, hq3⟩ := h3.last
  obtain ⟨q0, hq0⟩ := h0.head
  refine ⟨_, _, C, hC, ⟨P.head, P.last, ?_, ?_, ?_⟩, ⟨[(false, 2 * H + x)] ++ q3, by
    rw [hq3, List.append_assoc]⟩, ⟨q0 ++ p2 ++ (p1.reverse ++ [(false, 2 * H + y)]), by
    rw [hq0]; rfl⟩⟩
  · rw [P.verts, ← bands_add (show (0 : ℤ) ≤ C by omega) (show C ≤ 2 * H by omega),
      ← bands_add (show (0 : ℤ) ≤ B by omega) (show B ≤ C by omega),
      ← bands_add (show (0 : ℤ) ≤ A by omega) (show A ≤ B by omega)]
    abel
  · have hI : (Finset.Ico 0 (2 * A - 1)).val + {2 * A - 1} + (Finset.Ico (2 * A) (2 * B - 1)).val +
        {2 * B - 1} + (Finset.Ico (2 * B) (2 * C - 1)).val + {2 * C - 1} +
        (Finset.Ico (2 * C) (4 * H - 1)).val + {4 * H - 1} = (Finset.Ico 0 (4 * H)).val := by
      rw [Ico_snoc_gen (by omega) rfl, Ico_add_gen (by omega) (by omega) (by omega),
        Ico_snoc_gen (by omega) (by omega), Ico_add_gen (by omega) (by omega) (by omega),
        Ico_snoc_gen (by omega) (by omega), Ico_add_gen (by omega) (by omega) (by omega),
        Ico_snoc_gen (by omega) (by omega)]
      exact Ico_congr_gen (by omega)
    rw [P.sums, ← hI]
    simp only [lk_ft, lk_tf, lk_ff]
    rw [show 2 * H + x + (2 * H - 1 - x) = 4 * H - 1 by ring,
      show C + x + (2 * A - 1 - (C + x)) = 2 * A - 1 by ring,
      show e + (2 * B - 1 - e) = 2 * B - 1 by ring,
      show 2 * C - 1 - (2 * H + y) + (2 * H + y) = 2 * C - 1 by ring,
      show 2 * (2 * H) - 1 = 4 * H - 1 by ring, show (2 : ℤ) * 0 = 0 by ring]
    abel
  · rw [P.diffs]
    simp only [ld_ft, ld_tf, ld_ff, add_zero, zero_add]
    rw [abs_of_pos (by omega)]
    congr 1
    ring

/-- **F.3, `δ = 2`.** Two paths, to be joined through a previously built path from `V_a` to
`U_{-3-a}`, `a ∈ {-1, -2}`; the links into that path spend the sums `-1` and `0`. -/
theorem localOp2 {x y H t A : ℤ} (hx : 0 ≤ x) (hxy : x < y) (hH : 100 * (y + 10) ≤ H)
    (ht1 : 1 ≤ t) (ht2 : t ≤ y - x) (hA1 : 79 * H ≤ 100 * A) (hA2 : 100 * A ≤ 81 * H)
    (hpar : (A + y + t) % 2 = 0) :
    ∃ p q M₁ M₂ X₁ X₂ D₁ D₂, PD p (false, 2 * H + x) (false, 1) M₁ X₁ D₁ ∧
      PD q (true, 1) (false, 2 * H + y) M₂ X₂ D₂ ∧
      M₁ + M₂ = {(false, 2 * H + x)} + {(false, 2 * H + y)} + bands 0 (2 * H) ∧
      X₁ + X₂ + {-1} + {0} = (Finset.Ico (-1) (4 * H)).val ∧ D₁ + D₂ = {y - x} := by
  obtain ⟨C, hC⟩ : ∃ C, 2 * C = A + 2 * H + y + t := ⟨(A + 2 * H + y + t) / 2, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B, B = H + x - 1 + t := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = 2 * A - 1 - (C + x) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = C + x - A - 2 := ⟨_, rfl⟩
  obtain ⟨p3, h3⟩ := band_PD true (lo := C) (hi := 2 * H) (ent := 2 * H - 1 - x)
    (by omega) (by omega)
  obtain ⟨bu, hu⟩ := band_PD false (lo := 3) (hi := 3 + f) (ent := 5) (by omega) (by omega)
  obtain ⟨bv, hv⟩ := band_PD true (lo := 3 + f) (hi := A) (ent := 5 + 2 * f) (by omega) (by omega)
  obtain ⟨p2, h2⟩ := band_PD true (lo := B) (hi := C) (ent := 2 * B - 1 - e)
    (by omega) (by omega)
  obtain ⟨p1, h1⟩ := band_PD true (lo := A) (hi := B) (ent := 2 * C - 1 - (2 * H + y))
    (by omega) (by omega)
  rw [Bool.not_true, show C + 2 * H - 1 - (2 * H - 1 - x) = C + x by ring] at h3
  rw [Bool.not_false, show (3 : ℤ) + (3 + f) - 1 - 5 = f by ring] at hu
  rw [Bool.not_true, show 3 + f + A - 1 - (5 + 2 * f) = e by omega] at hv
  rw [Bool.not_true, show B + C - 1 - (2 * B - 1 - e) = H + y - 1 by omega] at h2
  rw [Bool.not_true, show A + B - 1 - (2 * C - 1 - (2 * H + y)) = H + x - 1 by omega] at h1
  have P := ((((((PD.single (false, 2 * H + x)).join h3).join hu.reverse).join
    (PD.single (true, 0))).join (PD.single (false, 2))).join (PD.single (true, 2))).join
    (PD.single (false, 1))
  have Q := ((((PD.single (true, 1)).join (PD.single (false, 0))).join hv).join h2).join
    (h1.reverse.join (PD.single (false, 2 * H + y)))
  refine ⟨_, _, _, _, _, _, _, _, P, Q, ?_, ?_, ?_⟩
  · have h03 : bands 0 3 = {(false, 0)} + {(false, 1)} + {(false, 2)} + {(true, 0)} +
        {(true, 1)} + {(true, 2)} := by rfl
    rw [← bands_add (show (0 : ℤ) ≤ C by omega) (show C ≤ 2 * H by omega),
      ← bands_add (show (0 : ℤ) ≤ B by omega) (show B ≤ C by omega),
      ← bands_add (show (0 : ℤ) ≤ A by omega) (show A ≤ B by omega),
      ← bands_add (show (0 : ℤ) ≤ 3 + f by omega) (show 3 + f ≤ A by omega),
      ← bands_add (show (0 : ℤ) ≤ 3 by omega) (show 3 ≤ 3 + f by omega), h03]
    abel
  · have e1 : ({-1} : Multiset ℤ) = (Finset.Ico (-1) 0).val := by
      rw [show (0 : ℤ) = -1 + 1 by norm_num, Ico_one]
    have hI : (Finset.Ico (-1) 0).val + {0} + {1} + {2} + {3} + {4} + {5} +
        (Finset.Ico 6 (2 * f + 5)).val + {2 * f + 5} + (Finset.Ico (2 * f + 6) (2 * A - 1)).val +
        {2 * A - 1} + (Finset.Ico (2 * A) (2 * B - 1)).val + {2 * B - 1} +
        (Finset.Ico (2 * B) (2 * C - 1)).val + {2 * C - 1} + (Finset.Ico (2 * C) (4 * H - 1)).val +
        {4 * H - 1} = (Finset.Ico (-1) (4 * H)).val := by
      rw [Ico_snoc_gen (by omega) (by omega), Ico_snoc_gen (by omega) (by omega),
        Ico_snoc_gen (by omega) (by omega), Ico_snoc_gen (by omega) (by omega),
        Ico_snoc_gen (by omega) (by omega), Ico_snoc_gen (by omega) (by omega),
        Ico_add_gen (by omega) (by omega) (by omega), Ico_snoc_gen (by omega) (by omega),
        Ico_add_gen (by omega) (by omega) (by omega), Ico_snoc_gen (by omega) (by omega),
        Ico_add_gen (by omega) (by omega) (by omega), Ico_snoc_gen (by omega) (by omega),
        Ico_add_gen (by omega) (by omega) (by omega), Ico_snoc_gen (by omega) (by omega),
        Ico_add_gen (by omega) (by omega) (by omega), Ico_snoc_gen (by omega) (by omega)]
      exact Ico_congr_gen (by omega)
    rw [← hI, e1]
    simp only [lk_ft, lk_tf, lk_ff]
    rw [show 2 * H + x + (2 * H - 1 - x) = 4 * H - 1 by ring,
      show C + x + f = 2 * A - 1 by omega,
      show e + (2 * B - 1 - e) = 2 * B - 1 by ring,
      show 2 * C - 1 - (2 * H + y) + (2 * H + y) = 2 * C - 1 by ring,
      show 2 * (2 * H) - 1 = 4 * H - 1 by ring, show (2 : ℤ) * 3 = 6 by ring,
      show 2 * (3 + f) - 1 = 2 * f + 5 by ring, show 2 * (3 + f) = 2 * f + 6 by ring,
      show (0 : ℤ) + (5 + 2 * f) = 2 * f + 5 by ring,
      show (5 : ℤ) + 0 = 5 by ring, show (0 : ℤ) + 2 = 2 by ring, show (2 : ℤ) + 2 = 4 by ring,
      show (2 : ℤ) + 1 = 3 by ring, show (1 : ℤ) + 0 = 1 by ring]
    abel
  · simp only [ld_ft, ld_tf, ld_ff, add_zero, zero_add]
    rw [abs_of_pos (by omega)]
    congr 1
    ring

end LargeTrees.BoundedSkeleton
