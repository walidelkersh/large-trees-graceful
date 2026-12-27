import LargeTrees.BoundedSkeleton.AlphaLabellings

/-!
# Indexed path (`chains.tex`, "Indexed path")

`cls w M a` is the multiset `|(s - w) M + a|`, `0 ≤ s < 2w`: for `0 < a < M` these are the positive
integers below `w M` in the residue classes `± a` modulo `M`.

For an endpoint order `v` of widths `(w, w)` from `j` the path

`A = (w+2j)M + 2a → ipath 0 → … → ipath (2w-1) → B = (w+j)M + a`

adds exactly the ranks `B, cls w M a` and exactly the lengths `B, cls w M (2a)`.
-/

namespace LargeTrees.ManyLeaves

open Multiset LargeTrees.BoundedSkeleton

/-- Positive integers below `w M` congruent to `± a` modulo `M`. -/
def cls (w : ℕ) (M a : ℤ) : Multiset ℤ := (range (2 * w)).map fun s : ℕ => |((s : ℤ) - w) * M + a|

/-- `a` and `M - a` give the same classes. -/
theorem cls_refl (w : ℕ) (M a : ℤ) : cls w M (M - a) = cls w M a := by
  have h : (range (2 * w)).map (fun s => 2 * w - 1 - s) = range (2 * w) :=
    map_range_self (fun x hx => by omega) fun x hx y hy h => by omega
  unfold cls
  conv_rhs => rw [← h, map_map]
  refine map_congr rfl fun s hs => ?_
  have hs' := mem_range.1 hs
  have e : ((2 * w - 1 - s : ℕ) : ℤ) = 2 * w - 1 - s := by omega
  simp only [Function.comp_apply, e]
  rw [← abs_neg]; congr 1; ring

/-- Ranks of the indexed path. -/
def ipath (w : ℕ) (M a : ℤ) (v : ℕ → ℕ) (k : ℕ) : ℤ :=
  if k % 2 = 0 then v k * M + a else ((w : ℤ) - v k) * M - a

variable {w j : ℕ} {M a : ℤ} {v : ℕ → ℕ}

theorem ipath_ranks (h : IsEO w 0 j v) (ha : 0 < a) (haM : a < M) :
    (range (2 * w)).map (ipath w M a v) = cls w M a := by
  have hb : ∀ k < 2 * w, v k < w := fun k hk => by
    have := h.bound (Nat.zero_le 1) (k := k) (by omega)
    split_ifs at this <;> omega
  let σ : ℕ → ℕ := fun k => if k % 2 = 0 then w + v k else v k
  have hσ : (range (2 * w)).map σ = range (2 * w) := by
    refine map_range_self (fun k hk => ?_) fun k hk k' hk' he => ?_
    · have := hb k hk
      simp only [σ]; split_ifs <;> omega
    · have h1 := hb k hk
      have h2 := hb k' hk'
      simp only [σ] at he
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k <;> obtain ⟨m', rfl | rfl⟩ := Nat.even_or_odd' k'
      · rw [if_pos (by omega), if_pos (by omega)] at he
        have := h.evens.2 (show m ∈ Set.Iio (w + 0) from Set.mem_Iio.2 (by omega))
          (show m' ∈ Set.Iio (w + 0) from Set.mem_Iio.2 (by omega)) (by simp only; omega)
        omega
      · rw [if_pos (by omega), if_neg (by omega)] at he; omega
      · rw [if_neg (by omega), if_pos (by omega)] at he; omega
      · rw [if_neg (by omega), if_neg (by omega)] at he
        have := h.odds.2 (show m ∈ Set.Iio w from Set.mem_Iio.2 (by omega))
          (show m' ∈ Set.Iio w from Set.mem_Iio.2 (by omega)) (by simp only; omega)
        omega
  unfold cls
  conv_rhs => rw [← hσ, map_map]
  refine map_congr rfl fun k hk => ?_
  have hv := hb k (mem_range.1 hk)
  have hM : 0 < M := ha.trans haM
  simp only [ipath, σ, Function.comp_apply]
  split_ifs with hk2
  · push_cast
    rw [show ((w : ℤ) + v k - w) * M + a = v k * M + a by ring, abs_of_pos]
    positivity
  · have h1 : (1 : ℤ) ≤ (w : ℤ) - v k := by omega
    have h2 : 1 * M ≤ ((w : ℤ) - v k) * M := mul_le_mul_of_nonneg_right h1 hM.le
    rw [show ((v k : ℤ) - w) * M + a = -(((w : ℤ) - v k) * M - a) by ring, abs_neg, abs_of_pos]
    linarith

theorem ipath_lengths (h : IsEO w 0 j v) (hj : j < w) (ha : 0 < a) (hM : 0 < M) :
    |ipath w M a v 0 - ((w + 2 * j) * M + 2 * a)| ::ₘ
      |(w + j) * M + a - ipath w M a v (2 * w - 1)| ::ₘ
        ((range (2 * w - 1)).map fun k => |ipath w M a v (k + 1) - ipath w M a v k|) =
      ((w + j) * M + a) ::ₘ cls w M (2 * a) := by
  have hjM : (0 : ℤ) ≤ j * M := by positivity
  have hwM : (0 : ℤ) < w * M := by have : 0 < w := by omega
                                   positivity
  have e1 : |ipath w M a v 0 - ((w + 2 * j) * M + 2 * a)| = (w + j) * M + a := by
    simp only [ipath, Nat.zero_mod, if_true, h.start]
    rw [abs_of_neg] <;> nlinarith
  have hstop : v (2 * w - 1) = w - 1 - j := by simpa using h.stop
  have e2 : |(w + j) * M + a - ipath w M a v (2 * w - 1)| =
      |(((2 * w - 1 : ℕ) : ℤ) - w) * M + 2 * a| := by
    have c1 : ((w - 1 - j : ℕ) : ℤ) = w - 1 - j := by omega
    have c2 : ((2 * w - 1 : ℕ) : ℤ) = 2 * w - 1 := by omega
    simp only [ipath, hstop, if_neg (show ¬ (2 * w - 1) % 2 = 0 by omega), c1, c2]
    congr 1; ring
  have hs : (range (2 * w - 1)).map (fun k => v k + v (k + 1)) = range (2 * w - 1) :=
    map_range_self (fun k hk => h.sums.1 (Set.mem_Iio.2 hk))
      fun k hk k' hk' he => h.sums.2 (Set.mem_Iio.2 hk) (Set.mem_Iio.2 hk') he
  have e3 : ((range (2 * w - 1)).map fun k => |ipath w M a v (k + 1) - ipath w M a v k|) =
      (range (2 * w - 1)).map fun s : ℕ => |((s : ℤ) - w) * M + 2 * a| := by
    conv_rhs => rw [← hs, map_map]
    refine map_congr rfl fun k _ => ?_
    simp only [ipath, Function.comp_apply]
    push_cast
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [if_neg (by omega), if_pos hk, ← abs_neg]; congr 1; ring
    · rw [if_pos (by omega), if_neg (by omega)]; congr 1; ring
  have e4 : cls w M (2 * a) = |(((2 * w - 1 : ℕ) : ℤ) - w) * M + 2 * a| ::ₘ
      (range (2 * w - 1)).map fun s : ℕ => |((s : ℤ) - w) * M + 2 * a| := by
    unfold cls
    conv_lhs => rw [show 2 * w = 2 * w - 1 + 1 by omega, range_succ, map_cons]
  rw [e1, e2, e3, e4]

end LargeTrees.ManyLeaves
