import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Separated targets

Targets `z 0 = s, z 1, ..., z l = t` in the middle fifth such that the numbers `2 z i` and `|z (j+1) - z j|` are pairwise
at least `Δ` apart and at least `Δ` away from a given finite set.
-/

namespace LargeTrees.Rows
open Finset

/-- A point of an interval away from finitely many points. -/
theorem away {lo hi Δ : ℤ} {B : Finset ℤ} (hΔ : 0 ≤ Δ) (h : (B.card : ℤ) * (2*Δ+1) < hi - lo) :
    ∃ w, lo ≤ w ∧ w ≤ hi ∧ ∀ b ∈ B, Δ ≤ |w - b| := by
  refine Classical.byContradiction fun hn => ?_
  have h1 : Icc lo hi ⊆ B.biUnion fun b => Icc (b - Δ) (b + Δ) := fun w hw => by
    obtain ⟨h2, h3⟩ := mem_Icc.1 hw
    refine Classical.byContradiction fun h4 => hn ⟨w, h2, h3, fun b hb => ?_⟩
    refine Classical.byContradiction fun h5 => h4 (mem_biUnion.2 ⟨b, hb, mem_Icc.2 ?_⟩)
    have := abs_lt.1 (not_le.1 h5)
    constructor <;> linarith
  have h2 := (card_le_card h1).trans card_biUnion_le
  simp only [Int.card_Icc] at h2
  rw [sum_congr rfl fun b _ => show (b + Δ + 1 - (b - Δ)).toNat = (2*Δ+1).toNat by congr 1; ring, sum_const, smul_eq_mul] at h2
  have h3 : ((hi + 1 - lo).toNat : ℤ) ≤ (B.card * (2*Δ+1).toNat : ℕ) := by exact_mod_cast h2
  have h4 := Int.self_le_toNat (hi + 1 - lo)
  rw [Nat.cast_mul, Int.toNat_of_nonneg (by linarith : 0 ≤ 2*Δ+1)] at h3
  linarith

/-- Conditions on the first `n` targets after `z 0`. -/
structure Sepa (z : ℕ → ℤ) (X : Finset ℤ) (lo hi Δ : ℤ) (n : ℕ) : Prop where
  mem : ∀ i, 1 ≤ i → i ≤ n → lo ≤ z i ∧ z i ≤ hi
  lab : ∀ i, 1 ≤ i → i ≤ n → ∀ j, 1 ≤ j → j < i → Δ ≤ |2 * z i - 2 * z j|
  labX : ∀ i, 1 ≤ i → i ≤ n → ∀ a ∈ X, Δ ≤ |2 * z i - a|
  len : ∀ i < n, ∀ j < i, Δ ≤ |abs (z (i+1) - z i) - abs (z (j+1) - z j)|
  lenX : ∀ i < n, ∀ a ∈ X, Δ ≤ |abs (z (i+1) - z i) - a|

theorem far_abs {w y a Δ : ℤ} (h1 : Δ ≤ |w - (y + a)|) (h2 : Δ ≤ |w - (y - a)|) : Δ ≤ |abs (w - y) - a| := by
  rcases abs_cases (w - y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · rwa [show w - y - a = w - (y + a) by ring]
  · rw [show -(w - y) - a = -(w - (y - a)) by ring, abs_neg]; exact h2

theorem far_two {w a Δ : ℤ} (h : Δ ≤ |w - a / 2|) (hΔ : 1 ≤ Δ) : Δ ≤ |2 * w - a| := by
  rcases le_abs.1 h with h | h <;> rw [le_abs]
  · left; omega
  · right; omega

/-- Extend the targets by one, keeping away from extra points `E`. -/
theorem Sepa.extend {z : ℕ → ℤ} {X E : Finset ℤ} {lo hi Δ : ℤ} {n : ℕ} (h : Sepa z X lo hi Δ n) (hΔ : 1 ≤ Δ)
    (hc : ((3 * X.card + 3 * n + E.card : ℕ) : ℤ) * (2*Δ+1) < hi - lo) :
    ∃ w, (∀ a ∈ E, Δ ≤ |w - a|) ∧ Sepa (Function.update z (n+1) w) X lo hi Δ (n+1) := by
  let d : ℕ → ℤ := fun j => |z (j+1) - z j|
  let B : Finset ℤ := E ∪ (X.image (fun a => a / 2) ∪ (X.image (fun a => z n + a) ∪ (X.image (fun a => z n - a) ∪
    ((range n).image (fun j => z (j+1)) ∪ ((range n).image (fun j => z n + d j) ∪ (range n).image (fun j => z n - d j))))))
  have hB : B.card ≤ 3 * X.card + 3 * n + E.card := by
    have c1 := card_union_le E (X.image (fun a => a / 2) ∪ (X.image (fun a => z n + a) ∪ (X.image (fun a => z n - a) ∪
      ((range n).image (fun j => z (j+1)) ∪ ((range n).image (fun j => z n + d j) ∪ (range n).image (fun j => z n - d j))))))
    have c2 := card_union_le (X.image (fun a => a / 2)) (X.image (fun a => z n + a) ∪ (X.image (fun a => z n - a) ∪
      ((range n).image (fun j => z (j+1)) ∪ ((range n).image (fun j => z n + d j) ∪ (range n).image (fun j => z n - d j)))))
    have c3 := card_union_le (X.image (fun a => z n + a)) (X.image (fun a => z n - a) ∪
      ((range n).image (fun j => z (j+1)) ∪ ((range n).image (fun j => z n + d j) ∪ (range n).image (fun j => z n - d j))))
    have c4 := card_union_le (X.image (fun a => z n - a))
      ((range n).image (fun j => z (j+1)) ∪ ((range n).image (fun j => z n + d j) ∪ (range n).image (fun j => z n - d j)))
    have c5 := card_union_le ((range n).image (fun j => z (j+1))) ((range n).image (fun j => z n + d j) ∪ (range n).image (fun j => z n - d j))
    have c6 := card_union_le ((range n).image (fun j => z n + d j)) ((range n).image (fun j => z n - d j))
    have i1 := card_image_le (s:=X) (f:=fun a => a / 2)
    have i2 := card_image_le (s:=X) (f:=fun a => z n + a)
    have i3 := card_image_le (s:=X) (f:=fun a => z n - a)
    have i4 := card_image_le (s:=range n) (f:=fun j => z (j+1))
    have i5 := card_image_le (s:=range n) (f:=fun j => z n + d j)
    have i6 := card_image_le (s:=range n) (f:=fun j => z n - d j)
    rw [card_range] at i4 i5 i6
    refine c1.trans ?_
    omega
  obtain ⟨w, h1, h2, h3⟩ := away (lo:=lo) (hi:=hi) (Δ:=Δ) (B:=B) (by omega)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 hB) (by omega)).trans_lt hc)
  have b1 {a} (ha : a ∈ X) : Δ ≤ |w - a / 2| := h3 _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ ha)))
  have b2 {a} (ha : a ∈ X) : Δ ≤ |w - (z n + a)| :=
    h3 _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ ha))))
  have b3 {a} (ha : a ∈ X) : Δ ≤ |w - (z n - a)| :=
    h3 _ (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ ha)))))
  have b4 {j} (hj : j < n) : Δ ≤ |w - z (j+1)| := h3 _ (mem_union_right _ (mem_union_right _ (mem_union_right _
    (mem_union_right _ (mem_union_left _ (mem_image_of_mem (fun j => z (j+1)) (mem_range.2 hj)))))))
  have b5 {j} (hj : j < n) : Δ ≤ |w - (z n + d j)| := h3 _ (mem_union_right _ (mem_union_right _ (mem_union_right _
    (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem (fun j => z n + d j) (mem_range.2 hj))))))))
  have b6 {j} (hj : j < n) : Δ ≤ |w - (z n - d j)| := h3 _ (mem_union_right _ (mem_union_right _ (mem_union_right _
    (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem (fun j => z n - d j) (mem_range.2 hj))))))))
  have u1 {i} (hi : i ≤ n) : Function.update z (n+1) w i = z i := Function.update_of_ne (by omega) _ _
  have u2 : Function.update z (n+1) w (n+1) = w := Function.update_self _ _ _
  refine ⟨w, fun a ha => h3 a (mem_union_left _ ha), ⟨fun i hi1 hi2 => ?_, fun i hi1 hi2 j hj1 hj2 => ?_, fun i hi1 hi2 a ha => ?_,
    fun i hi j hj => ?_, fun i hi a ha => ?_⟩⟩
  · rcases Nat.lt_or_ge n i with hi | hi
    · obtain rfl : i = n+1 := by omega
      rw [u2]; exact ⟨h1, h2⟩
    · rw [u1 hi]; exact h.mem i hi1 hi
  · rw [u1 (show j ≤ n by omega)]
    rcases Nat.lt_or_ge n i with hi | hi
    · obtain rfl : i = n+1 := by omega
      rw [u2]
      obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      have := b4 (show j < n by omega)
      rw [← mul_sub, abs_mul, abs_two]; linarith
    · rw [u1 hi]; exact h.lab i hi1 hi j hj1 hj2
  · rcases Nat.lt_or_ge n i with hi | hi
    · obtain rfl : i = n+1 := by omega
      rw [u2]; exact far_two (b1 ha) hΔ
    · rw [u1 hi]; exact h.labX i hi1 hi a ha
  · rw [u1 (show j ≤ n by omega), u1 (show j+1 ≤ n by omega)]
    rcases Nat.lt_or_ge i n with hi | hi
    · rw [u1 hi.le, u1 (show i+1 ≤ n by omega)]; exact h.len i hi j hj
    · obtain rfl : i = n := by omega
      rw [u1 le_rfl, u2]
      exact far_abs (b5 hj) (b6 hj)
  · rcases Nat.lt_or_ge i n with hi | hi
    · rw [u1 hi.le, u1 (show i+1 ≤ n by omega)]; exact h.lenX i hi a ha
    · obtain rfl : i = n := by omega
      rw [u1 le_rfl, u2]
      exact far_abs (b2 ha) (b3 ha)

end LargeTrees.Rows
