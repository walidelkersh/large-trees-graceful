import LargeTrees.Rows.Targets

/-!
# Targets with both ends prescribed
-/

namespace LargeTrees.Rows
open Finset

/-- Targets of a path with `l` steps: interior labels in `[lo, hi]`, and twice the labels and twice the lengths are pairwise
`Δ` apart (each kind for itself) and `Δ` away from `X`. -/
structure Spaced (z : ℕ → ℤ) (X : Finset ℤ) (lo hi Δ : ℤ) (l : ℕ) : Prop where
  mem : ∀ i, 1 ≤ i → i < l → lo ≤ z i ∧ z i ≤ hi
  lab : ∀ i, 1 ≤ i → i < l → ∀ j, 1 ≤ j → j < i → Δ ≤ |2 * z i - 2 * z j|
  labX : ∀ i, 1 ≤ i → i < l → ∀ a ∈ X, Δ ≤ |2 * z i - a|
  len : ∀ i < l, ∀ j < i, Δ ≤ |abs (z (i+1) - z i) - abs (z (j+1) - z j)|
  lenX : ∀ i < l, ∀ a ∈ X, Δ ≤ |abs (z (i+1) - z i) - a|

theorem Sepa.start (s : ℤ) (X : Finset ℤ) (lo hi : ℤ) {Δ : ℤ} (hΔ : 1 ≤ Δ) (n : ℕ)
    (hc : ((3 * X.card + 3 * n : ℕ) : ℤ) * (2*Δ+1) < hi - lo) : ∃ z : ℕ → ℤ, z 0 = s ∧ Sepa z X lo hi Δ n := by
  induction n with
  | zero => exact ⟨fun _ => s, rfl, ⟨fun i h1 h2 => by omega, fun i h1 h2 => by omega, fun i h1 h2 => by omega,
      fun i h => by omega, fun i h => by omega⟩⟩
  | succ n ih =>
    obtain ⟨z, h0, hz⟩ := ih ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by omega)).trans_lt hc)
    obtain ⟨w, _, hw⟩ := hz.extend (E:=∅) hΔ ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by rw [card_empty]; omega)) (by omega)).trans_lt hc)
    exact ⟨_, by rw [Function.update_of_ne (by omega)]; exact h0, hw⟩

/-- **Targets exist.** -/
theorem targets (s t : ℤ) (X : Finset ℤ) {lo hi Δ : ℤ} (hΔ : 1 ≤ Δ) {l : ℕ} (hl : 3 ≤ l)
    (hc : ((5 * X.card + 5 * l + 6 : ℕ) : ℤ) * (4*Δ+1) < hi - lo) :
    ∃ z : ℕ → ℤ, z 0 = s ∧ z l = t ∧ Spaced z X lo hi Δ l := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 2 := ⟨l-2, by omega⟩
  let X' := insert (2*t) X
  have hX' : X'.card ≤ X.card + 1 := card_insert_le _ _
  have hsub : ∀ a ∈ X, a ∈ X' := fun a ha => mem_insert_of_mem ha
  obtain ⟨z, h0, hz⟩ := Sepa.start s X' lo hi (Δ:=2*Δ) (by omega) n
    ((mul_le_mul (Nat.cast_le.2 (by omega)) (by omega) (by omega) (by positivity)).trans_lt hc)
  let d : ℕ → ℤ := fun j => |z (j+1) - z j|
  let E : Finset ℤ := {(t + z n) / 2} ∪ (X.image (fun a => t + a) ∪ (X.image (fun a => t - a) ∪
    ((range n).image (fun j => t + d j) ∪ (range n).image (fun j => t - d j))))
  have hE : E.card ≤ 1 + (X.card + (X.card + (n + n))) := by
    refine (card_union_le _ _).trans (add_le_add (card_singleton _).le ((card_union_le _ _).trans (add_le_add card_image_le
      ((card_union_le _ _).trans (add_le_add card_image_le ((card_union_le _ _).trans (add_le_add ?_ ?_)))))))
    · exact card_image_le.trans_eq (card_range n)
    · exact card_image_le.trans_eq (card_range n)
  obtain ⟨w, hw, hz'⟩ := hz.extend (E:=E) (by omega)
    ((mul_le_mul (Nat.cast_le.2 (by omega)) (by omega) (by omega) (by positivity)).trans_lt hc)
  have b1 : 2*Δ ≤ |w - (t + z n) / 2| := hw _ (mem_union_left _ (mem_singleton_self _))
  have b2 {a} (ha : a ∈ X) : 2*Δ ≤ |w - (t + a)| := hw _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ ha)))
  have b3 {a} (ha : a ∈ X) : 2*Δ ≤ |w - (t - a)| :=
    hw _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ ha))))
  have b4 {j} (hj : j < n) : 2*Δ ≤ |w - (t + d j)| := hw _ (mem_union_right _ (mem_union_right _ (mem_union_right _
    (mem_union_left _ (mem_image_of_mem (fun j => t + d j) (mem_range.2 hj))))))
  have b5 {j} (hj : j < n) : 2*Δ ≤ |w - (t - d j)| := hw _ (mem_union_right _ (mem_union_right _ (mem_union_right _
    (mem_union_right _ (mem_image_of_mem (fun j => t - d j) (mem_range.2 hj))))))
  have b6 : 2*Δ ≤ |2 * z n - 2 * t| := hz.labX n (by omega) le_rfl _ (mem_insert_self _ _)
  set z₁ := Function.update z (n+1) w with hz₁
  have v0 {i} (hi : i ≤ n) : z₁ i = z i := Function.update_of_ne (by omega) _ _
  have v1 : z₁ (n+1) = w := Function.update_self _ _ _
  have u1 {i} (hi : i ≤ n+1) : Function.update z₁ (n+2) t i = z₁ i := Function.update_of_ne (by omega) _ _
  have u2 : Function.update z₁ (n+2) t (n+2) = t := Function.update_self _ _ _
  refine ⟨Function.update z₁ (n+2) t, by rw [u1 (by omega), v0 (by omega), h0], u2, ⟨fun i h1 h2 => ?_, fun i h1 h2 j h3 h4 => ?_,
    fun i h1 h2 a ha => ?_, fun i hi j hj => ?_, fun i hi a ha => ?_⟩⟩
  · rw [u1 (by omega)]; exact hz'.mem i h1 (by omega)
  · rw [u1 (by omega), u1 (by omega)]; have := hz'.lab i h1 (by omega) j h3 h4; omega
  · rw [u1 (by omega)]; have := hz'.labX i h1 (by omega) a (hsub a ha); omega
  · rw [u1 (show j ≤ n+1 by omega), u1 (show j+1 ≤ n+1 by omega), u1 (show i ≤ n+1 by omega)]
    rcases Nat.lt_or_ge i (n+1) with h1 | h1
    · rw [u1 (show i+1 ≤ n+1 by omega)]; have := hz'.len i h1 j hj; omega
    · obtain rfl : i = n+1 := by omega
      rw [u2, v1, abs_sub_comm t w]
      rcases Nat.lt_or_ge j n with h2 | h2
      · rw [v0 (show j+1 ≤ n by omega), v0 h2.le]
        have := far_abs (b4 h2) (b5 h2)
        simp only [d] at this
        omega
      · obtain rfl : j = n := by omega
        rw [v1, v0 le_rfl]
        have h5 := far_two b1 (by omega)
        rcases abs_cases (w - t) with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rcases abs_cases (w - z j) with ⟨h7, _⟩ | ⟨h7, _⟩ <;> rw [h6, h7] <;>
          rcases le_abs.1 h5 with h8 | h8 <;> rcases le_abs.1 b6 with h9 | h9 <;> rw [le_abs] <;> omega
  · rw [u1 (show i ≤ n+1 by omega)]
    rcases Nat.lt_or_ge i (n+1) with h1 | h1
    · rw [u1 (show i+1 ≤ n+1 by omega)]; have := hz'.lenX i h1 a (hsub a ha); omega
    · obtain rfl : i = n+1 := by omega
      rw [u2, v1, abs_sub_comm t w]
      have := far_abs (b2 ha) (b3 ha)
      omega

end LargeTrees.Rows
