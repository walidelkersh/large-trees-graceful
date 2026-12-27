import Mathlib

/-! Classes 3 and 4, arithmetic of the scale and the starting tree
(`paper.tex` Section 2; TIPCONG is in `Fork/TipCongruence.lean`). -/

namespace LargeTrees.LongChains
open Finset

/-- SCALE with an even number of packets: `n = D Q + E` with `D = 2W+1`, `|E| ≤ D` and `Q` even. -/
theorem scale_even (n W : ℕ) : ∃ (Q : ℕ) (E : ℤ), (n : ℤ) = (2 * W + 1) * Q + E ∧ |E| ≤ 2 * W + 1 ∧ Q % 2 = 0 := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2*W+1 := ⟨_, rfl⟩
  have h1 := Nat.div_add_mod n (2*D)
  have h2 := Nat.mod_lt n (show 0 < 2*D by omega)
  have hD' : (2*(W:ℤ)+1) = D := by rw [hD]; push_cast; ring
  have h3 : (2*(D:ℤ))*((n/(2*D) : ℕ):ℤ) + ((n%(2*D) : ℕ):ℤ) = n := by exact_mod_cast h1
  rw [hD']
  rcases Nat.lt_or_ge D (n%(2*D)) with h | h
  · exact ⟨2*(n/(2*D)) + 2, ((n%(2*D) : ℕ):ℤ) - 2*D, by push_cast at h3 ⊢; linear_combination -h3, abs_le.2 ⟨by omega, by omega⟩, by omega⟩
  · exact ⟨2*(n/(2*D)), ((n%(2*D) : ℕ):ℤ), by push_cast at h3 ⊢; linear_combination -h3, abs_le.2 ⟨by omega, by omega⟩, by omega⟩

private theorem map_sum_multiset {ι α β : Type*} (s : Finset ι) (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]

private theorem Ico_val_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (Ico a b).val + (Ico b c).val = (Ico a c).val :=
  Multiset.Ico_add_Ico_eq_Ico hab hbc

private theorem s_inventory (D e : ℕ) (hD : 1 ≤ D) : ∀ k : ℕ,
    (range (D + 2 * e - 1)).val
      + ∑ i ∈ Ico 1 (k + 1), (Ico (i * D + 2 * e) (i * D + 2 * e + D - 1)).val
      + (Ico 1 (k + 1)).val.map (fun i => i * D + 2 * e - 1)
    = (range ((k + 1) * D + 2 * e - 1)).val
  | 0 => by
    rw [zero_add, Finset.Ico_self 1, Finset.sum_empty, Finset.empty_val, Multiset.map_zero,
      add_zero, add_zero, one_mul]
  | k + 1 => by
    have hk : 1 ≤ k + 1 := Nat.succ_pos k
    have hs1 : ∑ i ∈ Ico 1 (k + 1 + 1), (Ico (i * D + 2 * e) (i * D + 2 * e + D - 1)).val =
        (∑ i ∈ Ico 1 (k + 1), (Ico (i * D + 2 * e) (i * D + 2 * e + D - 1)).val) +
          (Ico ((k + 1) * D + 2 * e) ((k + 1) * D + 2 * e + D - 1)).val :=
      Finset.sum_Ico_succ_top hk _
    have hs2 : (Ico 1 (k + 1 + 1)).val.map (fun i => i * D + 2 * e - 1) =
        {((k + 1) * D + 2 * e - 1)} + (Ico 1 (k + 1)).val.map (fun i => i * D + 2 * e - 1) := by
      rw [Nat.Ico_succ_right_eq_insert_Ico hk,
        Finset.insert_val_of_not_mem (Finset.right_not_mem_Ico (a := 1) (b := k + 1)),
        Multiset.map_cons, ← Multiset.singleton_add]
    rw [hs1, hs2]
    have hre : (range (D + 2 * e - 1)).val
        + ((∑ i ∈ Ico 1 (k + 1), (Ico (i * D + 2 * e) (i * D + 2 * e + D - 1)).val) +
            (Ico ((k + 1) * D + 2 * e) ((k + 1) * D + 2 * e + D - 1)).val)
        + ({((k + 1) * D + 2 * e - 1)} + (Ico 1 (k + 1)).val.map (fun i => i * D + 2 * e - 1)) =
      ((range (D + 2 * e - 1)).val
        + ∑ i ∈ Ico 1 (k + 1), (Ico (i * D + 2 * e) (i * D + 2 * e + D - 1)).val
        + (Ico 1 (k + 1)).val.map (fun i => i * D + 2 * e - 1))
        + {((k + 1) * D + 2 * e - 1)}
        + (Ico ((k + 1) * D + 2 * e) ((k + 1) * D + 2 * e + D - 1)).val := by
      abel
    rw [hre, s_inventory D e hD k]
    set m : ℕ := (k + 1) * D + 2 * e - 1
    have hD1 : 1 ≤ (k + 1) * D := Nat.mul_pos hk hD
    have hm1 : (k + 1) * D + 2 * e = m + 1 := by dsimp [m]; omega
    have hm2 : (k + 1) * D + 2 * e + D - 1 = (k + 1 + 1) * D + 2 * e - 1 := by
      rw [show (k + 1) * D + 2 * e + D = (k + 1 + 1) * D + 2 * e by ring]
    have hle : m + 1 ≤ (k + 1 + 1) * D + 2 * e - 1 := by rw [← hm2, ← hm1]; omega
    rw [hm2, hm1]
    simp only [Finset.range_eq_Ico]
    have hs3 : (Ico 0 m).val + {m} = (Ico 0 (m + 1)).val := by
      rw [← Finset.singleton_val m, ← Nat.Ico_succ_singleton m]
      exact Ico_val_add (Nat.zero_le m) (Nat.le_succ m)
    rw [hs3]
    exact Ico_val_add (Nat.zero_le (m + 1)) hle

private theorem range_map_sub_eq_Ico {S : ℕ} (hS : 1 ≤ S) :
    (range (S - 1)).val.map (fun s => S - 1 - s) = (Ico 1 S).val := by
  have hnd : ((range (S - 1)).val.map (fun s => S - 1 - s)).Nodup := by
    refine (Finset.nodup (range (S - 1))).map_on fun x hx y hy hxy => ?_
    simp only [Finset.mem_val, Finset.mem_range] at hx hy
    omega
  refine (Multiset.Nodup.ext hnd (Finset.nodup (Ico 1 S))).2 fun x => ?_
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨s, hs, rfl⟩
    omega
  · rintro ⟨hx1, hxS⟩
    exact ⟨S - 1 - x, by omega, by omega⟩

end LargeTrees.LongChains
