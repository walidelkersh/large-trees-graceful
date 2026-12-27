import LargeTrees.BoundedSkeleton.BandPaths
import LargeTrees.BoundedSkeleton.SplicePaths

/-!
# The final tree (Younso, `fixed.tex`, "Returning paths": the bands complete the labelling)

The start tree with `M` edges is translated by `W` and its prepared edges `u_j < v_j` are replaced
by the band paths of `bandPaths`. With `N = 2W + M`, `U_i = i` and `V_i = N - i`, the labels are
`0..N` and the lengths `1..N`. Chain `i` grows by `bandLen j` for each layer `j` assigned to it.
-/

namespace LargeTrees.BoundedSkeleton

open Multiset

theorem lab_U (N W u : ℕ) : lab N (false, (W : ℤ) + u) = W + u := by
  show ((W : ℤ) + u).toNat = W + u
  omega

theorem labels_final (W M : ℕ) :
    (range (M + 1)).map (· + W) + (bands 0 W).map (lab (2 * W + M)) = range (2 * W + M + 1) := by
  have hI : (Finset.Ico (0 : ℤ) W).val = (range W).map (fun j : ℕ => (j : ℤ)) := by
    rw [show ((W : ℕ) : ℤ) = 0 + (W : ℤ) by ring, Ico_val]
    simp only [zero_add]
  have e1 : (range W).map (fun j : ℕ => lab (2 * W + M) (false, (j : ℤ))) = range W := by
    conv_rhs => rw [← Multiset.map_id (range W)]
    exact map_congr rfl fun j _ => by simp [lab]
  have e2 : (range W).map (fun j : ℕ => lab (2 * W + M) (true, (j : ℤ))) =
      (range W).map (fun j => W + (M + 1) + j) := by
    rw [← map_range_rev W (fun j => W + (M + 1) + j)]
    refine map_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp only [lab, if_true]
    omega
  rw [bands, Multiset.map_add, map_map, map_map, hI, map_map, map_map]
  simp only [Function.comp_def]
  rw [e1, e2, show 2 * W + M + 1 = W + (M + 1) + W by ring, Multiset.range_add (W + (M + 1)) W,
    Multiset.range_add W (M + 1)]
  rw [show (range (M + 1)).map (· + W) = (range (M + 1)).map (fun j => W + j) from
    map_congr rfl fun j _ => add_comm j W]
  abel

theorem lengths_final (W M : ℕ) :
    lens (M + 1) + (Finset.Ico (0 : ℤ) (2 * W)).val.map
      (fun s => (((2 * W + M : ℕ) : ℤ) - s).toNat) = lens (2 * W + M + 1) := by
  have hI : (Finset.Ico (0 : ℤ) (2 * W)).val = (range (2 * W)).map (fun j : ℕ => (j : ℤ)) := by
    rw [show (2 * (W : ℤ)) = 0 + ((2 * W : ℕ) : ℤ) by push_cast; ring, Ico_val]
    simp only [zero_add]
  have e : (range (2 * W)).map (fun j : ℕ => (((2 * W + M : ℕ) : ℤ) - (j : ℤ)).toNat) =
      (range (2 * W)).map (fun j => M + j + 1) := by
    rw [← map_range_rev (2 * W) (fun j => M + j + 1)]
    refine map_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    omega
  rw [hI, map_map]
  simp only [Function.comp_def]
  rw [e, lens, lens, Nat.add_sub_cancel, Nat.add_sub_cancel, show 2 * W + M = M + 2 * W by ring,
    range_add, Multiset.map_add, map_map]
  rfl

/-- Length added to the chain of layer `j`. -/
def bandLen (H : ℕ → ℕ) (c₀ : ℕ → ℕ) : ℕ → ℕ :=
  cons0 (4 * H 0) fun i => 4 * H (i + 1) + (c₀ i + 4 * i + 4 * ∑ k ∈ Finset.range i, 2 * H (k + 1))

theorem mem_bands {w : BV} {lo hi : ℤ} (h : w ∈ bands lo hi) : lo ≤ w.2 ∧ w.2 < hi := by
  unfold bands at h
  rcases mem_add.1 h with h | h <;> obtain ⟨z, hz, rfl⟩ := mem_map.1 h <;>
    exact Finset.mem_Ico.1 hz

/-- **The final tree.** -/
theorem final {m : ℕ} {π L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R M : ℕ} (hC : IsChains m π L c R M)
    (a : ℕ) (H : ℕ → ℕ) {s : ℕ → Bool} {c₀ : ℕ → ℕ}
    (h₀ : Cut (org a (fun j => 2 * H j) 0 + str a 0 * ((2 * H 0 : ℕ) : ℤ)) a s c₀
      (lat (org a (fun j => 2 * H j) 0) (str a 0) (2 * H 0))
      (latS (org a (fun j => 2 * H j) 0) (str a 0) (2 * H 0)))
    (x y t A : ℕ → ℤ) (hloc : ∀ j ≤ a, LocOK (x j) (y j) (H j) (t j) (A j))
    (W : ℕ) (hW : (W : ℤ) = org a (fun j => 2 * H j) a + ((2 * H a : ℕ) : ℤ))
    (ch pos u v : ℕ → ℕ) (hch : ∀ j ≤ a, ch j < m)
    (hu : ∀ j ≤ a, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + x j) = W + u j)
    (hv : ∀ j ≤ a, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + y j) = W + v j)
    (hvM : ∀ j ≤ a, v j ≤ M)
    (hpos : ∀ j ≤ a, pos j < L (ch j) ∧
      ((c (ch j) (pos j) = u j ∧ c (ch j) (pos j + 1) = v j) ∨
        (c (ch j) (pos j) = v j ∧ c (ch j) (pos j + 1) = u j)))
    (hinj : ∀ j ≤ a, ∀ j' ≤ a, ch j = ch j' → pos j = pos j' → j = j') :
    ∃ (L' : ℕ → ℕ) (c' : ℕ → ℕ → ℕ), IsChains m π L' c' (R + W) (2 * W + M) ∧
      ∀ i, L' i = L i + ∑ j ∈ Finset.range (a + 1), if ch j = i then bandLen H c₀ j else 0 := by
  obtain ⟨P, MP, XP, hP, hMs, hXs, hc0, hci⟩ := bandPaths a H h₀ x y t A hloc
  have huv : ∀ j ≤ a, u j < v j := by
    intro j hj
    have h1 := hu j hj
    have h2 := hv j hj
    have hl : 0 < str a j := by unfold str; positivity
    have := (hloc j hj).hxy
    have : str a j * (2 * (H j : ℤ) + x j) < str a j * (2 * (H j : ℤ) + y j) :=
      mul_lt_mul_of_pos_left (by linarith) hl
    omega
  have hD : ∀ j ≤ a, str a j * (y j - x j) = ((v j - u j : ℕ) : ℤ) := by
    intro j hj
    have h1 := hu j hj
    have h2 := hv j hj
    have := huv j hj
    rw [Nat.cast_sub this.le]
    linear_combination h2 - h1
  have hor : ∀ j, ∃ (P' : List BV) (a' b' : BV), j ≤ a →
      PD P' a' b' (MP j) (XP j) {str a j * (y j - x j)} ∧
      c (ch j) (pos j) + W = lab (2 * W + M) a' ∧ c (ch j) (pos j + 1) + W = lab (2 * W + M) b' ∧
      ({lab (2 * W + M) a'} + {lab (2 * W + M) b'} : Multiset ℕ) = {W + u j} + {W + v j} ∧
      len s(lab (2 * W + M) a', lab (2 * W + M) b') = v j - u j ∧
      lab (2 * W + M) a' ≠ lab (2 * W + M) b' := by
    intro j
    by_cases hj : j ≤ a
    · have Pj := hP j hj
      rw [hu j hj, hv j hj] at Pj
      have hlt := huv j hj
      rcases (hpos j hj).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨_, _, _, fun _ => ⟨Pj, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp only [lab_U, len_mk, h1, h2]
        · ring
        · ring
        · omega
        · omega
      · refine ⟨_, _, _, fun _ => ⟨Pj.reverse, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
          simp only [lab_U, len_mk, h1, h2]
        · ring
        · ring
        · exact add_comm _ _
        · omega
        · omega
    · exact ⟨[], (false, 0), (false, 0), fun h => absurd h hj⟩
  choose P' a' b' hPab using hor
  have hmemM : ∀ j ≤ a, ∀ w ∈ MP j, 0 ≤ w.2 ∧ w.2 ≤ ((2 * W + M : ℕ) : ℤ) := by
    intro j hj w hw
    have hmem : w ∈ ∑ k ∈ Finset.range (a + 1), MP k :=
      (Finset.mem_sum _ _).2 ⟨j, Finset.mem_range.2 (show j < a + 1 by omega), hw⟩
    rw [hMs] at hmem
    rcases mem_add.1 hmem with h1 | h1
    · obtain ⟨k, hk, hk'⟩ := (Finset.mem_sum _ _).1 h1
      have hk2 : k ≤ a := by have := Finset.mem_range.1 hk; omega
      have := hvM k hk2
      have := huv k hk2
      rcases mem_add.1 hk' with e | e <;> rw [mem_singleton] at e <;> subst e
      · rw [hu k hk2]; dsimp only; push_cast; constructor <;> omega
      · rw [hv k hk2]; dsimp only; push_cast; constructor <;> omega
    · have := mem_bands h1
      rw [← hW] at this
      push_cast
      constructor <;> omega
  have hmemX : ∀ j ≤ a, ∀ z ∈ XP j, z ≤ ((2 * W + M : ℕ) : ℤ) := by
    intro j hj z hz
    have hmem : z ∈ ∑ k ∈ Finset.range (a + 1), XP k :=
      (Finset.mem_sum _ _).2 ⟨j, Finset.mem_range.2 (show j < a + 1 by omega), hz⟩
    rw [hXs, Finset.mem_val, Finset.mem_Ico, ← hW] at hmem
    push_cast
    omega
  obtain ⟨L', c', Q, Len', hC', hQ, hLen, hL'⟩ := (hC.on.shift W).insertAll (2 * W + M) (a + 1)
    ch pos P' a' b' MP XP (fun j => {str a j * (y j - x j)}) (fun j hj => hch j (by omega))
    (fun j hj => (hPab j (by omega)).1) (fun j hj => (hPab j (by omega)).2.2.2.2.2)
    (fun j hj => hmemM j (by omega)) (fun j hj => hmemX j (by omega))
    (fun j hj => ⟨(hpos j (by omega)).1, (hPab j (by omega)).2.1, (hPab j (by omega)).2.2.1⟩)
    (fun j hj j' hj' => hinj j (by omega) j' (by omega))
  -- the inserted labels are the bands
  have hEnd : ∑ j ∈ Finset.range (a + 1),
      ({(false, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + x j))} +
        {(false, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + y j))} : Multiset BV) =
      ∑ j ∈ Finset.range (a + 1), ({(false, (W : ℤ) + u j)} + {(false, (W : ℤ) + v j)}) :=
    Finset.sum_congr rfl fun j hj => by
      rw [hu j (by have := Finset.mem_range.1 hj; omega), hv j (by
        have := Finset.mem_range.1 hj; omega)]
  have hQs : ∑ j ∈ Finset.range (a + 1), (Q j : Multiset ℕ) = (bands 0 W).map (lab (2 * W + M)) := by
    have h1 : ∑ j ∈ Finset.range (a + 1), ((Q j : Multiset ℕ) + {lab (2 * W + M) (a' j)} +
        {lab (2 * W + M) (b' j)}) = (∑ j ∈ Finset.range (a + 1), MP j).map (lab (2 * W + M)) := by
      rw [map_fsum]
      exact Finset.sum_congr rfl fun j hj => hQ j (Finset.mem_range.1 hj)
    have h2 : ∀ j ∈ Finset.range (a + 1), (Q j : Multiset ℕ) + {lab (2 * W + M) (a' j)} +
        {lab (2 * W + M) (b' j)} = Q j + ({W + u j} + {W + v j}) := fun j hj => by
      rw [add_assoc, (hPab j (by have := Finset.mem_range.1 hj; omega)).2.2.2.1]
    have h3 : ∑ j ∈ Finset.range (a + 1),
        ({(false, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + x j))} +
          {(false, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + y j))} :
            Multiset BV).map (lab (2 * W + M)) =
        ∑ j ∈ Finset.range (a + 1), ({W + u j} + {W + v j} : Multiset ℕ) :=
      Finset.sum_congr rfl fun j hj => by
        have hj' : j ≤ a := by have := Finset.mem_range.1 hj; omega
        rw [hu j hj', hv j hj', Multiset.map_add, map_singleton, map_singleton, lab_U, lab_U]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, hMs, Multiset.map_add, map_fsum, h3,
      ← hW] at h1
    exact add_right_cancel (h1.trans (add_comm _ _))  -- the lengths
  have hLs : Len' = lens (2 * W + M + 1) := by
    have hDs : ∑ j ∈ Finset.range (a + 1),
        ({str a j * (y j - x j)} : Multiset ℤ).map Int.toNat =
        ∑ j ∈ Finset.range (a + 1), ({len s(lab (2 * W + M) (a' j), lab (2 * W + M) (b' j))} :
          Multiset ℕ) :=
      Finset.sum_congr rfl fun j hj => by
        have hj' : j ≤ a := by have := Finset.mem_range.1 hj; omega
        rw [map_singleton, hD j hj', Int.toNat_natCast, (hPab j hj').2.2.2.2.1]
    rw [Finset.sum_add_distrib, hDs, ← map_fsum, hXs, ← hW, ← add_assoc] at hLen
    have := add_right_cancel hLen
    rw [this, show ((2 * W + M : ℕ) : ℤ) = ((2 * W + M : ℕ) : ℤ) from rfl]
    have hW2 : (2 * (W : ℤ)) = 2 * (W : ℤ) := rfl
    exact lengths_final W M
  refine ⟨L', c', (hC'.cast (by rw [hQs, labels_final]) hLs).chains, fun i => ?_⟩
  rw [hL']
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ a := by have := Finset.mem_range.1 hj; omega
  split_ifs
  · have hc := congrArg card (hQ j (by omega))
    simp only [card_add, card_singleton, Multiset.coe_card, card_map] at hc
    rcases j with _ | j
    · rw [hc0] at hc
      simp only [bandLen, cons0_zero]
      omega
    · rw [hci j (by omega)] at hc
      simp only [bandLen, cons0_succ]
      omega
  · rfl

end LargeTrees.BoundedSkeleton
