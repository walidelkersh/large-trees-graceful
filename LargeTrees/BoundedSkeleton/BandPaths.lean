import LargeTrees.BoundedSkeleton.FiveStrandSwitch
import LargeTrees.BoundedSkeleton.LocalOperation

/-!
# The band paths (Younso, `fixed.tex`, "Returning paths", last paragraph)

Layer `j` of stride `l = str a j` and width `w = 2H` at origin `G = org a w j`: the local operation
(`localOp0` for `j = 0`, `localOp2` for `j ≥ 1`) mapped by `i ↦ G + l i` uses the reserved rungs and
sums of the layer; for `j ≥ 1` it absorbs the path set aside before the layer (ends `G - l`,
`G - 2l`, oriented from `V` to `U`). Result: `a + 1` paths, path `j` from `U_{G + l(2H + x)}` to
`U_{G + l(2H + y)}` with one same-side difference `l (y - x)`, using both bands on `[0, W)` and the
sums `[0, 2W)` exactly.
-/

namespace LargeTrees.BoundedSkeleton

open Multiset

/-- Hypotheses of the local operation. -/
structure LocOK (x y H t A : ℤ) : Prop where
  hx : 0 ≤ x
  hxy : x < y
  hH : 100 * (y + 10) ≤ H
  ht1 : 1 ≤ t
  ht2 : t ≤ y - x
  hA1 : 79 * H ≤ 100 * A
  hA2 : 100 * A ≤ 81 * H
  hpar : (A + y + t) % 2 = 0

theorem rung_aff (G l i : ℤ) : (rung i).map (aff G l) = rung (G + l * i) := rfl

theorem lat_eq (G l : ℤ) : ∀ w : ℕ, (bands 0 w).map (aff G l) = lat G l w
  | 0 => by simp [bands, lat]
  | w + 1 => by
    rw [show ((w + 1 : ℕ) : ℤ) = w + 1 by push_cast; ring,
      ← bands_add (show (0 : ℤ) ≤ w by omega) (show (w : ℤ) ≤ w + 1 by omega), ← rung_eq,
      Multiset.map_add, lat_eq G l w, rung_aff, lat, lat, Finset.sum_range_succ]

theorem latS_eq (G l : ℤ) : ∀ w : ℕ,
    (Finset.Ico 0 (2 * (w : ℤ))).val.map (fun z => 2 * G + l * z) = latS G l w
  | 0 => by simp [latS]
  | w + 1 => by
    rw [show 2 * ((w + 1 : ℕ) : ℤ) = 2 * w + 1 + 1 by push_cast; ring,
      ← Ico_snoc_gen (show (0 : ℤ) ≤ 2 * w + 1 by omega) rfl,
      ← Ico_snoc_gen (show (0 : ℤ) ≤ 2 * w by omega) rfl,
      Multiset.map_add, Multiset.map_add, map_singleton, map_singleton, latS_eq G l w]
    simp only [latS, Finset.sum_range_succ]
    rw [show 2 * G + l * (2 * (w : ℤ)) = 2 * (G + l * w) by ring,
      show 2 * G + l * (2 * (w : ℤ) + 1) = 2 * (G + l * w) + l by ring]
    abel

theorem latS_eq' (G l : ℤ) (h : ℕ) :
    (Finset.Ico 0 (4 * (h : ℤ))).val.map (fun z => 2 * G + l * z) = latS G l (2 * h) := by
  rw [← latS_eq, Ico_congr_gen (show 4 * (h : ℤ) = 2 * ((2 * h : ℕ) : ℤ) by push_cast; ring)]

theorem latS_eq'' (G l : ℤ) (h : ℕ) :
    (Finset.Ico (-1) (4 * (h : ℤ))).val.map (fun z => 2 * G + l * z) =
      {2 * G - l} + latS G l (2 * h) := by
  rw [← Ico_add_gen (show (-1 : ℤ) ≤ 0 by omega) (show (0 : ℤ) ≤ 4 * h by positivity) rfl,
    show (Finset.Ico (-1 : ℤ) 0).val = {-1} from by
      rw [show (0 : ℤ) = -1 + 1 by norm_num, Ico_one],
    Multiset.map_add, map_singleton, latS_eq']
  congr 2
  ring

theorem card_bands (n : ℕ) : card (bands 0 n) = 2 * n := by
  simp [bands, Int.card_Ico]
  ring

/-- Layer zero: the ordinary operation on the lattice. -/
theorem layer0Path {G l : ℤ} (hl : 0 ≤ l) {x y H t A : ℤ} (hL : LocOK x y H t A) :
    ∃ P, PD P (false, G + l * (2 * H + x)) (false, G + l * (2 * H + y))
      (({(false, 2 * H + x)} + {(false, 2 * H + y)} + bands 0 (2 * H)).map (aff G l))
      ((Finset.Ico 0 (4 * H)).val.map fun z => 2 * G + l * z) {l * (y - x)} := by
  obtain ⟨_, _, _, _, hp, -, -⟩ := localOp0 hL.hx hL.hxy hL.hH hL.ht1 hL.ht2 hL.hA1 hL.hA2 hL.hpar
  exact ⟨_, (hp.aff G hl).cast rfl rfl rfl rfl (by rw [map_singleton])⟩

/-- A path set aside, oriented from `V` to `U`. -/
theorem orient {q : List BV} {σ : Bool} {G l : ℤ} {M : Multiset BV} {X : Multiset ℤ}
    (h : PD q (σ, G - l) (!σ, G - 2 * l) M X 0) :
    ∃ (q' : List BV) (a : ℤ), (a = -1 ∨ a = -2) ∧ PD q' (true, G + l * a) (false, G - l * (3 + a)) M X 0 := by
  cases σ
  · exact ⟨q.reverse, -2, Or.inr rfl,
      h.reverse.cast (by congr 1; ring) (by congr 1; ring) rfl rfl rfl⟩
  · exact ⟨q, -1, Or.inl rfl, h.cast (by congr 1; ring) (by congr 1; ring) rfl rfl rfl⟩

/-- Layers `j ≥ 1`: the operation with `δ = 2` on the lattice, absorbing the path set aside. -/
theorem layerPath {G l : ℤ} (hl : 0 ≤ l) {x y H t A : ℤ} (hL : LocOK x y H t A) {q : List BV}
    {σ : Bool} {MQ : Multiset BV} {XQ : Multiset ℤ} (hq : PD q (σ, G - l) (!σ, G - 2 * l) MQ XQ 0) :
    ∃ P, PD P (false, G + l * (2 * H + x)) (false, G + l * (2 * H + y))
      (({(false, 2 * H + x)} + {(false, 2 * H + y)} + bands 0 (2 * H)).map (aff G l) + MQ)
      (((Finset.Ico (-1) (4 * H)).val.map fun z => 2 * G + l * z) + XQ) {l * (y - x)} := by
  obtain ⟨p, q₂, M₁, M₂, X₁, X₂, D₁, D₂, h₁, h₂, hM, hX, hD⟩ :=
    localOp2 hL.hx hL.hxy hL.hH hL.ht1 hL.ht2 hL.hA1 hL.hA2 hL.hpar
  obtain ⟨qo, a, ha, hqo⟩ := orient hq
  have J := ((h₁.aff G hl).join hqo).join (h₂.aff G hl)
  refine ⟨_, J.cast rfl rfl ?_ ?_ ?_⟩
  · rw [← hM, Multiset.map_add]
    abel
  · rw [← hX]
    simp only [Multiset.map_add, map_singleton, aff, lk_ft]
    rcases ha with rfl | rfl
    · rw [show G + l * 1 + (G + l * -1) = 2 * G + l * 0 by ring,
        show G - l * (3 + -1) + (G + l * 1) = 2 * G + l * -1 by ring]
      abel
    · rw [show G + l * 1 + (G + l * -2) = 2 * G + l * -1 by ring,
        show G - l * (3 + -2) + (G + l * 1) = 2 * G + l * 0 by ring]
      abel
  · simp only [aff, ld_ft, add_zero]
    rw [← Multiset.map_add, hD, map_singleton]

theorem str_nonneg (a j : ℕ) : 0 ≤ str a j := by unfold str; positivity

/-- **The band paths.** Widths `w j = 2 H j`; from any layer-zero cut. -/
theorem bandPaths (a : ℕ) (H : ℕ → ℕ) {s : ℕ → Bool} {c₀ : ℕ → ℕ}
    (h₀ : Cut (org a (fun j => 2 * H j) 0 + str a 0 * ((2 * H 0 : ℕ) : ℤ)) a s c₀
      (lat (org a (fun j => 2 * H j) 0) (str a 0) (2 * H 0))
      (latS (org a (fun j => 2 * H j) 0) (str a 0) (2 * H 0)))
    (x y t A : ℕ → ℤ) (hloc : ∀ j ≤ a, LocOK (x j) (y j) (H j) (t j) (A j)) :
    ∃ (P : ℕ → List BV) (MP : ℕ → Multiset BV) (XP : ℕ → Multiset ℤ),
      (∀ j ≤ a, PD (P j)
        (false, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + x j))
        (false, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + y j))
        (MP j) (XP j) {str a j * (y j - x j)}) ∧
      ∑ j ∈ Finset.range (a + 1), MP j =
        ∑ j ∈ Finset.range (a + 1),
          ({(false, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + x j))} +
            {(false, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + y j))}) +
        bands 0 (org a (fun j => 2 * H j) a + ((2 * H a : ℕ) : ℤ)) ∧
      ∑ j ∈ Finset.range (a + 1), XP j =
        (Finset.Ico 0 (2 * (org a (fun j => 2 * H j) a + ((2 * H a : ℕ) : ℤ)))).val ∧
      card (MP 0) = 2 + 4 * H 0 ∧
      ∀ i < a, card (MP (i + 1)) =
        2 + 4 * H (i + 1) + (c₀ i + 4 * i + 4 * ∑ k ∈ Finset.range i, 2 * H (k + 1)) := by
  obtain ⟨Q, MQ, XQ, hQ, hMt, hXt⟩ := returns a (fun j => 2 * H j) h₀
  set G := org a (fun j => 2 * H j) with hG
  let M0 : ℕ → Multiset BV := fun j =>
    ({(false, 2 * (H j : ℤ) + x j)} + {(false, 2 * (H j : ℤ) + y j)} + bands 0 (2 * (H j : ℤ))).map
      (aff (G j) (str a j))
  have hM0 : ∀ j, M0 j = {(false, G j + str a j * (2 * (H j : ℤ) + x j))} +
      {(false, G j + str a j * (2 * (H j : ℤ) + y j))} + lat (G j) (str a j) (2 * H j) := by
    intro j
    simp only [M0, Multiset.map_add, map_singleton]
    rw [← lat_eq, bands_congr rfl (show 2 * (H j : ℤ) = ((2 * H j : ℕ) : ℤ) by push_cast; ring)]
    rfl
  have hc0 : ∀ j, card (M0 j) = 2 + 4 * H j := by
    intro j
    simp only [M0, card_map, card_add, card_singleton]
    rw [bands_congr rfl (show 2 * (H j : ℤ) = ((2 * H j : ℕ) : ℤ) by push_cast; ring), card_bands]
    ring
  obtain ⟨P0, hP0⟩ := layer0Path (G := G 0) (str_nonneg a 0) (hloc 0 (by omega))
  have hL : ∀ i, ∃ P, i < a → PD P
      (false, G (i + 1) + str a (i + 1) * (2 * (H (i + 1) : ℤ) + x (i + 1)))
      (false, G (i + 1) + str a (i + 1) * (2 * (H (i + 1) : ℤ) + y (i + 1)))
      (M0 (i + 1) + MQ i)
      (((Finset.Ico (-1) (4 * (H (i + 1) : ℤ))).val.map fun z =>
        2 * G (i + 1) + str a (i + 1) * z) + XQ i)
      {str a (i + 1) * (y (i + 1) - x (i + 1))} := by
    intro i
    by_cases hi : i < a
    · obtain ⟨P, hP⟩ := layerPath (str_nonneg a (i + 1)) (hloc (i + 1) (by omega)) (hQ i hi).1
      exact ⟨P, fun _ => hP⟩
    · exact ⟨[], fun h => absurd h hi⟩
  choose P1 hP1 using hL
  refine ⟨cons0 P0 P1, cons0 (M0 0) (fun i => M0 (i + 1) + MQ i),
    cons0 ((Finset.Ico 0 (4 * (H 0 : ℤ))).val.map fun z => 2 * G 0 + str a 0 * z)
      (fun i => ((Finset.Ico (-1) (4 * (H (i + 1) : ℤ))).val.map fun z =>
        2 * G (i + 1) + str a (i + 1) * z) + XQ i), ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => exact hP0
    | succ i => exact hP1 i (by omega)
  · rw [Finset.sum_range_succ', Finset.sum_range_succ' _ a]
    simp only [cons0_succ, cons0_zero, hM0, Finset.sum_add_distrib]
    rw [← hMt, Finset.sum_range_succ' (fun i => lat (G i) (str a i) (2 * H i))]
    abel
  · rw [Finset.sum_range_succ']
    simp only [cons0_succ, cons0_zero, latS_eq', latS_eq'', Finset.sum_add_distrib]
    rw [← hXt, Finset.sum_range_succ' (fun i => latS (G i) (str a i) (2 * H i))]
    simp only [Finset.sum_add_distrib]
    abel
  · exact hc0 0
  · intro i hi
    simp only [cons0_succ, card_add, hc0, (hQ i hi).2]

end LargeTrees.BoundedSkeleton
