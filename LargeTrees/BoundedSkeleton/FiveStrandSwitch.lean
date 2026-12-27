import LargeTrees.BoundedSkeleton.ReturningPaths
import LargeTrees.BoundedSkeleton.StartingTree

/-!
# Affine images of band paths and the five-strand switch (Younso, `fixed.tex`, "Exact allocation")

`PD.aff`: a path in local coordinates mapped by `i ↦ G + q i` (`q ≥ 0`); cross sums map by
`s ↦ 2G + q s`, same-side differences by `d ↦ q d`. Used for the local operation on a layer
(stride `l`) and for the switch (unit `p`).

The switch table: five alternating rows on local rung indices `0, …, 14`; each side uses every index
once, the cross sums are the evens `0, …, 28` and the odds `5, …, 23`, the endpoints are those of the
standard rows `i, i, i+5, i+5, i+10, i+10`, and the unit changes are `(1, -1, -1, 1, 0)`.
The table is checked by `decide`.
-/

namespace LargeTrees.BoundedSkeleton

open Multiset

/-! ### Affine images -/

def aff (G q : ℤ) (v : BV) : BV := (v.1, G + q * v.2)

theorem lk_same (σ : Bool) (u v : ℤ) : lk (σ, u) (σ, v) = 0 := by cases σ <;> rfl
theorem ld_same (σ : Bool) (u v : ℤ) : ld (σ, u) (σ, v) = {|u - v|} := by cases σ <;> rfl

theorem lk_aff (G q : ℤ) (a b : BV) :
    lk (aff G q a) (aff G q b) = (lk a b).map (fun x => 2 * G + q * x) := by
  rcases a with ⟨s, u⟩
  rcases b with ⟨t, v⟩
  cases s <;> cases t <;>
    simp only [aff, lk_ft, lk_tf, lk_same, Multiset.map_zero, map_singleton] <;> congr 1 <;> ring

theorem ld_aff (G : ℤ) {q : ℤ} (hq : 0 ≤ q) (a b : BV) :
    ld (aff G q a) (aff G q b) = (ld a b).map (fun x => q * x) := by
  rcases a with ⟨s, u⟩
  rcases b with ⟨t, v⟩
  cases s <;> cases t <;> simp only [aff, ld_ft, ld_tf, ld_same, Multiset.map_zero, map_singleton]
  all_goals
    congr 1
    rw [show G + q * u - (G + q * v) = q * (u - v) by ring, abs_mul, abs_of_nonneg hq]

theorem xs_aff (G q : ℤ) : ∀ p : List BV,
    xs (p.map (aff G q)) = (xs p).map (fun x => 2 * G + q * x)
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [List.map_cons, List.map_cons, xs_cc, ← List.map_cons, xs_aff G q (b :: l), lk_aff, xs_cc,
      Multiset.map_add]

theorem ds_aff (G : ℤ) {q : ℤ} (hq : 0 ≤ q) : ∀ p : List BV,
    ds (p.map (aff G q)) = (ds p).map (fun x => q * x)
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [List.map_cons, List.map_cons, ds_cc, ← List.map_cons, ds_aff G hq (b :: l), ld_aff G hq,
      ds_cc, Multiset.map_add]

theorem PD.aff {p : List BV} {a b : BV} {M : Multiset BV} {X D : Multiset ℤ} (G : ℤ) {q : ℤ}
    (hq : 0 ≤ q) (h : PD p a b M X D) :
    PD (p.map (aff G q)) (aff G q a) (aff G q b) (M.map (aff G q))
      (X.map (fun x => 2 * G + q * x)) (D.map (fun x => q * x)) := by
  obtain ⟨p₁, h₁⟩ := h.head
  obtain ⟨p₂, h₂⟩ := h.last
  refine ⟨⟨p₁.map (LargeTrees.BoundedSkeleton.aff G q), by rw [h₁]; rfl⟩,
    ⟨p₂.map (LargeTrees.BoundedSkeleton.aff G q), by rw [h₂, List.map_append]; rfl⟩, ?_, ?_, ?_⟩
  · rw [← h.verts, Multiset.map_coe]
  · rw [xs_aff, h.sums]
  · rw [ds_aff G hq, h.diffs]

/-- A concrete path is path data for itself. -/
theorem PD.of_list (l : List BV) {a b : BV} (ha : ∃ p', l = a :: p') (hb : ∃ p', l = p' ++ [b]) :
    PD l a b l (xs l) (ds l) :=
  ⟨ha, hb, rfl, rfl, rfl⟩

/-! ### Alternating rows -/

/-- Alternating sides from `σ`. -/
def alt (σ : Bool) : List ℤ → List BV
  | [] => []
  | k :: ks => (σ, k) :: alt (!σ) ks

theorem ds_alt : ∀ (σ : Bool) (ks : List ℤ), ds (alt σ ks) = 0
  | _, [] => rfl
  | _, [_] => rfl
  | σ, k :: k' :: ks => by
    show ds ((σ, k) :: (!σ, k') :: alt (!!σ) ks) = 0
    rw [ds_cc, ld_ns, zero_add]
    exact ds_alt (!σ) (k' :: ks)

/-! ### The switch table -/

/-- Initial sides of the five rows (`false` = `U`). -/
def tside : ℕ → Bool
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => true
  | _ => false

/-- The switched rows. -/
def swRow : ℕ → List BV
  | 0 => alt false [0, 0, 2, 5, 3, 6, 10, 10]
  | 1 => alt true [1, 5, 13, 11]
  | 2 => alt true [2, 8, 11, 12]
  | 3 => alt true [3, 1, 4, 7, 7, 6, 9, 13]
  | _ => alt false [4, 8, 9, 12, 14, 14]

/-- The standard rows: rungs `i, i + 5, i + 10`. -/
def stdRow (i : ℕ) : List BV := alt (tside i) [i, i, i + 5, i + 5, i + 10, i + 10]

theorem table_verts : (∑ i ∈ Finset.range 5, (swRow i : Multiset BV)) =
    ∑ i ∈ Finset.range 5, (stdRow i : Multiset BV) := by decide

theorem table_sums : ∑ i ∈ Finset.range 5, xs (swRow i) = ∑ i ∈ Finset.range 5, xs (stdRow i) := by
  decide

theorem table_ends : ∀ i < 5, (swRow i).head? = some (tside i, (i : ℤ)) ∧
    (swRow i).getLast? = some (!tside i, (i : ℤ) + 10) := by decide

/-! ### Three steps with prescribed strands -/

/-- Side of the first new vertex of the strand at residue `ρ ∈ [1, 2b]` of a step: the end of path
`ρ - 1` for `ρ ≤ b`, the start of path `2b - ρ` otherwise. -/
def sd (s : ℕ → Bool) (b ρ : ℕ) : Bool := if ρ ≤ b then s (ρ - 1) else !s (2 * b - ρ)

theorem sd_lo {s : ℕ → Bool} {b r : ℕ} (hr : r < b) : sd s b (r + 1) = s r := by
  rw [sd, if_pos (by omega), Nat.add_sub_cancel]

theorem sd_hi {s : ℕ → Bool} {b r : ℕ} (hr : r < b) : sd s b (2 * b - r) = !s r := by
  rw [sd, if_neg (by omega), show 2 * b - (2 * b - r) = r by omega]

/-- Rungs of the standard strand at residue `ρ` over three steps of stride `l`. -/
def stdM (F l : ℤ) (ρ : ℕ) : Multiset BV := rung (F + ρ) + rung (F + l + ρ) + rung (F + 2 * l + ρ)

/-- Cross sums of the standard strand (without its link to the old end). -/
def stdX (F l : ℤ) (ρ : ℕ) : Multiset ℤ :=
  {2 * F + 2 * ρ} + {2 * F + l + 2 * ρ} + {2 * F + 2 * l + 2 * ρ} + {2 * F + 3 * l + 2 * ρ} +
    {2 * F + 4 * l + 2 * ρ}

theorem sum_strands {α : Type*} [AddCommMonoid α] (f : ℕ → α) (b : ℕ) :
    ∑ r ∈ Finset.range b, (f (2 * b - r) + f (r + 1)) = ∑ ρ ∈ Finset.Ico 1 (2 * b + 1), f ρ := by
  rw [Finset.sum_add_distrib, ← Finset.sum_Ico_consecutive f (show 1 ≤ b + 1 by omega)
    (show b + 1 ≤ 2 * b + 1 by omega), add_comm]
  congr 1
  · rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
  · rw [Finset.sum_Ico_eq_sum_range, show 2 * b + 1 - (b + 1) = b by omega]
    refine Eq.trans ?_ (Finset.sum_range_reflect (fun k => f (b + 1 + k)) b)
    exact Finset.sum_congr rfl fun r hr => by
      have := Finset.mem_range.1 hr
      show f (2 * b - r) = f (b + 1 + (b - 1 - r))
      congr 1
      omega

theorem sum_rung_Ico (A : ℤ) (n : ℕ) :
    ∑ ρ ∈ Finset.Ico 1 (n + 1), rung (A + ρ) = bands (A + 1) (A + 1 + n) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← sum_rung]
  exact Finset.sum_congr rfl fun k _ => by congr 1; push_cast; ring

theorem sum_lin_Ico (A : ℤ) (n : ℕ) :
    ∑ ρ ∈ Finset.Ico 1 (n + 1), ({A + 2 * (ρ : ℤ)} : Multiset ℤ) = prog (A + 2) 2 n := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, sum_single]
  exact map_prog fun k _ => by push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **Three steps with prescribed strands.** At stride `l = 2b + 1`, each strand `ρ ∈ [1, 2b]` is
replaced by any path from its first new vertex `(sd s b ρ, F + ρ)` to `(!sd s b ρ, F + 2l + ρ)`,
provided all strands together use the rungs and cross sums of the standard strands. -/
theorem Cut.ext3 {F : ℤ} {b : ℕ} {s : ℕ → Bool} {c : ℕ → ℕ} {MS : Multiset BV} {XS : Multiset ℤ}
    (h : Cut F b s c MS XS) (E : ℕ → List BV) (ME : ℕ → Multiset BV) (XE : ℕ → Multiset ℤ)
    (hE : ∀ ρ, 1 ≤ ρ → ρ ≤ 2 * b → PD (E ρ) (sd s b ρ, F + ρ)
      (!sd s b ρ, F + 2 * (2 * b + 1) + ρ) (ME ρ) (XE ρ) 0)
    (hM : ∑ ρ ∈ Finset.Ico 1 (2 * b + 1), ME ρ =
      ∑ ρ ∈ Finset.Ico 1 (2 * b + 1), stdM F (2 * b + 1) ρ)
    (hX : ∑ ρ ∈ Finset.Ico 1 (2 * b + 1), XE ρ =
      ∑ ρ ∈ Finset.Ico 1 (2 * b + 1), stdX F (2 * b + 1) ρ) :
    Cut (F + 3 * (2 * b + 1)) b s (fun r => card (ME (2 * b - r)) + c r + card (ME (r + 1)))
      (MS + rung F + rung (F + (2 * b + 1)) + rung (F + 2 * (2 * b + 1)))
      (XS + {2 * F} + {2 * F + (2 * b + 1)} + {2 * F + 2 * (2 * b + 1)} +
        {2 * F + 3 * (2 * b + 1)} + {2 * F + 4 * (2 * b + 1)} + {2 * F + 5 * (2 * b + 1)}) := by
  obtain ⟨hF, p, M, X, hp, hc, hMt, hXt⟩ := h
  refine ⟨by omega, fun r => (E (2 * b - r)).reverse ++ p r ++ E (r + 1),
    fun r => (ME (2 * b - r) + ME (r + 1)) + M r,
    fun r => (XE (2 * b - r) + XE (r + 1)) + X r + {F + ((2 * b - r : ℕ) : ℤ) + (F - 1 - r)} +
      {F - 2 * b + r + (F + ((r + 1 : ℕ) : ℤ))}, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have P := ((hE (2 * b - r) (by omega) (by omega)).reverse.join (hp r hr)).join
      (hE (r + 1) (by omega) (by omega))
    rw [sd_hi hr, sd_lo hr, Bool.not_not, lk_sn, lk_sn, ld_sn, ld_sn] at P
    have e : ((2 * b - r : ℕ) : ℤ) = 2 * b - r := by omega
    exact P.cast (by congr 1; rw [e]; ring) (by congr 1; push_cast; ring) (by abel_nf) (by abel_nf)
      (by simp)
  · intro r hr
    simp only [card_add, hc r hr]
    omega
  · rw [Finset.sum_add_distrib, sum_strands, hM, rung_eq, rung_eq, rung_eq]
    have hstd : ∑ ρ ∈ Finset.Ico 1 (2 * b + 1), stdM F (2 * b + 1) ρ =
        bands (F + 1) (F + 1 + ((2 * b : ℕ) : ℤ)) +
        bands (F + (2 * b + 1) + 1) (F + (2 * b + 1) + 1 + ((2 * b : ℕ) : ℤ)) +
        bands (F + 2 * (2 * b + 1) + 1) (F + 2 * (2 * b + 1) + 1 + ((2 * b : ℕ) : ℤ)) := by
      simp only [stdM, Finset.sum_add_distrib, sum_rung_Ico]
    rw [hstd]
    calc _ = (∑ r ∈ Finset.range b, M r + MS) + bands F (F + 1) +
          bands (F + 1) (F + 1 + ((2 * b : ℕ) : ℤ)) +
          bands (F + (2 * b + 1)) (F + (2 * b + 1) + 1) +
          bands (F + (2 * b + 1) + 1) (F + (2 * b + 1) + 1 + ((2 * b : ℕ) : ℤ)) +
          bands (F + 2 * (2 * b + 1)) (F + 2 * (2 * b + 1) + 1) +
          bands (F + 2 * (2 * b + 1) + 1) (F + 2 * (2 * b + 1) + 1 + ((2 * b : ℕ) : ℤ)) := by abel
      _ = _ := by
        rw [hMt, bands_add (by omega) (by omega), bands_add_gen (by omega) (by omega) rfl,
          bands_add_gen (by omega) (by omega) (by push_cast; ring),
          bands_add_gen (by omega) (by omega) rfl,
          bands_add_gen (by omega) (by omega) (by push_cast; ring),
          bands_add_gen (by omega) (by omega) rfl]
        exact bands_congr rfl (by push_cast; ring)
  · have hstd : ∑ ρ ∈ Finset.Ico 1 (2 * b + 1), stdX F (2 * b + 1) ρ =
        prog (2 * F + 2) 2 (2 * b) + prog (2 * F + (2 * b + 1) + 2) 2 (2 * b) +
        prog (2 * F + 2 * (2 * b + 1) + 2) 2 (2 * b) + prog (2 * F + 3 * (2 * b + 1) + 2) 2 (2 * b) +
        prog (2 * F + 4 * (2 * b + 1) + 2) 2 (2 * b) := by
      simp only [stdX, Finset.sum_add_distrib, sum_lin_Ico]
    have hlS : ∑ r ∈ Finset.range b, ({F + ((2 * b - r : ℕ) : ℤ) + (F - 1 - r)} : Multiset ℤ) =
        prog (2 * F + 1) 2 b := by
      rw [sum_single]
      exact map_prog_rev fun k hk => by
        have e : ((2 * b - k : ℕ) : ℤ) = 2 * b - k := by omega
        have e2 : ((b - 1 - k : ℕ) : ℤ) = b - 1 - k := by omega
        rw [e, e2]; ring
    have hlE : ∑ r ∈ Finset.range b, ({F - 2 * b + r + (F + ((r + 1 : ℕ) : ℤ))} : Multiset ℤ) =
        prog (2 * F - 2 * b + 1) 2 b := by
      rw [sum_single]
      exact map_prog fun k _ => by push_cast; ring
    have I0 : prog (2 * F + 1) 2 b + prog (2 * F + 2) 2 (2 * b) + {2 * F} + {2 * F + (2 * b + 1)} +
        prog (2 * F + 2 * (2 * b + 1) - 2 * b + 1) 2 b =
        (Finset.Ico (2 * F) (2 * F + 2 * (2 * b + 1))).val := by count_tac
    have hJ1 : prog (2 * F + (2 * b + 1) + 2) 2 (2 * b) =
        prog (2 * F + 2 * (2 * b + 1) - 2 * b + 1) 2 b + prog (2 * F + 2 * (2 * b + 1) + 1) 2 b := by
      count_tac
    have I1 : prog (2 * F + 2 * (2 * b + 1) + 1) 2 b + prog (2 * F + 2 * (2 * b + 1) + 2) 2 (2 * b) +
        {2 * F + 2 * (2 * b + 1)} + {2 * F + 3 * (2 * b + 1)} +
        prog (2 * F + 4 * (2 * b + 1) - 2 * b + 1) 2 b =
        (Finset.Ico (2 * F + 2 * (2 * b + 1)) (2 * F + 4 * (2 * b + 1))).val := by count_tac
    have hJ2 : prog (2 * F + 3 * (2 * b + 1) + 2) 2 (2 * b) =
        prog (2 * F + 4 * (2 * b + 1) - 2 * b + 1) 2 b + prog (2 * F + 4 * (2 * b + 1) + 1) 2 b := by
      count_tac
    have I2 : prog (2 * F + 4 * (2 * b + 1) + 1) 2 b + prog (2 * F + 4 * (2 * b + 1) + 2) 2 (2 * b) +
        {2 * F + 4 * (2 * b + 1)} + {2 * F + 5 * (2 * b + 1)} +
        prog (2 * (F + 3 * (2 * b + 1)) - 2 * b + 1) 2 b =
        (Finset.Ico (2 * F + 4 * (2 * b + 1)) (2 * (F + 3 * (2 * b + 1)))).val := by count_tac
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_strands, hX,
      hstd, hlS, hlE, hJ1, hJ2,
      Ico_split (show (0 : ℤ) ≤ 2 * F by omega) (show 2 * F ≤ 2 * (F + 3 * (2 * b + 1)) by omega),
      Ico_split (show 2 * F ≤ 2 * F + 2 * (2 * b + 1) by omega)
        (show 2 * F + 2 * (2 * b + 1) ≤ 2 * (F + 3 * (2 * b + 1)) by omega),
      Ico_split (show 2 * F + 2 * (2 * b + 1) ≤ 2 * F + 4 * (2 * b + 1) by omega)
        (show 2 * F + 4 * (2 * b + 1) ≤ 2 * (F + 3 * (2 * b + 1)) by omega),
      ← hXt, ← I0, ← I1, ← I2]
    abel

/-! ### The switch -/

theorem alt_map (G q : ℤ) : ∀ (σ : Bool) (ks : List ℤ),
    (alt σ ks).map (aff G q) = alt σ (ks.map fun k => G + q * k)
  | _, [] => rfl
  | σ, k :: ks => by
    show aff G q (σ, k) :: (alt (!σ) ks).map (aff G q) = (σ, G + q * k) :: alt (!σ) _
    rw [alt_map G q (!σ) ks]
    rfl

theorem coe_std {σ : Bool} {x y z F l : ℤ} {ρ : ℕ} (hx : x = F + ρ) (hy : y = F + l + ρ)
    (hz : z = F + 2 * l + ρ) : ((alt σ [x, x, y, y, z, z] : List BV) : Multiset BV) = stdM F l ρ := by
  subst hx hy hz
  simp only [alt, Bool.not_not, stdM]
  rw [← side_pair σ (F + ρ), ← side_pair σ (F + l + ρ), ← side_pair σ (F + 2 * l + ρ)]
  rfl

theorem xs_std {σ : Bool} {x y z F l : ℤ} {ρ : ℕ} (hx : x = F + ρ) (hy : y = F + l + ρ)
    (hz : z = F + 2 * l + ρ) : xs (alt σ [x, x, y, y, z, z]) = stdX F l ρ := by
  subst hx hy hz
  simp only [alt, Bool.not_not, xs_cc, lk_ns, lk_sn, xs_single, add_zero, stdX]
  rw [show F + ρ + (F + ρ) = 2 * F + 2 * (ρ : ℤ) by ring,
    show F + ρ + (F + l + ρ) = 2 * F + l + 2 * (ρ : ℤ) by ring,
    show F + l + ρ + (F + l + ρ) = 2 * F + 2 * l + 2 * (ρ : ℤ) by ring,
    show F + l + ρ + (F + 2 * l + ρ) = 2 * F + 3 * l + 2 * (ρ : ℤ) by ring,
    show F + 2 * l + ρ + (F + 2 * l + ρ) = 2 * F + 4 * l + 2 * (ρ : ℤ) by ring]
  abel

theorem std_last (σ : Bool) (x y z : ℤ) : ∃ p', alt σ [x, x, y, y, z, z] = p' ++ [(!σ, z)] :=
  ⟨[(σ, x), (!σ, x), (σ, y), (!σ, y), (σ, z)], by cases σ <;> rfl⟩

theorem sum_range_Ico1 {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ ρ ∈ Finset.range (n + 1), f ρ = f 0 + ∑ ρ ∈ Finset.Ico 1 (n + 1), f ρ := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]

theorem ds_swRow : ∀ i, ds (swRow i) = 0
  | 0 => ds_alt _ _
  | 1 => ds_alt _ _
  | 2 => ds_alt _ _
  | 3 => ds_alt _ _
  | _ + 4 => ds_alt _ _

theorem sum_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (p : ℕ) : ∀ n,
    ∑ ρ ∈ Finset.range (p * n), f ρ = ∑ g ∈ Finset.range p, ∑ i ∈ Finset.range n, f (g + p * i)
  | 0 => by simp
  | n + 1 => by
    rw [mul_add, mul_one, Finset.sum_range_add, sum_blocks f p n]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun g _ => by rw [add_comm]

/-- The strands of a triple of steps of stride `l = 2b + 1 = 5p`, switched in the groups `S`. -/
def swE (F : ℤ) (b p : ℕ) (S : Finset ℕ) (s : ℕ → Bool) (ρ : ℕ) : List BV :=
  if ρ % p ∈ S then (swRow (ρ / p)).map (aff (F + ((ρ % p : ℕ) : ℤ)) p)
  else alt (sd s b ρ) [F + ρ, F + ρ, F + (2 * b + 1) + ρ, F + (2 * b + 1) + ρ,
    F + 2 * (2 * b + 1) + ρ, F + 2 * (2 * b + 1) + ρ]

theorem swE_of_mem {F : ℤ} {b p : ℕ} {S : Finset ℕ} {s : ℕ → Bool} {g i : ℕ} (hg : g ∈ S)
    (hgp : g < p) : swE F b p S s (g + p * i) = (swRow i).map (aff (F + (g : ℤ)) p) := by
  have h1 : (g + p * i) % p = g := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgp]
  have h2 : (g + p * i) / p = i := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hgp, zero_add]
  rw [swE, h1, if_pos hg, h2]

theorem swE_of_not {F : ℤ} {b p : ℕ} {S : Finset ℕ} {s : ℕ → Bool} {ρ : ℕ} (hρ : ρ % p ∉ S) :
    swE F b p S s ρ = alt (sd s b ρ) [F + ρ, F + ρ, F + (2 * b + 1) + ρ, F + (2 * b + 1) + ρ,
      F + 2 * (2 * b + 1) + ρ, F + 2 * (2 * b + 1) + ρ] := by
  rw [swE, if_neg hρ]

/-- The switched row `i` of group `g` on the lattice `F + g + p k`: its rungs are those of the
standard row. -/
theorem std_row_aff {F : ℤ} {p g : ℕ} (i : ℕ) :
    (stdRow i).map (aff (F + (g : ℤ)) p) = alt (tside i)
      [F + (g : ℤ) + p * i, F + (g : ℤ) + p * i, F + (g : ℤ) + p * (i + 5),
        F + (g : ℤ) + p * (i + 5), F + (g : ℤ) + p * (i + 10), F + (g : ℤ) + p * (i + 10)] := by
  rw [stdRow, alt_map]
  rfl

theorem switch_sums {F : ℤ} {b p : ℕ} (hp : 2 * b + 1 = 5 * p) (S : Finset ℕ)
    (hS : ∀ g ∈ S, 1 ≤ g ∧ 2 * g < p) (s : ℕ → Bool) :
    (∑ ρ ∈ Finset.Ico 1 (2 * b + 1), ((swE F b p S s ρ : List BV) : Multiset BV) =
      ∑ ρ ∈ Finset.Ico 1 (2 * b + 1), stdM F (2 * b + 1) ρ) ∧
    ∑ ρ ∈ Finset.Ico 1 (2 * b + 1), xs (swE F b p S s ρ) =
      ∑ ρ ∈ Finset.Ico 1 (2 * b + 1), stdX F (2 * b + 1) ρ := by
  have hpz : (0 : ℤ) ≤ p := by positivity
  have hl : (2 * (b : ℤ) + 1) = 5 * p := by exact_mod_cast hp
  have ex : ∀ g i : ℕ, F + (g : ℤ) + p * (i : ℤ) = F + ((g + p * i : ℕ) : ℤ) ∧
      F + (g : ℤ) + p * ((i : ℤ) + 5) = F + (2 * b + 1) + ((g + p * i : ℕ) : ℤ) ∧
      F + (g : ℤ) + p * ((i : ℤ) + 10) = F + 2 * (2 * b + 1) + ((g + p * i : ℕ) : ℤ) := by
    intro g i
    refine ⟨by push_cast; ring, by rw [hl]; push_cast; ring, by rw [hl]; push_cast; ring⟩
  -- the columns
  have colM : ∀ g < p, ∑ i ∈ Finset.range 5, ((swE F b p S s (g + p * i) : List BV) : Multiset BV) =
      ∑ i ∈ Finset.range 5, stdM F (2 * b + 1) (g + p * i) := by
    intro g hg
    by_cases hgS : g ∈ S
    · simp only [swE_of_mem hgS hg, ← Multiset.map_coe]
      rw [← map_fsum, table_verts, map_fsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Multiset.map_coe, std_row_aff]
      exact coe_std (ex g i).1 (ex g i).2.1 (ex g i).2.2
    · refine Finset.sum_congr rfl fun i _ => ?_
      have : (g + p * i) % p ∉ S := by
        rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
      rw [swE_of_not this]
      exact coe_std rfl rfl rfl
  have colX : ∀ g < p, ∑ i ∈ Finset.range 5, xs (swE F b p S s (g + p * i)) =
      ∑ i ∈ Finset.range 5, stdX F (2 * b + 1) (g + p * i) := by
    intro g hg
    by_cases hgS : g ∈ S
    · simp only [swE_of_mem hgS hg, xs_aff]
      rw [← map_fsum, table_sums, map_fsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← xs_aff, std_row_aff]
      exact xs_std (ex g i).1 (ex g i).2.1 (ex g i).2.2
    · refine Finset.sum_congr rfl fun i _ => ?_
      have : (g + p * i) % p ∉ S := by
        rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
      rw [swE_of_not this]
      exact xs_std rfl rfl rfl
  have h0 : (0 : ℕ) % p ∉ S := fun h => by have := (hS _ h).1; simp at this
  constructor
  · have tot := (sum_blocks (fun ρ => ((swE F b p S s ρ : List BV) : Multiset BV)) p 5).trans
      ((Finset.sum_congr rfl fun g hg => colM g (Finset.mem_range.1 hg)).trans
        (sum_blocks (stdM F (2 * b + 1)) p 5).symm)
    rw [show p * 5 = 2 * b + 1 by omega, sum_range_Ico1, sum_range_Ico1, swE_of_not h0,
      coe_std rfl rfl rfl] at tot
    exact add_left_cancel tot
  · have tot := (sum_blocks (fun ρ => xs (swE F b p S s ρ)) p 5).trans
      ((Finset.sum_congr rfl fun g hg => colX g (Finset.mem_range.1 hg)).trans
        (sum_blocks (stdX F (2 * b + 1)) p 5).symm)
    rw [show p * 5 = 2 * b + 1 by omega, sum_range_Ico1, sum_range_Ico1, swE_of_not h0,
      xs_std rfl rfl rfl] at tot
    exact add_left_cancel tot

/-- **F.5, the switch.** Three steps of stride `l = 2b + 1 = 5p` in which the groups `g ∈ S`
(`1 ≤ g`, `2g < p`) are switched: the strands at residues `g + p i`, `i < 5`, follow the table.
The strand sides must be those of the table. -/
theorem Cut.switch {F : ℤ} {b p : ℕ} {s : ℕ → Bool} {c : ℕ → ℕ} {MS : Multiset BV}
    {XS : Multiset ℤ} (h : Cut F b s c MS XS) (hp : 2 * b + 1 = 5 * p) (S : Finset ℕ)
    (hS : ∀ g ∈ S, 1 ≤ g ∧ 2 * g < p) (hside : ∀ g ∈ S, ∀ i < 5, sd s b (g + p * i) = tside i) :
    Cut (F + 3 * (2 * b + 1)) b s
      (fun r => (swE F b p S s (2 * b - r)).length + c r + (swE F b p S s (r + 1)).length)
      (MS + rung F + rung (F + (2 * b + 1)) + rung (F + 2 * (2 * b + 1)))
      (XS + {2 * F} + {2 * F + (2 * b + 1)} + {2 * F + 2 * (2 * b + 1)} +
        {2 * F + 3 * (2 * b + 1)} + {2 * F + 4 * (2 * b + 1)} + {2 * F + 5 * (2 * b + 1)}) := by
  have hpz : (0 : ℤ) ≤ p := by positivity
  have hl : (2 * (b : ℤ) + 1) = 5 * p := by exact_mod_cast hp
  obtain ⟨hsM, hsX⟩ := switch_sums (F := F) hp S hS s
  refine (h.ext3 (swE F b p S s) (fun ρ => (swE F b p S s ρ : Multiset BV))
    (fun ρ => xs (swE F b p S s ρ)) (fun ρ h1 h2 => ?_) hsM hsX).congr rfl rfl
    (by funext r; simp only [Multiset.coe_card]) rfl rfl
  beta_reduce
  by_cases hρ : ρ % p ∈ S
  · have hpp : 0 < p := by have := (hS _ hρ).2; omega
    have hi : ρ / p < 5 := by
      rw [Nat.div_lt_iff_lt_mul hpp]; omega
    have hρe : ρ = ρ % p + p * (ρ / p) := (Nat.mod_add_div ρ p).symm
    have hmem := hρ
    rw [hρe, swE_of_mem hmem (Nat.mod_lt _ hpp)]
    obtain ⟨ha, hb⟩ := table_ends (ρ / p) hi
    have P := (PD.of_list (swRow (ρ / p)) (List.head?_eq_some_iff.1 ha)
      (List.getLast?_eq_some_iff.1 hb)).aff (F + ((ρ % p : ℕ) : ℤ)) hpz
    refine P.cast ?_ ?_ (by rw [Multiset.map_coe]) (by rw [xs_aff])
      (by rw [ds_swRow, Multiset.map_zero])
    · rw [← hρe]
      show (tside (ρ / p), F + ((ρ % p : ℕ) : ℤ) + p * ((ρ / p : ℕ) : ℤ)) = _
      rw [← hside _ hρ _ hi, ← hρe]
      congr 1
      conv_rhs => rw [hρe]
      push_cast; ring
    · rw [← hρe]
      show (!tside (ρ / p), F + ((ρ % p : ℕ) : ℤ) + p * (((ρ / p : ℕ) : ℤ) + 10)) = _
      rw [← hside _ hρ _ hi, ← hρe]
      congr 1
      conv_rhs => rw [hρe]
      push_cast; rw [hl]; ring
  · rw [swE_of_not hρ]
    refine (PD.of_list _ ?_ (std_last _ _ _ _)).cast rfl rfl rfl rfl (ds_alt _ _)
    exact ⟨_, rfl⟩

end LargeTrees.BoundedSkeleton
