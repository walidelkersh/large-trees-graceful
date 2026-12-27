import LargeTrees.ManyLeaves.Orbits
import LargeTrees.ManyLeaves.ScheduledRows

/-!
# Class 2, large sites: the zone of the sections

`Zone w M`: the positions of the ranks of the sections, `Occ`, without the index. **`zone_count`**: when the indices are all numbers
below `M / 2` in the classes `Z`, the zone holds exactly as many labels of these classes as the sections use.
**`exists_share`**: classes closed under doubling with a prescribed number.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

/-- Positions of section labels. -/
def Zone (w M : ℕ) (y : ℤ) : Prop :=
  y < w * M ∨ (((w + 2) * M < y ∧ y < (w + 3) * M) ∧ 4 ∣ y - (w + 2) * M - 2) ∨ (((w + 1) * M < y ∧ 2 * y < (2 * w + 3) * M) ∧ 2 ∣ y) ∨
    (((w + 8) * M < y ∧ y < (w + 9) * M) ∧ 4 ∣ y - (w + 8) * M) ∨ (((w + 4) * M < y ∧ 2 * y < (2 * w + 9) * M) ∧ 2 ∣ y)

theorem zone_iff {w M : ℕ} {W : ℤ} (hW : W = w * M) (y : ℤ) : Zone w M y ↔ y < W ∨ ((W + 2 * M < y ∧ y < W + 3 * M) ∧ 4 ∣ y - (W + 2 * M) - 2) ∨
    ((W + M < y ∧ 2 * y < 2 * W + 3 * M) ∧ 2 ∣ y) ∨ ((W + 8 * M < y ∧ y < W + 9 * M) ∧ 4 ∣ y - (W + 8 * M)) ∨
    ((W + 4 * M < y ∧ 2 * y < 2 * W + 9 * M) ∧ 2 ∣ y) := by
  unfold Zone
  rw [show ((w : ℤ) + 2) * M = W + 2 * M by rw [hW]; ring, show ((w : ℤ) + 3) * M = W + 3 * M by rw [hW]; ring,
    show ((w : ℤ) + 1) * M = W + M by rw [hW]; ring, show (2 * (w : ℤ) + 3) * M = 2 * W + 3 * M by rw [hW]; ring,
    show ((w : ℤ) + 8) * M = W + 8 * M by rw [hW]; ring, show ((w : ℤ) + 9) * M = W + 9 * M by rw [hW]; ring,
    show ((w : ℤ) + 4) * M = W + 4 * M by rw [hW]; ring, show (2 * (w : ℤ) + 9) * M = 2 * W + 9 * M by rw [hW]; ring, ← hW]

theorem occ_zone {w M a : ℕ} (hw : Even w) (hM : Odd M) (ha : 0 < a) (h2 : 2 * a < M) {y : ℤ} (h : Occ w M a y) : Zone w M y := by
  obtain ⟨m, rfl⟩ := hM
  obtain ⟨c, rfl⟩ := hw
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = (c : ℤ) * (2 * m + 1 : ℕ) := ⟨_, rfl⟩
  have e : ((c + c : ℕ) : ℤ) * (2 * m + 1 : ℕ) = 2 * W := by rw [hW]; push_cast; ring
  rw [zone_iff e.symm]
  unfold Occ at h
  rw [e, show (((c + c : ℕ) : ℤ) + 2) * (2 * m + 1 : ℕ) = 2 * W + 2 * (2 * m + 1) by rw [hW]; push_cast; ring,
    show (((c + c : ℕ) : ℤ) + 1) * (2 * m + 1 : ℕ) = 2 * W + (2 * m + 1) by rw [hW]; push_cast; ring,
    show (((c + c : ℕ) : ℤ) + 8) * (2 * m + 1 : ℕ) = 2 * W + 8 * (2 * m + 1) by rw [hW]; push_cast; ring,
    show (((c + c : ℕ) : ℤ) + 4) * (2 * m + 1 : ℕ) = 2 * W + 4 * (2 * m + 1) by rw [hW]; push_cast; ring] at h
  push_cast
  rcases h with h | ⟨h, h | h⟩ | ⟨h, h | h⟩
  · exact Or.inl h
  · right; left; omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; omega

/-- The zone changes at nine places. -/
theorem zone_edges (w M : ℕ) (P : ℤ) : ∃ Ed : Finset ℤ, Ed.card ≤ 9 ∧
    ∀ x x', 4 ∣ x' - x → (∀ e ∈ Ed, x ≤ e ↔ x' ≤ e) → (Zone w M (P - x') ↔ Zone w M (P - x)) := by
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = w * M := ⟨_, rfl⟩
  refine ⟨{P - W, P - (W + 2 * M) - 1, P - (W + 3 * M), P - (W + M) - 1, (2 * P - (2 * W + 3 * M)) / 2, P - (W + 8 * M) - 1, P - (W + 9 * M),
    P - (W + 4 * M) - 1, (2 * P - (2 * W + 9 * M)) / 2}, (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_six))))), fun x x' h4 h => ?_⟩
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10⟩ := h
  rw [zone_iff hW, zone_iff hW]
  refine or_congr (by omega) (or_congr (and_congr (and_congr ?_ ?_) ?_) (or_congr (and_congr (and_congr ?_ ?_) ?_) (or_congr
    (and_congr (and_congr ?_ ?_) ?_) (and_congr (and_congr ?_ ?_) ?_)))) <;> omega

theorem zone_count {D M w : ℕ} (hD : 0 < D) (hDM : D ∣ M) (hM : Odd M) (hw : Even w) {Z : Finset (ZMod D)} (h0 : 0 ∉ Z) (hn : ∀ z ∈ Z, -z ∈ Z)
    (hh : ∀ z, 2 * z ∈ Z → z ∈ Z) (Y : Finset ℕ) (hY : ∀ y ∈ Y, 0 < y ∧ (y : ZMod D) ∈ Z ∧ Zone w M y) :
    Y.card ≤ (reps M Z).card * (2 * w + 2) := by
  classical
  have c1 := two_mul_card_reps hD hDM hM Z hn
  rw [if_neg h0, add_zero] at c1
  have MD0 : ∀ k : ℕ, ((k * M : ℕ) : ZMod D) = 0 := fun k => (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 (hDM.mul_left _)
  have cov : Y ⊆ ((range (D * (w * (M / D)))).filter fun y : ℕ => (y : ZMod D) ∈ Z) ∪
      ((reps M Z).image fun a => if a % 2 = 1 then (w + 2) * M + 2 * a else (w + 8) * M + 2 * a) ∪
      (reps M Z).image fun a => if a % 2 = 1 then (w + 1) * M + a else (w + 4) * M + a := fun y hy => by
    obtain ⟨y0, y1, y2⟩ := hY y hy
    obtain ⟨W, hW⟩ : ∃ W : ℕ, W = w * M := ⟨_, rfl⟩
    have hW' : (W : ℤ) = w * M := by rw [hW]; push_cast; ring
    have W2 : 2 ∣ W := by rw [hW]; exact (even_iff_two_dvd.1 hw).mul_right _
    have M2 : M % 2 = 1 := Nat.odd_iff.1 hM
    rw [zone_iff hW'] at y2
    have sum : ∀ k : ℕ, (w + k) * M = W + k * M := fun k => by rw [hW]; ring
    rw [mem_union, mem_union]
    rcases y2 with h | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · left; left
      rw [mul_left_comm, Nat.mul_div_cancel' hDM, ← hW]
      exact mem_filter.2 ⟨mem_range.2 (by omega), y1⟩
    · left; right
      obtain ⟨a, ha⟩ : ∃ a, y = (w + 2) * M + 2 * a := ⟨(y - (W + 2 * M)) / 2, by rw [sum]; omega⟩
      have e : (y : ZMod D) = 2 * a := by rw [ha, Nat.cast_add, MD0]; push_cast; ring
      have ha' := ha; rw [sum] at ha'
      exact mem_image.2 ⟨a, mem_reps.2 ⟨by omega, by omega, hh _ (e ▸ y1)⟩, by rw [if_pos (by omega)]; exact ha.symm⟩
    · right
      obtain ⟨a, ha⟩ : ∃ a, y = (w + 1) * M + a := ⟨y - (W + 1 * M), by rw [sum]; omega⟩
      have e : (y : ZMod D) = a := by rw [ha, Nat.cast_add, MD0, zero_add]
      have ha' := ha; rw [sum] at ha'
      exact mem_image.2 ⟨a, mem_reps.2 ⟨by omega, by omega, e ▸ y1⟩, by rw [if_pos (by omega)]; exact ha.symm⟩
    · left; right
      obtain ⟨a, ha⟩ : ∃ a, y = (w + 8) * M + 2 * a := ⟨(y - (W + 8 * M)) / 2, by rw [sum]; omega⟩
      have e : (y : ZMod D) = 2 * a := by rw [ha, Nat.cast_add, MD0]; push_cast; ring
      have ha' := ha; rw [sum] at ha'
      exact mem_image.2 ⟨a, mem_reps.2 ⟨by omega, by omega, hh _ (e ▸ y1)⟩, by rw [if_neg (by omega)]; exact ha.symm⟩
    · right
      obtain ⟨a, ha⟩ : ∃ a, y = (w + 4) * M + a := ⟨y - (W + 4 * M), by rw [sum]; omega⟩
      have e : (y : ZMod D) = a := by rw [ha, Nat.cast_add, MD0, zero_add]
      have ha' := ha; rw [sum] at ha'
      exact mem_image.2 ⟨a, mem_reps.2 ⟨by omega, by omega, e ▸ y1⟩, by rw [if_neg (by omega)]; exact ha.symm⟩
  have h1 := card_le_card cov
  have h2 := card_union_le (((range (D * (w * (M / D)))).filter fun y : ℕ => (y : ZMod D) ∈ Z) ∪
      ((reps M Z).image fun a => if a % 2 = 1 then (w + 2) * M + 2 * a else (w + 8) * M + 2 * a))
      ((reps M Z).image fun a => if a % 2 = 1 then (w + 1) * M + a else (w + 4) * M + a)
  have h3 := card_union_le ((range (D * (w * (M / D)))).filter fun y : ℕ => (y : ZMod D) ∈ Z)
      ((reps M Z).image fun a => if a % 2 = 1 then (w + 2) * M + 2 * a else (w + 8) * M + 2 * a)
  have h4 := card_image_le (s := reps M Z) (f := fun a => if a % 2 = 1 then (w + 2) * M + 2 * a else (w + 8) * M + 2 * a)
  have h5 := card_image_le (s := reps M Z) (f := fun a => if a % 2 = 1 then (w + 1) * M + a else (w + 4) * M + a)
  have h6 := card_class_range (m := w * (M / D)) hD Z
  have h7 : Z.card * (w * (M / D)) = w * (2 * (reps M Z).card) := by rw [c1]; ring
  have h8 : (reps M Z).card * (2 * w + 2) = w * (2 * (reps M Z).card) + 2 * (reps M Z).card := by ring
  omega

/-- Classes closed under doubling and sign, outside `X`, with a prescribed number up to `2 p`. -/
theorem exists_share {L p : ℕ} (hL : Odd L) (hp : 0 < p) (hpL : (2 : ZMod L) ^ p = 1) (X : Finset (ZMod L)) (h0 : (0 : ZMod L) ∈ X)
    (h2 : ∀ x ∈ X, 2 * x ∈ X) (hn : ∀ x ∈ X, -x ∈ X) (r₀ : ℕ) (hr₀ : 2 * r₀ + X.card ≤ L) :
    ∃ Z : Finset (ZMod L), Disjoint X Z ∧ (∀ z ∈ Z, 2 * z ∈ Z) ∧ (∀ z ∈ Z, -z ∈ Z) ∧ Z.card ≤ 2 * r₀ ∧ 2 * r₀ ≤ Z.card + 2 * p := by
  classical
  have L0 : 0 < L := hL.pos
  haveI : NeZero L := ⟨L0.ne'⟩
  obtain ⟨A, a1, a2, a3, a4⟩ := exists_orbits L0 dvd_rfl dvd_rfl hL L0 hp hpL X h0 h2 hn r₀ (by rw [Nat.div_self L0]; omega)
  rw [Nat.div_self L0, mul_one] at a4
  have LL : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
  have dj : Disjoint (A.image fun a : ℕ => (a : ZMod L)) (A.image fun a : ℕ => -(a : ZMod L)) := disjoint_left.2 fun z h1 h3 => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h1
    obtain ⟨b, hb, e⟩ := mem_image.1 h3
    obtain ⟨b1, b2, -⟩ := a1 a ha
    obtain ⟨c1, c2, -⟩ := a1 b hb
    have : ((a + b : ℕ) : ZMod L) = 0 := by push_cast; rw [← e]; ring
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).1 this)
    omega
  have inj : ∀ a ∈ A, ∀ b ∈ A, (a : ZMod L) = b → a = b := fun a ha b hb e => by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rwa [Nat.mod_eq_of_lt (by have := a1 a ha; omega), Nat.mod_eq_of_lt (by have := a1 b hb; omega)] at this
  refine ⟨(A.image fun a : ℕ => (a : ZMod L)) ∪ A.image fun a : ℕ => -(a : ZMod L), disjoint_right.2 fun z hz hx => ?_, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · rcases mem_union.1 hz with h | h <;> obtain ⟨a, ha, rfl⟩ := mem_image.1 h
    · exact (a1 a ha).2.2 hx
    · exact (a1 a ha).2.2 (by have := hn _ hx; rwa [neg_neg] at this)
  · have key : ∀ a ∈ A, 2 * (a : ZMod L) ∈ (A.image fun a : ℕ => (a : ZMod L)) ∪ (A.image fun a : ℕ => -(a : ZMod L)) ∧
        -(2 * (a : ZMod L)) ∈ (A.image fun a : ℕ => (a : ZMod L)) ∪ (A.image fun a : ℕ => -(a : ZMod L)) := fun a ha => by
      have h1 := a2 a ha
      split_ifs at h1 with h3
      · have e : ((2 * a : ℕ) : ZMod L) = 2 * a := by push_cast; ring
        exact ⟨mem_union_left _ (mem_image.2 ⟨_, h1, e⟩), mem_union_right _ (mem_image.2 ⟨_, h1, by rw [e]⟩)⟩
      · have e : ((L - 2 * a : ℕ) : ZMod L) = -(2 * a) := by
          rw [Nat.cast_sub (by have := a1 a ha; omega), LL]; push_cast; ring
        exact ⟨mem_union_right _ (mem_image.2 ⟨_, h1, by rw [e, neg_neg]⟩), mem_union_left _ (mem_image.2 ⟨_, h1, e⟩)⟩
    rcases mem_union.1 hz with h | h <;> obtain ⟨a, ha, rfl⟩ := mem_image.1 h
    · exact (key a ha).1
    · rw [mul_neg]; exact (key a ha).2
  · rcases mem_union.1 hz with h | h <;> obtain ⟨a, ha, rfl⟩ := mem_image.1 h
    · exact mem_union_right _ (mem_image_of_mem _ ha)
    · rw [neg_neg]; exact mem_union_left _ (mem_image_of_mem _ ha)
  · rw [card_union_of_disjoint dj, card_image_of_injOn fun a ha b hb e => inj a ha b hb e,
      card_image_of_injOn fun a ha b hb e => inj a ha b hb (neg_injective e)]
    omega

end LargeTrees.ManyLeaves
