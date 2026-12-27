import LargeTrees.Completion.Round
import Graceful.Thinning
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Disjoint families under a random colouring (D.3 §5)

`Pack A W`: the sets in `W` are pairwise disjoint subsets of `A`. Every element of `A` gets a random colour.
**`thin_family`**: for finitely many such families at once the number of members of one colour is close to its mean
(the concentration bound is `failure_tests` from Dumas's library; the plan is that of Dumas's `Packets.lean` and
`DisjointPaths.lean`, there for sets of at most `5` elements).
`many Q M P`: whichever fewer than `M` elements are deleted, `Q` still contains a set with property `P`.
**`pack_of_many`** and **`close.many`** pass between this property and disjoint families; sets have at most `14` elements.
-/

noncomputable section
namespace LargeTrees.Completion
open Finset Slot RandomTree.Colour
open RandomTree.Reserve (errorProb)
open scoped Classical

variable {n N M k : ℕ} {A B Q : Finset (Slot n)} {V W : Finset (Finset (Slot n))} {P : Finset (Slot n) → Prop} {a δ : ℝ}

/-- Pairwise disjoint subsets of `A`. -/
def Pack (A : Finset (Slot n)) (W : Finset (Finset (Slot n))) : Prop :=
  (∀ Z ∈ W, Z ⊆ A) ∧ ∀ Z ∈ W, ∀ Y ∈ W, ∀ i ∈ Z, i ∈ Y → Z = Y

theorem Pack.mono (h : Pack A W) (hV : V ⊆ W) : Pack A V :=
  ⟨fun Z hZ => h.1 Z (hV hZ), fun Z hZ Y hY => h.2 Z (hV hZ) Y (hV hY)⟩

/-- The elements of colour `c`. -/
def chosen (A : Finset (Slot n)) (x : ↥A → Hue) (c : Hue) : Finset (Slot n) := A.filter fun i => ∃ h : i ∈ A, x ⟨i, h⟩ = c

theorem chosen_sub (x : ↥A → Hue) (c : Hue) : chosen A x c ⊆ A := filter_subset _ _

theorem chosen_disjoint (x : ↥A → Hue) {c d : Hue} (h : c ≠ d) : Disjoint (chosen A x c) (chosen A x d) :=
  disjoint_filter.2 fun _ _ ⟨_, h1⟩ ⟨_, h2⟩ => h (h1.symm.trans h2)

/-- Test that counts the members of `W` of colour `c`. -/
def colourTest (A : Finset (Slot n)) (W : Finset (Finset (Slot n))) (c : Hue) : Test ↥A Hue (Finset (Slot n)) where
  slots Z := Z.subtype (· ∈ A)
  want _ _ := c
  weight Z := if Z ∈ W then 1 else 0

theorem score_colourTest (h : Pack A W) (c : Hue) (x : ↥A → Hue) :
    RandomTree.Colour.score (colourTest A W c) x = ((W.filter fun Z => Z ⊆ chosen A x c).card : ℝ) := by
  simp only [RandomTree.Colour.score, colourTest, hit, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun Z hZ => ?_
  have e : (∀ i ∈ Z.subtype (· ∈ A), x i = c) ↔ Z ⊆ chosen A x c :=
    ⟨fun H i hi => mem_filter.2 ⟨h.1 Z hZ hi, h.1 Z hZ hi, H ⟨i, h.1 Z hZ hi⟩ (mem_subtype.2 hi)⟩,
      fun H i hi => (mem_filter.1 (H (mem_subtype.1 hi))).2.2⟩
  by_cases H : Z ⊆ chosen A x c
  · rw [if_pos (e.2 H), if_pos H, Nat.cast_one]
  · rw [if_neg (mt e.1 H), if_neg H, Nat.cast_zero]

theorem forecast_colourTest (h : Pack A W) (p : Law Hue) (c : Hue) :
    forecast (fun _ => p) (colourTest A W c) = ∑ Z ∈ W, p.mass c ^ Z.card := by
  simp only [forecast, colourTest, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, prod_const, card_subtype]
  exact sum_congr rfl fun Z hZ => by rw [filter_true_of_mem (h.1 Z hZ)]

theorem exposure_colourTest (h : Pack A W) (c : Hue) (i : ↥A) : exposure (colourTest A W c) i ≤ 1 := by
  have e : exposure (colourTest A W c) i = ((W.filter fun Z => i.1 ∈ Z).card : ℝ) := by
    have all : (W.filter fun Z => i.1 ∈ Z) = univ.filter fun Z => Z ∈ W ∧ i.1 ∈ Z := by ext; simp
    rw [all, natCast_card_filter]
    refine sum_congr rfl fun Z _ => ?_
    by_cases h1 : Z ∈ W <;> by_cases h2 : i.1 ∈ Z <;> simp [colourTest, h1, h2]
  rw [e]
  exact_mod_cast card_le_one.2 fun Z hZ Y hY =>
    h.2 Z (mem_filter.1 hZ).1 Y (mem_filter.1 hY).1 i.1 (mem_filter.1 hZ).2 (mem_filter.1 hY).2

/-- The number of members of `W` inside `B` is within `δ` of its mean for density `a`. -/
def close (W : Finset (Finset (Slot n))) (B : Finset (Slot n)) (a δ : ℝ) : Prop :=
  |((W.filter fun Z => Z ⊆ B).card : ℝ) - ∑ Z ∈ W, a ^ Z.card| < δ

theorem thin_family {I : Type} [Fintype I] (p : Law Hue) (c : I → Hue) (V : I → Finset (Finset (Slot n)))
    (h : ∀ i, Pack A (V i)) (hN : 0 < N) (ha : A.card ≤ N) {δ : ℝ} (hd : 0 < δ) (hb : (Fintype.card I : ℝ) * errorProb N δ < 1) :
    ∃ x : ↥A → Hue, ∀ i, close (V i) (chosen A x (c i)) (p.mass (c i)) δ := by
  have n0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have bad := RandomTree.Restricted.failure_tests (fun _ : ↥A => p) (fun i => colourTest A (V i) (c i)) n0
    (by rw [Fintype.card_coe]; exact Nat.cast_le.2 ha) n0 (fun i s => (exposure_colourTest (h i) (c i) s).trans_eq (div_self n0.ne').symm) hd
  rw [mul_assoc] at bad
  obtain ⟨x, -, hx⟩ := positive_outcome (bad.trans_lt hb)
  refine ⟨x, fun i => ?_⟩
  have := not_not.1 hx i
  rwa [score_colourTest (h i), forecast_colourTest (h i)] at this

/-- After fewer than `m` deletions `A` still contains a set with property `P`. -/
def many (A : Finset (Slot n)) (m : ℕ) (P : Finset (Slot n) → Prop) : Prop := ∀ B : Finset (Slot n), B.card < m → ∃ Z ⊆ A \ B, P Z

/-- A largest disjoint family of sets with property `P` has at least `M` members. -/
theorem pack_of_many (h : many A (14*M) P) (hv : ∀ Z, P Z → 1 ≤ Z.card ∧ Z.card ≤ 14) : ∃ W, Pack A W ∧ W.card = M ∧ ∀ Z ∈ W, P Z := by
  obtain ⟨W, hW, top⟩ := (univ.filter fun W : Finset (Finset (Slot n)) => Pack A W ∧ ∀ Z ∈ W, P Z).exists_max_image card
    ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [Pack], by simp⟩⟩
  obtain ⟨-, pW, hP⟩ := mem_filter.1 hW
  rcases le_or_lt M W.card with hM | hM
  · obtain ⟨V, hV, cV⟩ := exists_subset_card_eq hM
    exact ⟨V, pW.mono hV, cV, fun Z hZ => hP Z (hV hZ)⟩
  exfalso
  obtain ⟨Z, hZ, pZ⟩ := h (W.biUnion id) ((card_biUnion_le_card_mul W id 14 fun Y hY => (hv Y (hP Y hY)).2).trans_lt (by omega))
  have new : ∀ Y ∈ W, ∀ i ∈ Z, i ∉ Y := fun Y hY i hi h' => (mem_sdiff.1 (hZ hi)).2 (mem_biUnion.2 ⟨Y, hY, h'⟩)
  have hn : Z ∉ W := fun hZW => by
    obtain ⟨i, hi⟩ := card_pos.1 (hv Z pZ).1
    exact new Z hZW i hi hi
  have big := top (insert Z W) (mem_filter.2 ⟨mem_univ _, ⟨?_, ?_⟩, ?_⟩)
  · rw [card_insert_of_not_mem hn] at big; omega
  · exact forall_mem_insert _ _ _ |>.2 ⟨hZ.trans sdiff_subset, pW.1⟩
  · intro X hX Y hY i iX iY
    rcases mem_insert.1 hX with eX | oX <;> rcases mem_insert.1 hY with eY | oY
    · rw [eX, eY]
    · exact absurd iY (new Y oY i (eX ▸ iX))
    · exact absurd iX (new X oX i (eY ▸ iY))
    · exact pW.2 X oX Y oY i iX iY
  · exact forall_mem_insert _ _ _ |>.2 ⟨pZ, hP⟩

/-- Fewer than `M` elements cannot meet `M` disjoint sets. -/
theorem Pack.hit (h : Pack A W) (hs : ∀ Z ∈ W, P Z) (hm : M ≤ (W.filter fun Z => Z ⊆ Q).card) : many Q M P := by
  intro B hB
  by_contra! no
  refine absurd (card_le_card_of_forall_subsingleton (fun Z i => i ∈ Z) (fun Z hZ => ?_) fun i _ Z hZ Y hY => ?_) (not_le.2 (hB.trans_le hm))
  · by_contra! H
    exact no Z (subset_sdiff.2 ⟨(mem_filter.1 hZ).2, disjoint_right.2 H⟩) (hs Z (mem_filter.1 hZ).1)
  · exact h.2 Z (mem_filter.1 hZ.1).1 Y (mem_filter.1 hY.1).1 i hZ.2 hY.2

theorem close.many (hc : close W Q a δ) (hw : Pack A W) (hp : ∀ Z ∈ W, P Z) (hs : ∀ Z ∈ W, Z.card ≤ 14) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : (k:ℝ)+δ ≤ W.card*a^14) : many Q k P := by
  have mean : W.card • a^14 ≤ ∑ Z ∈ W, a^Z.card := card_nsmul_le_sum _ _ _ fun Z hZ => pow_le_pow_of_le_one ha.1 ha.2 (hs Z hZ)
  rw [nsmul_eq_mul] at mean
  exact hw.hit hp (Nat.cast_le (α := ℝ).1 (by linarith only [mean, hb, (abs_lt.1 hc).1]))

/-- The elements of `B` as sets with one element. -/
def singles (B : Finset (Slot n)) : Finset (Finset (Slot n)) := B.map ⟨singleton, singleton_injective⟩

theorem pack_singles (hb : B ⊆ A) : Pack A (singles B) := by
  simp only [Pack, singles, forall_mem_map, Function.Embedding.coeFn_mk, mem_singleton, singleton_subset_iff]
  exact ⟨fun i hi => hb hi, fun i _ j _ k hi hj => by rw [← hi, ← hj]⟩

theorem close.singles_count (h : close (singles B) Q a δ) : |((B ∩ Q).card:ℝ) - B.card*a| < δ := by
  simpa [close, singles, filter_map, Function.comp_def, filter_mem_eq_inter] using h

end LargeTrees.Completion
