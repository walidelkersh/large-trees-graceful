import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Rows `(a, y, |a - y|)`: tilings, classes and allocation

Lemma `rows` (`completion.tex`). An object has a part (0 parent, 1 label, 2 length) and a numerical
value, so repeated parents are different objects with equal values. A multiset of objects is tiled if
it is a sum of rows. `Supply`, `Make` and `make_sum` adapt Dumas's `Allocate.lean` and
`Completion/Allocate.lean` from bags on slots to finsets of arbitrary objects.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Function
open scoped Classical

variable {S : Type} [DecidableEq S]

/-- Objects with a part and a value. -/
structure Obj (S : Type) where
  part : S → Fin 3
  val : S → ℕ

/-- Part and parity. -/
abbrev Cls := Fin 3 × Bool

variable (O : Obj S)

def Obj.IsRow (a y d : S) : Prop :=
  O.part a = 0 ∧ O.part y = 1 ∧ O.part d = 2 ∧ ((O.val a : ℤ) - O.val y).natAbs = O.val d

/-- Multisets that split into rows. -/
def Obj.T : AddSubmonoid (Multiset S) :=
  AddSubmonoid.closure {m | ∃ a y d, O.IsRow a y d ∧ m = {a} + {y} + {d}}

def Obj.cls (s : S) : Cls := (O.part s, decide (O.val s % 2 = 1))

/-- Class counts. -/
def Obj.cnt (m : Multiset S) (j : Cls) : ℕ := m.countP fun s => O.cls s = j

/-- Equal parts and even combined sum. -/
def Balanced (v : Cls → ℕ) : Prop :=
  v (0, false) + v (0, true) = v (1, false) + v (1, true) ∧
  v (0, false) + v (0, true) = v (2, false) + v (2, true) ∧
  (v (0, true) + v (1, true) + v (2, true)) % 2 = 0

variable {O}

omit [DecidableEq S] in
theorem Obj.IsRow.mem {a y d : S} (h : O.IsRow a y d) : ({a} + {y} + {d} : Multiset S) ∈ O.T :=
  AddSubmonoid.subset_closure ⟨a, y, d, h, rfl⟩

omit [DecidableEq S] in
theorem cnt_add (m n : Multiset S) (j : Cls) : O.cnt (m + n) j = O.cnt m j + O.cnt n j :=
  Multiset.countP_add _ _ _

omit [DecidableEq S] in
theorem cnt_singleton (s : S) (j : Cls) : O.cnt {s} j = if O.cls s = j then 1 else 0 := by
  rw [Obj.cnt, ← Multiset.cons_zero, Multiset.countP_cons]
  simp

omit [DecidableEq S] in
theorem cnt_sum {I : Type} (s : Finset I) (f : I → Multiset S) (j : Cls) :
    O.cnt (∑ i ∈ s, f i) j = ∑ i ∈ s, O.cnt (f i) j := by
  induction s using Finset.induction_on with
  | empty => simp [Obj.cnt]
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, cnt_add, ih]

omit [DecidableEq S] in
theorem cnt_finset (X : Finset S) (j : Cls) : O.cnt X.val j = (X.filter fun s => O.cls s = j).card := by
  rw [Obj.cnt, Multiset.countP_eq_card_filter]
  rfl

theorem Balanced.add {v w : Cls → ℕ} (hv : Balanced v) (hw : Balanced w) :
    Balanced (fun j => v j + w j) := by
  obtain ⟨h1, h2, h3⟩ := hv
  obtain ⟨g1, g2, g3⟩ := hw
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem Balanced.cancel {v w : Cls → ℕ} (h : Balanced (fun j => v j + w j)) (hv : Balanced v) :
    Balanced w := by
  obtain ⟨h1, h2, h3⟩ := hv
  obtain ⟨g1, g2, g3⟩ := h
  dsimp only at g1 g2 g3
  refine ⟨?_, ?_, ?_⟩ <;> omega

omit [DecidableEq S] in
theorem T_balanced {m : Multiset S} (h : m ∈ O.T) : Balanced (O.cnt m) := by
  induction h using AddSubmonoid.closure_induction with
  | mem m hm =>
    obtain ⟨a, y, d, ⟨h0, h1, h2, h3⟩, rfl⟩ := hm
    have hd : (O.val d) % 2 = (O.val a + O.val y) % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one (O.val a) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (O.val y) with hy | hy <;>
    · have hd' : (O.val d) % 2 = (O.val a % 2 + O.val y % 2) % 2 := by omega
      rw [ha, hy] at hd'
      norm_num at hd'
      refine ⟨?_, ?_, ?_⟩ <;> simp only [cnt_add, cnt_singleton] <;>
        simp [Obj.cls, h0, h1, h2, ha, hy, hd']
  | one => simp [Balanced, Obj.cnt]
  | mul m n _ _ hm hn =>
    have := hm.add hn
    simpa only [Balanced, cnt_add] using this

/-! ### Row types -/

/-- Class of each entry of a row whose parent and label have the given parities. -/
def entry (θ : Bool × Bool) : Fin 3 → Cls := ![(0, θ.1), (1, θ.2), (2, xor θ.1 θ.2)]

def typeVec (θ : Bool × Bool) (j : Cls) : ℕ := ∑ p, if entry θ p = j then 1 else 0

theorem typeVec_eq : ∀ (θ : Bool × Bool) (i : Fin 3) (b : Bool), typeVec θ (i, b) =
    if (![θ.1, θ.2, xor θ.1 θ.2] : Fin 3 → Bool) i = b then 1 else 0 := by decide

/-- Counts needed to top a small balanced vector up to `2l` in every class. -/
theorem supplement {v : Cls → ℕ} (hv : Balanced v) {l : ℕ} (hl : v (0, false) + v (0, true) ≤ l) :
    ∃ p : Bool × Bool → ℕ, (∀ θ, p θ ≤ 2 * l) ∧ ∀ j, v j + ∑ θ, p θ * typeVec θ j = 2 * l := by
  obtain ⟨h1, h2, h3⟩ := hv
  generalize hu : (v (0, true) + v (1, true) + v (2, true)) / 2 = u
  have hu2 : 2 * u = v (0, true) + v (1, true) + v (2, true) := by omega
  let p : Bool × Bool → ℕ := fun θ => match θ with
    | (true, true) => l + v (2, true) - u
    | (true, false) => l + v (1, true) - u
    | (false, true) => l + v (0, true) - u
    | (false, false) => l + u - (v (0, false) + v (0, true))
  refine ⟨p, ?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ <;> simp only [p] <;> omega
  · rintro ⟨i, b⟩
    fin_cases i <;> cases b <;>
      simp [Fintype.sum_prod_type, typeVec_eq, p] <;> omega

theorem entry_exists (j : Cls) : ∃ θ p, entry θ p = j := by
  obtain ⟨i, b⟩ := j
  fin_cases i
  · exact ⟨(b, false), 0, rfl⟩
  · exact ⟨(false, b), 1, rfl⟩
  · exact ⟨(false, b), 2, by simp [entry]⟩

variable (O) in
/-- A tiled triple with one object in each entry class. -/
def Obj.Typed (θ : Bool × Bool) (X : Finset S) : Prop :=
  ∃ x : Fin 3 → S, (∀ p, O.cls (x p) = entry θ p) ∧ X.val = ∑ p, {x p} ∧ X.val ∈ O.T

omit [DecidableEq S] in
theorem Obj.Typed.cnt {θ : Bool × Bool} {X : Finset S} (h : O.Typed θ X) (j : Cls) :
    O.cnt X.val j = typeVec θ j := by
  obtain ⟨x, hx, he, _⟩ := h
  rw [he, cnt_sum]
  exact sum_congr rfl fun p _ => by rw [cnt_singleton, hx]

omit [DecidableEq S] in
theorem Obj.Typed.card {θ : Bool × Bool} {X : Finset S} (h : O.Typed θ X) : X.card = 3 := by
  obtain ⟨x, _, he, _⟩ := h
  rw [Finset.card, he, Fin.sum_univ_three]
  rfl

/-! ### Allocation -/

variable {m k l : ℕ} {U V B X Y : Finset S} {P Q : Multiset S → Prop}

theorem val_union (h : Disjoint X Y) : (X ∪ Y).val = X.val + Y.val := by
  rw [← disjUnion_eq_union _ _ h]; rfl

theorem val_sdiff (h : X ⊆ Y) : (Y \ X).val + X.val = Y.val := by
  rw [← val_union sdiff_disjoint, sdiff_union_of_subset h]

def Supply (U : Finset S) (m : ℕ) (Φ : Finset S → Prop) : Prop :=
  ∀ B : Finset S, B.card ≤ m → ∃ X ⊆ U, Disjoint B X ∧ Φ X

def Make (U : Finset S) (m k : ℕ) (P : Multiset S → Prop) : Prop :=
  ∀ B : Finset S, B.card + k ≤ m → ∃ X ⊆ U, X.card ≤ k ∧ Disjoint B X ∧ P X.val

omit [DecidableEq S] in
theorem Make.map (h : Make U m k P) (f : ∀ A, P A → Q A) : Make U m k Q := fun B hB => by
  obtain ⟨X, hX, hc, hd, hp⟩ := h B hB
  exact ⟨X, hX, hc, hd, f _ hp⟩

omit [DecidableEq S] in
theorem Make.weaken (h : Make U m k P) (hk : k ≤ l) : Make U m l P := fun B hB => by
  obtain ⟨X, hX, hc, hd, hp⟩ := h B (by omega)
  exact ⟨X, hX, hc.trans hk, hd, hp⟩

theorem Make.seq (h : Make U m k P) (f : ∀ A, P A → Make U m l (fun D => Q (A + D))) :
    Make U m (k + l) Q := fun B hB => by
  obtain ⟨X, hX, hc, hd, hp⟩ := h B (by omega)
  have hb := card_union_le B X
  obtain ⟨Y, hY, hc', hd', hq⟩ := f _ hp (B ∪ X) (by omega)
  obtain ⟨h1, h2⟩ := disjoint_union_left.1 hd'
  exact ⟨X ∪ Y, union_subset hX hY, (card_union_le _ _).trans (Nat.add_le_add hc hc'),
    disjoint_union_right.2 ⟨hd, h1⟩, by rwa [val_union h2]⟩

omit [DecidableEq S] in
theorem make_zero (h : P 0) : Make U m 0 P := fun _ _ => ⟨∅, by simp, by simp, by simp, h⟩

theorem make_sum {I : Type} (s : Finset I) (a : I → ℕ) (p : I → Multiset S → Prop)
    (h : ∀ i ∈ s, Make U m (a i) (p i)) :
    Make U m (∑ i ∈ s, a i) (fun A => ∃ f : I → Multiset S,
      (∀ i ∈ s, p i (f i)) ∧ A = ∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact make_zero ⟨fun _ => 0, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine (h i (mem_insert_self _ _)).seq fun A hA => ?_
    refine (ih fun j hj => h j (mem_insert_of_mem hj)).map ?_
    rintro D ⟨f, hf, rfl⟩
    have hne (j : I) (hj : j ∈ s) : j ≠ i := by rintro rfl; exact hi hj
    refine ⟨update f i A, fun j hj => ?_, ?_⟩
    · rcases mem_insert.1 hj with rfl | hm
      · simpa using hA
      · rw [update_of_ne (hne j hm)]; exact hf j hm
    · rw [sum_insert hi, update_self]
      congr 1
      exact sum_congr rfl fun j hj => (update_of_ne (hne j hj) _ _).symm

omit [DecidableEq S] in
theorem Supply.make {Φ : Finset S → Prop} (h : Supply U m Φ)
    (f : ∀ X, X ⊆ U → Φ X → ∃ Y ⊆ X, Y.card ≤ k ∧ P Y.val) : Make U m k P := fun B hB => by
  obtain ⟨X, hX, hd, hx⟩ := h B (by omega)
  obtain ⟨Y, hY, hk, hp⟩ := f X hX hx
  exact ⟨Y, hY.trans hX, hk, hd.mono_right hY, hp⟩

/-- First choose `X` away from a fixed set `F`, then continue. -/
theorem Supply.start {Φ : Finset S → Prop} (h : Supply U m Φ) (F : Finset S) (hF : F.card ≤ k + l)
    (f : ∀ X, X ⊆ U → Disjoint F X → Φ X → X.card ≤ k ∧ Make U m l (fun D => Q (X.val + D))) :
    Make U m (k + l) Q := fun B hB => by
  have h1 := card_union_le B F
  obtain ⟨X, hX, hd, hx⟩ := h (B ∪ F) (by omega)
  obtain ⟨hd1, hd2⟩ := disjoint_union_left.1 hd
  obtain ⟨hc, hm⟩ := f X hX hd2 hx
  have h2 := card_union_le B X
  obtain ⟨Y, hY, hc', hd', hq⟩ := hm (B ∪ X) (by omega)
  obtain ⟨h3, h4⟩ := disjoint_union_left.1 hd'
  exact ⟨X ∪ Y, union_subset hX hY, (card_union_le _ _).trans (Nat.add_le_add hc hc'),
    disjoint_union_right.2 ⟨hd1, h3⟩, by rwa [val_union h4]⟩

end LargeTrees.Rows
