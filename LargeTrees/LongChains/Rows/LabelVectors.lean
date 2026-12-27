import LargeTrees.LongChains.Placement.NearlyAllRows

/-!
# Classes 3/4: rows given by label vectors

The outcome of a row is the vector `ω : J → Fin H` of the labels of its variables. Its law is *spread* if it is at most `c` times a mixture of product laws all of whose
atoms are at most `s`. A request asks for the label of one variable (with a class) or for the length of an edge; an end of an edge is a variable or one of its two mirror images.
`Rq.fix i σ c`: length of an edge from the variable `i` to a packet whose label `c` is known. `Rq.Tie`: the label of a variable and such a length determine each other.
-/

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- At most `c` times a mixture of products with atoms `≤ s`. -/
def Spread {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} (c s : ℝ) (p : Law (J → Fin H)) : Prop :=
  0 ≤ c ∧ ∃ (A : Type) (_ : Fintype A) (w : Law A) (P : A → J → Law (Fin H)), (∀ a i x, (P a i).mass x ≤ s) ∧ ∀ ω, p.mass ω ≤ c * mean w fun a => (product (P a)).mass ω

/-- Label of an end: the label itself or a side of the gadget centred there. -/
def vl (H : ℕ) (σ : Option Bool) (x : ℕ) : ℤ := match σ with
  | none => x
  | some false => H - 1 - x
  | some true => H - x

/-- Requests: nothing, the label of a variable in class `c`, a length, or the distance of a variable to the fixed label `c` (any integer). -/
inductive Rq (J : Type)
  | no : Rq J
  | lab : Fin 3 → J → Rq J
  | len : J → J → Option Bool → Option Bool → Rq J
  | fix : J → Option Bool → ℤ → Rq J

/-- Length of an edge. -/
def ln {J : Type} {H : ℕ} (i j : J) (σ τ : Option Bool) (ω : J → Fin H) : ℕ := (vl H σ (ω i) - vl H τ (ω j)).natAbs

/-- Distance to a fixed label. -/
def fxl {J : Type} {H : ℕ} (i : J) (σ : Option Bool) (c : ℤ) (ω : J → Fin H) : ℕ := (vl H σ (ω i) - c).natAbs

/-- Slot of a request: `(c, x)` for a label, `(3, d)` for a length. -/
def Rq.slot {J : Type} {H : ℕ} : Rq J → (J → Fin H) → Option (Fin 4 × Fin H)
  | .no, _ => none
  | .lab c i, ω => some (c.castSucc, ω i)
  | .len i j σ τ, ω => if h : ln i j σ τ ω < H then some (3, ⟨ln i j σ τ ω, h⟩) else none
  | .fix i σ c, ω => if h : fxl i σ c ω < H then some (3, ⟨fxl i σ c ω, h⟩) else none

/-- Bad outcomes: some length is `0` or at least `H`. -/
def Rq.bad {J : Type} {H : ℕ} : Rq J → (J → Fin H) → Prop
  | .len i j σ τ, ω => ln i j σ τ ω = 0 ∨ H ≤ ln i j σ τ ω
  | .fix i σ c, ω => fxl i σ c ω = 0 ∨ H ≤ fxl i σ c ω
  | _, _ => False

/-- The label of a variable and its distance to a fixed label. -/
def Rq.Tie {J : Type} : Rq J → Rq J → Prop
  | .lab _ i, .fix j _ _ => i = j
  | .fix j _ _, .lab _ i => i = j
  | _, _ => False

theorem Rq.Tie.fix {J : Type} {r r' : Rq J} (h : r.Tie r') : (∃ k i σ c, r = .lab k i ∧ r' = .fix i σ c) ∨ ∃ k i σ c, r = .fix i σ c ∧ r' = .lab k i := by
  cases r <;> cases r' <;> first | exact h.elim | skip
  · cases (show _ = _ from h); exact .inl ⟨_, _, _, _, rfl, rfl⟩
  · cases (show _ = _ from h); exact .inr ⟨_, _, _, _, rfl, rfl⟩

/-- The requests of a row are independent: no variable is asked for twice (also not for two fixed labels), no edge joins a variable to itself, no two edges join the same two variables. -/
structure Rq.Indep {J : Type} {Req : Type} (f : Req → Rq J) : Prop where
  lab : ∀ q q' c c' i, f q = .lab c i → f q' = .lab c' i → q = q'
  ne : ∀ q i j σ τ, f q = .len i j σ τ → i ≠ j
  len : ∀ q q' i j σ τ i' j' σ' τ', q ≠ q' → f q = .len i j σ τ → f q' = .len i' j' σ' τ' → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))
  fix : ∀ q q' i σ c σ' c', f q = .fix i σ c → f q' = .fix i σ' c' → q = q'

/-- Resampling one variable. -/
theorem pr_fiber {I A : Type} [Fintype I] [Fintype A] (P : I → Law A) (i : I) {s : ℝ} (hs : ∀ a, (P i).mass a ≤ s) {Q R : (I → A) → Prop} {m : ℕ}
    (hQ : ∀ ω a, Q (Function.update ω i a) ↔ Q ω) (hR : ∀ ω, (univ.filter fun a => R (Function.update ω i a)).card ≤ m) :
    pr (product P) (fun ω => Q ω ∧ R ω) ≤ m * s * pr (product P) Q := by
  have hs0 : 0 ≤ s := by
    by_cases hA : Nonempty A
    · obtain ⟨a⟩ := hA
      exact ((P i).pos a).trans (hs a)
    · haveI := not_nonempty_iff.1 hA
      have htot := (P i).total
      simp at htot
  have hinner (ω : I → A) :
      mean (P i) (fun a => ch (Q (Function.update ω i a) ∧ R (Function.update ω i a))) ≤
        ((m : ℝ) * s) * ch (Q ω) := by
    have heq : (fun a => ch (Q (Function.update ω i a) ∧ R (Function.update ω i a))) =
        fun a => ch (Q ω) * ch (R (Function.update ω i a)) :=
      funext fun a => by rw [← ch_and, hQ ω a]
    rw [heq, RandomTree.Colour.mul]
    calc
      ch (Q ω) * mean (P i) (fun a => ch (R (Function.update ω i a)))
          = ch (Q ω) * ∑ a, (P i).mass a * ch (R (Function.update ω i a)) := rfl
      _ ≤ ch (Q ω) * ∑ a, s * ch (R (Function.update ω i a)) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hs a) (ch_nn _)) (ch_nn _)
      _ = ch (Q ω) * (s * ∑ a, if R (Function.update ω i a) then (1 : ℝ) else 0) := by
          rw [← mul_sum]
          rfl
      _ = ch (Q ω) * (s * ((univ.filter fun a => R (Function.update ω i a)).card : ℝ)) := by
          rw [sum_boole]
      _ ≤ ch (Q ω) * (s * (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hs0) (ch_nn _)
          convert (Nat.cast_le (α := ℝ)).2 (hR ω)
      _ = ((m : ℝ) * s) * ch (Q ω) := by ring
  unfold pr
  rw [← RandomTree.Colour.resample P i (fun ω => ch (Q ω ∧ R ω))]
  exact (RandomTree.Colour.mono (product P) hinner).trans
    (RandomTree.Colour.mul (product P) (fun ω => ch (Q ω)) ((m : ℝ) * s)).le

private lemma pr_fiber_fin {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} (P : J → Law (Fin H)) (i : J) {s : ℝ}
    (hs : ∀ a, (P i).mass a ≤ s) {Q R : (J → Fin H) → Prop} {m : ℕ}
    (hQ : ∀ ω a, Q (Function.update ω i a) ↔ Q ω)
    (hR : ∀ ω, (univ.filter fun a => R (Function.update ω i a)).card ≤ m) :
    pr (product P) (fun ω => Q ω ∧ R ω) ≤ m * s * pr (product P) Q := by
  convert pr_fiber P i hs (Q := Q) (R := R) (m := m) (fun ω a => by convert hQ ω a) (fun ω => by convert hR ω)

/-- From products to spread laws. -/
theorem Spread.pr_le {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {c s : ℝ} {p : Law (J → Fin H)} (hp : Spread c s p) {Q : (J → Fin H) → Prop} {t : ℝ}
    (h : ∀ P : J → Law (Fin H), (∀ i x, (P i).mass x ≤ s) → pr (product P) Q ≤ t) : pr p Q ≤ c * t := by
  obtain ⟨c0, A, _, w, P, hP, hmass⟩ := hp
  calc
    pr p Q = ∑ ω, p.mass ω * ch (Q ω) := rfl
    _ ≤ ∑ ω, (c * mean w fun a => (product (P a)).mass ω) * ch (Q ω) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (hmass ω) (ch_nn _)
    _ = c * ∑ ω, (mean w fun a => (product (P a)).mass ω) * ch (Q ω) := by
        rw [mul_sum]
        exact sum_congr rfl fun ω _ => mul_assoc _ _ _
    _ = c * ∑ ω, ∑ a, w.mass a * ((product (P a)).mass ω * ch (Q ω)) := by
        congr 1
        refine sum_congr rfl fun ω _ => ?_
        unfold mean
        rw [sum_mul]
        exact sum_congr rfl fun a _ => mul_assoc _ _ _
    _ = c * ∑ a, w.mass a * ∑ ω, (product (P a)).mass ω * ch (Q ω) := by
        rw [sum_comm]
        congr 1
        exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
    _ = c * mean w fun a => pr (product (P a)) Q := rfl
    _ ≤ c * mean w fun _ => t :=
        mul_le_mul_of_nonneg_left (RandomTree.Colour.mono w fun a => h (P a) (hP a)) c0
    _ = c * t := by rw [RandomTree.Colour.constant]

private lemma vl_inj (H : ℕ) (σ : Option Bool) {x y : ℕ} (h : vl H σ x = vl H σ y) : x = y := by
  cases σ with
  | none => simp only [vl] at h; omega
  | some b => cases b <;> simp only [vl] at h <;> omega

/-- The distance to a fixed value determines a label up to two values. -/
theorem vl_fiber {H : ℕ} (σ : Option Bool) (c : ℤ) (d : ℕ) : (univ.filter fun a : Fin H => (vl H σ a - c).natAbs = d).card ≤ 2 := by
  have hsub : (univ.filter fun a : Fin H => (vl H σ a - c).natAbs = d) ⊆
      (univ.filter fun a => vl H σ a = c + d) ∪ (univ.filter fun a => vl H σ a = c - d) := by
    intro a ha
    have h := (mem_filter.1 ha).2
    rw [mem_union, mem_filter, mem_filter]
    by_cases hle : c ≤ vl H σ a
    · exact Or.inl ⟨mem_univ _, by omega⟩
    · exact Or.inr ⟨mem_univ _, by omega⟩
  have h1 (e : ℤ) : (univ.filter fun a : Fin H => vl H σ a = e).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    exact Fin.ext (vl_inj H σ (ha.2.trans hb.2.symm))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (h1 _) (h1 _)))

/-- For a fixed second end, a length determines the first label up to two values. -/
theorem ln_fiber {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {i j : J} (hij : i ≠ j) (σ τ : Option Bool) (ω : J → Fin H) (d : ℕ) :
    (univ.filter fun a => ln i j σ τ (Function.update ω i a) = d).card ≤ 2 := by
  refine (card_le_card fun a ha => ?_).trans (vl_fiber σ (vl H τ (ω j)) d)
  have h := (mem_filter.1 ha).2
  unfold ln at h
  rw [Function.update_self, Function.update_of_ne hij.symm] at h
  exact mem_filter.2 ⟨mem_univ _, h⟩

theorem fl_fiber {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} (i : J) (σ : Option Bool) (c : ℤ) (ω : J → Fin H) (d : ℕ) :
    (univ.filter fun a => fxl i σ c (Function.update ω i a) = d).card ≤ 2 := by
  refine (card_le_card fun a ha => ?_).trans (vl_fiber σ c d)
  have h := (mem_filter.1 ha).2
  unfold fxl at h
  rw [Function.update_self] at h
  exact mem_filter.2 ⟨mem_univ _, h⟩

theorem ln_comm {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} (i j : J) (σ τ : Option Bool) (ω : J → Fin H) : ln i j σ τ ω = ln j i τ σ ω := by
  unfold ln
  by_cases h : vl H σ (ω i) ≤ vl H τ (ω j) <;> omega

private lemma vl_bounds {H : ℕ} (σ : Option Bool) (x : Fin H) :
    0 ≤ vl H σ x ∧ vl H σ x ≤ H := by
  have hx : (x : ℕ) < H := x.isLt
  cases σ with
  | none => simp only [vl]; omega
  | some b => cases b <;> simp only [vl] <;> omega

private lemma ln_le {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} (i j : J) (σ τ : Option Bool) (ω : J → Fin H) :
    ln i j σ τ ω ≤ H := by
  have h1 := vl_bounds σ (ω i)
  have h2 := vl_bounds τ (ω j)
  unfold ln
  omega

private noncomputable def Rq.uses {J : Type} [DecidableEq J] : Rq J → Finset (J)
  | .no => ∅
  | .lab _ i => {i}
  | .len i j _ _ => {i, j}
  | .fix i _ _ => {i}

private def Rq.Valid {J : Type} : Rq J → Prop
  | .len i j _ _ => i ≠ j
  | _ => True

private lemma len_of_slot {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {i j : J} {σ τ : Option Bool} {ω : J → Fin H}
    {x : Fin 4 × Fin H} (h : (Rq.len i j σ τ).slot ω = some x) :
    ln i j σ τ ω = x.2.val := by
  have h' : (if h : ln i j σ τ ω < H then some ((3 : Fin 4), (⟨ln i j σ τ ω, h⟩ : Fin H)) else none) = some x := h
  by_cases hlt : ln i j σ τ ω < H
  · rw [dif_pos hlt] at h'
    exact congrArg (fun p : Fin 4 × Fin H => p.2.val) (Option.some.inj h')
  · rw [dif_neg hlt] at h'
    cases h'

private lemma fix_of_slot {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {i : J} {σ : Option Bool} {c : ℤ} {ω : J → Fin H}
    {x : Fin 4 × Fin H} (h : (Rq.fix i σ c).slot ω = some x) : fxl i σ c ω = x.2.val := by
  have h' : (if h : fxl i σ c ω < H then some ((3 : Fin 4), (⟨fxl i σ c ω, h⟩ : Fin H)) else none) = some x := h
  by_cases hlt : fxl i σ c ω < H
  · rw [dif_pos hlt] at h'
    exact congrArg (fun p : Fin 4 × Fin H => p.2.val) (Option.some.inj h')
  · rw [dif_neg hlt] at h'
    cases h'

private lemma slot_update_of_not_mem {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {r : Rq J} {i : J} (hi : i ∉ r.uses)
    (ω : J → Fin H) (a : Fin H) :
    r.slot (Function.update ω i a) = r.slot ω := by
  cases r with
  | no => rfl
  | lab c j =>
    have hji : j ≠ i := fun h => hi (by unfold Rq.uses; rw [h]; exact mem_singleton_self _)
    simp only [Rq.slot, Function.update_of_ne hji]
  | len j k σ τ =>
    have hj : j ≠ i := fun h => hi (by unfold Rq.uses; rw [h]; exact mem_insert_self _ _)
    have hk : k ≠ i := fun h =>
      hi (by unfold Rq.uses; rw [h]; exact mem_insert_of_mem (mem_singleton_self _))
    have hln : ln j k σ τ (Function.update ω i a) = ln j k σ τ ω := by
      unfold ln
      rw [Function.update_of_ne hj, Function.update_of_ne hk]
    exact congrArg (fun d : ℕ => if h : d < H then some ((3 : Fin 4), (⟨d, h⟩ : Fin H)) else none) hln
  | fix j σ c =>
    have hj : j ≠ i := fun h => hi (by unfold Rq.uses; rw [h]; exact mem_singleton_self _)
    have hln : fxl j σ c (Function.update ω i a) = fxl j σ c ω := by
      unfold fxl
      rw [Function.update_of_ne hj]
    exact congrArg (fun d : ℕ => if h : d < H then some ((3 : Fin 4), (⟨d, h⟩ : Fin H)) else none) hln

private lemma slot_fiber {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {r : Rq J} (hr : r.Valid)
    {i : J} (hi : i ∈ r.uses) (ω : J → Fin H) (x : Fin 4 × Fin H) :
    (univ.filter fun a => r.slot (Function.update ω i a) = some x).card ≤ 2 := by
  cases r with
  | no =>
    unfold Rq.uses at hi
    exact absurd hi (not_mem_empty _)
  | lab c j =>
    have h1 : (univ.filter fun a => (Rq.lab c j).slot (Function.update ω i a) = some x).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      unfold Rq.uses at hi
      have hij : i = j := mem_singleton.1 hi
      subst hij
      have ha' := (mem_filter.1 ha).2
      have hb' := (mem_filter.1 hb).2
      simp only [Rq.slot, Function.update_self] at ha' hb'
      exact congrArg Prod.snd ((Option.some.inj ha').trans (Option.some.inj hb').symm)
    exact h1.trans (by norm_num)
  | len a b σ τ =>
    have hab : a ≠ b := hr
    unfold Rq.uses at hi
    rcases mem_insert.1 hi with rfl | hi'
    · refine (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, ?_⟩).trans
        (ln_fiber hab σ τ ω x.2.val)
      exact len_of_slot (mem_filter.1 hv).2
    · have hib : i = b := mem_singleton.1 hi'
      subst hib
      refine (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, ?_⟩).trans
        (ln_fiber hab.symm τ σ ω x.2.val)
      exact (ln_comm i a τ σ (Function.update ω i v)).trans (len_of_slot (mem_filter.1 hv).2)
  | fix j σ c =>
    unfold Rq.uses at hi
    have hij : i = j := mem_singleton.1 hi
    subst hij
    exact (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, fix_of_slot (mem_filter.1 hv).2⟩).trans (fl_fiber i σ c ω x.2.val)

private lemma pr_slot_le {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {s : ℝ} (hs : 0 ≤ s) (P : J → Law (Fin H))
    (hP : ∀ i x, (P i).mass x ≤ s) {r : Rq J} (hr : r.Valid) (x : Fin 4 × Fin H) :
    pr (product P) (fun ω => r.slot ω = some x) ≤ 2 * s := by
  by_cases hne : r = .no
  · subst hne
    have h0 : pr (product P) (fun ω => (Rq.no : Rq J).slot ω = some x) = 0 := by
      unfold pr
      rw [show (fun ω : J → Fin H => ch ((Rq.no : Rq J).slot ω = some x)) = fun _ => (0 : ℝ) from
        funext fun ω => ch_not fun h => by unfold Rq.slot at h; cases h]
      exact RandomTree.Colour.constant _ _
    rw [h0]
    linarith
  · have hex : ∃ i, i ∈ r.uses := by
      cases r with
      | no => exact absurd rfl hne
      | lab c i => exact ⟨i, mem_singleton_self _⟩
      | len a b σ τ => exact ⟨a, mem_insert_self _ _⟩
      | fix i _ _ => exact ⟨i, mem_singleton_self _⟩
    obtain ⟨i, hi⟩ := hex
    have h := pr_fiber_fin P i (hP i) (Q := fun _ => True) (R := fun ω => r.slot ω = some x)
      (m := 2) (fun _ _ => Iff.rfl) (fun ω => by convert slot_fiber hr hi ω x)
    have htrue : pr (product P) (fun _ => True) = 1 := by
      unfold pr
      rw [show (fun _ : J → Fin H => ch True) = fun _ => (1 : ℝ) from
        funext fun _ => ch_of trivial]
      exact RandomTree.Colour.constant _ _
    rw [htrue, mul_one] at h
    exact (pr_mono fun ω hω => ⟨trivial, hω⟩).trans (h.trans_eq (by push_cast; rfl))

private lemma pr_pair_of_var {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {s : ℝ} (hs : 0 ≤ s) (P : J → Law (Fin H))
    (hP : ∀ i x, (P i).mass x ≤ s) {r₁ r₂ : Rq J} (hr₁ : r₁.Valid) (hr₂ : r₂.Valid)
    {i : J} (hi₁ : i ∈ r₁.uses) (hi₂ : i ∉ r₂.uses) (x y : Fin 4 × Fin H) :
    pr (product P) (fun ω => r₁.slot ω = some x ∧ r₂.slot ω = some y) ≤ 4 * s^2 := by
  have hQ : ∀ ω a, (r₂.slot (Function.update ω i a) = some y) ↔ (r₂.slot ω = some y) :=
    fun ω a => by rw [slot_update_of_not_mem hi₂ ω a]
  have h := pr_fiber_fin P i (hP i) (Q := fun ω => r₂.slot ω = some y)
    (R := fun ω => r₁.slot ω = some x) (m := 2) hQ (fun ω => by convert slot_fiber hr₁ hi₁ ω x)
  have h1 : pr (product P) (fun ω => r₁.slot ω = some x ∧ r₂.slot ω = some y) ≤
      ((2 : ℕ) : ℝ) * s * pr (product P) (fun ω => r₂.slot ω = some y) :=
    (pr_mono fun ω hω => ⟨hω.2, hω.1⟩).trans h
  have h2 : pr (product P) (fun ω => r₂.slot ω = some y) ≤ 2 * s :=
    pr_slot_le hs P hP hr₂ y
  have h3 : ((2 : ℕ) : ℝ) * s * pr (product P) (fun ω => r₂.slot ω = some y) ≤
      ((2 : ℕ) : ℝ) * s * (2 * s) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  refine h1.trans (h3.trans_eq ?_)
  push_cast
  ring

private lemma pr_no_left {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {s : ℝ} (P : J → Law (Fin H))
    (r : Rq J) (x y : Fin 4 × Fin H) :
    pr (product P) (fun ω => (Rq.no : Rq J).slot ω = some x ∧ r.slot ω = some y) ≤ 4 * s^2 := by
  have h0 : pr (product P) (fun ω => (Rq.no : Rq J).slot ω = some x ∧ r.slot ω = some y) = 0 := by
    unfold pr
    rw [show (fun ω : J → Fin H => ch ((Rq.no : Rq J).slot ω = some x ∧ r.slot ω = some y)) =
        fun _ => (0 : ℝ) from funext fun ω => ch_not fun h => by
          have h1 := h.1
          unfold Rq.slot at h1
          cases h1]
    exact RandomTree.Colour.constant _ _
  rw [h0]
  positivity

private lemma pr_len_one {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {s : ℝ} (hs : 0 ≤ s) (P : J → Law (Fin H))
    (hP : ∀ i x, (P i).mass x ≤ s) {a b : J} (hab : a ≠ b) (σ τ : Option Bool)
    {r : Rq J} (hr : r.Valid) (i' : J) (hi : r.uses = {i'}) (x y : Fin 4 × Fin H) :
    pr (product P) (fun ω => (Rq.len a b σ τ).slot ω = some x ∧ r.slot ω = some y) ≤ 4 * s^2 := by
  by_cases hne : a = i'
  · have hb1 : b ∈ (Rq.len a b σ τ).uses := by
      unfold Rq.uses; exact mem_insert_of_mem (mem_singleton_self _)
    have hb2 : b ∉ r.uses := by
      rw [hi]; intro h; exact hab (hne.trans (mem_singleton.1 h).symm)
    exact pr_pair_of_var hs P hP (r₁ := .len a b σ τ) hab hr hb1 hb2 x y
  · have ha1 : a ∈ (Rq.len a b σ τ).uses := by
      unfold Rq.uses; exact mem_insert_self _ _
    have ha2 : a ∉ r.uses := by
      rw [hi]; intro h; exact hne (mem_singleton.1 h)
    exact pr_pair_of_var hs P hP (r₁ := .len a b σ τ) hab hr ha1 ha2 x y

private lemma pr_one_one {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {s : ℝ} (hs : 0 ≤ s) (P : J → Law (Fin H))
    (hP : ∀ i x, (P i).mass x ≤ s) {r r' : Rq J} (hr : r.Valid) (hr' : r'.Valid) {i i' : J} (hi : r.uses = {i}) (hi' : r'.uses = {i'}) (hne : i ≠ i') (x y : Fin 4 × Fin H) :
    pr (product P) (fun ω => r.slot ω = some x ∧ r'.slot ω = some y) ≤ 4 * s^2 :=
  pr_pair_of_var hs P hP hr hr' (i := i) (by rw [hi]; exact mem_singleton_self _) (by rw [hi']; exact fun h => hne (mem_singleton.1 h)) x y

variable {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {c s : ℝ} {p : Law (J → Fin H)} {Req : Type} {f : Req → Rq J}

/-- Bad outcomes are rare. -/
theorem Spread.bad (hs : 0 ≤ s) (hp : Spread c s p) (hf : Rq.Indep f) (q : Req) (hn : ∀ i σ e, f q ≠ .fix i σ e) : pr p (f q).bad ≤ c * (4 * s) := by
  refine (hp.pr_le (t := 4 * s) fun P hP => ?_).trans_eq (by ring)
  cases hfq : f q with
  | no =>
    have h0 : pr (product P) (Rq.bad .no) = 0 := by
      unfold pr
      rw [show (fun ω : J → Fin H => ch (Rq.bad .no ω)) = fun _ => (0 : ℝ) from
        funext fun _ => ch_not not_false]
      exact RandomTree.Colour.constant _ _
    rw [h0]
    linarith
  | lab c i =>
    have h0 : pr (product P) (Rq.bad (.lab c i)) = 0 := by
      unfold pr
      rw [show (fun ω : J → Fin H => ch (Rq.bad (.lab c i) ω)) = fun _ => (0 : ℝ) from
        funext fun _ => ch_not not_false]
      exact RandomTree.Colour.constant _ _
    rw [h0]
    linarith
  | len i j σ τ =>
    have hij : i ≠ j := hf.ne q i j σ τ hfq
    have hd (d : ℕ) : pr (product P) (fun ω => ln i j σ τ ω = d) ≤ 2 * s := by
      have h := pr_fiber_fin P i (hP i) (Q := fun _ => True) (R := fun ω => ln i j σ τ ω = d)
        (m := 2) (fun _ _ => Iff.rfl) (fun ω => by convert ln_fiber hij σ τ ω d)
      have htrue : pr (product P) (fun _ => True) = 1 := by
        unfold pr
        rw [show (fun _ : J → Fin H => ch True) = fun _ => (1 : ℝ) from
          funext fun _ => ch_of trivial]
        exact RandomTree.Colour.constant _ _
      rw [htrue, mul_one] at h
      exact (pr_mono fun ω hω => ⟨trivial, hω⟩).trans (h.trans_eq (by push_cast; rfl))
    have hsplit : pr (product P) (Rq.bad (.len i j σ τ)) ≤
        pr (product P) (fun ω => ln i j σ τ ω = 0) +
          pr (product P) (fun ω => ln i j σ τ ω = H) := by
      refine (pr_mono fun ω hω => ?_).trans
        ((pr_ex (univ : Finset Bool) (fun b ω => cond b (ln i j σ τ ω = 0) (ln i j σ τ ω = H))).trans
          (le_of_eq (Fintype.sum_bool _)))
      unfold Rq.bad at hω
      rcases hω with h0 | hH
      · exact ⟨true, mem_univ _, h0⟩
      · exact ⟨false, mem_univ _, le_antisymm (ln_le i j σ τ ω) hH⟩
    linarith [hsplit, hd 0, hd H]
  | fix i σ e => exact absurd hfq (hn i σ e)

/-- A given distance to a fixed label is rare. -/
theorem Spread.fl_eq (hp : Spread c s p) (i : J) (σ : Option Bool) (e : ℤ) (d : ℕ) : pr p (fun ω => fxl i σ e ω = d) ≤ c * (2 * s) := by
  refine hp.pr_le (t := 2 * s) fun P hP => ?_
  have h := pr_fiber_fin P i (hP i) (Q := fun _ => True) (R := fun ω => fxl i σ e ω = d)
    (m := 2) (fun _ _ => Iff.rfl) (fun ω => by convert fl_fiber i σ e ω d)
  have htrue : pr (product P) (fun _ => True) = 1 := by
    unfold pr
    rw [show (fun _ : J → Fin H => ch True) = fun _ => (1 : ℝ) from
      funext fun _ => ch_of trivial]
    exact RandomTree.Colour.constant _ _
  rw [htrue, mul_one] at h
  exact (pr_mono fun ω hω => ⟨trivial, hω⟩).trans (h.trans_eq (by push_cast; rfl))

/-- One request. -/
theorem Spread.one (hs : 0 ≤ s) (hp : Spread c s p) (hf : Rq.Indep f) (q : Req) (x : Fin 4 × Fin H) : pr p (fun ω => (f q).slot ω = some x) ≤ c * (2 * s) := by
  refine hp.pr_le (t := 2 * s) fun P hP => ?_
  have hval : (f q).Valid := by
    cases hfq : f q with
    | no => trivial
    | lab c i => trivial
    | len a b σ τ => exact hf.ne q a b σ τ hfq
    | fix i σ e => trivial
  exact pr_slot_le hs P hP hval x

/-- Two requests that are not tied. -/
theorem Spread.two (hs : 0 ≤ s) (hp : Spread c s p) (hf : Rq.Indep f) {q q' : Req} (hq : q ≠ q') (ht : ¬ (f q).Tie (f q')) (x y : Fin 4 × Fin H) :
    pr p (fun ω => (f q).slot ω = some x ∧ (f q').slot ω = some y) ≤ c * (4 * s^2) := by
  refine hp.pr_le (t := 4 * s^2) fun P hP => ?_
  have sw {r r' : Rq J} {x y : Fin 4 × Fin H} (h : pr (product P) (fun ω => r'.slot ω = some y ∧ r.slot ω = some x) ≤ 4 * s^2) :
      pr (product P) (fun ω => r.slot ω = some x ∧ r'.slot ω = some y) ≤ 4 * s^2 := (pr_mono fun ω h => ⟨h.2, h.1⟩).trans h
  cases hq1 : f q with
  | no => exact pr_no_left P (f q') x y
  | lab c i =>
    cases hq2 : f q' with
    | no => exact sw (pr_no_left P (Rq.lab c i) y x)
    | lab c' i' => exact pr_one_one hs P hP (by exact True.intro) (by exact True.intro) (by rfl) (by rfl) (fun h => hq (hf.lab q q' c c' i hq1 (by rw [hq2, h]))) x y
    | len i' j' σ' τ' => exact sw (pr_len_one hs P hP (hf.ne q' i' j' σ' τ' hq2) σ' τ' (by exact True.intro) i (by rfl) y x)
    | fix i' σ' c' => rw [hq1, hq2] at ht; exact pr_one_one hs P hP (by exact True.intro) (by exact True.intro) (by rfl) (by rfl) ht x y
  | fix i σ c =>
    cases hq2 : f q' with
    | no => exact sw (pr_no_left P (Rq.fix i σ c) y x)
    | lab c' i' => rw [hq1, hq2] at ht; exact pr_one_one hs P hP (by exact True.intro) (by exact True.intro) (by rfl) (by rfl) (fun h => ht h.symm) x y
    | len i' j' σ' τ' => exact sw (pr_len_one hs P hP (hf.ne q' i' j' σ' τ' hq2) σ' τ' (by exact True.intro) i (by rfl) y x)
    | fix i' σ' c' => exact pr_one_one hs P hP (by exact True.intro) (by exact True.intro) (by rfl) (by rfl) (fun h => hq (hf.fix q q' i σ c σ' c' hq1 (by rw [hq2, h]))) x y
  | len i j σ τ =>
    cases hq2 : f q' with
    | no => exact sw (pr_no_left P (Rq.len i j σ τ) y x)
    | lab c' i' => exact pr_len_one hs P hP (hf.ne q i j σ τ hq1) σ τ (by exact True.intro) i' (by rfl) x y
    | fix i' σ' c' => exact pr_len_one hs P hP (hf.ne q i j σ τ hq1) σ τ (by exact True.intro) i' (by rfl) x y
    | len i' j' σ' τ' =>
      have hij : i ≠ j := hf.ne q i j σ τ hq1
      have hij' : i' ≠ j' := hf.ne q' i' j' σ' τ' hq2
      have hlen := hf.len q q' i j σ τ i' j' σ' τ' hq hq1 hq2
      by_cases hi : i ∈ (Rq.len i' j' σ' τ').uses
      · have hj1 : j ∈ (Rq.len i j σ τ).uses := by
          unfold Rq.uses; exact mem_insert_of_mem (mem_singleton_self _)
        have hj2 : j ∉ (Rq.len i' j' σ' τ').uses := by
          unfold Rq.uses at hi ⊢
          intro hj
          rw [mem_insert, mem_singleton] at hi hj
          rcases hi with hi_eq | hi_eq <;> rcases hj with hj_eq | hj_eq
          · exact hij (hi_eq.trans hj_eq.symm)
          · exact hlen (Or.inl ⟨hi_eq, hj_eq⟩)
          · exact hlen (Or.inr ⟨hi_eq, hj_eq⟩)
          · exact hij (hi_eq.trans hj_eq.symm)
        exact pr_pair_of_var hs P hP (r₁ := .len i j σ τ) (r₂ := .len i' j' σ' τ') hij hij' hj1 hj2 x y
      · have hi1 : i ∈ (Rq.len i j σ τ).uses := by
          unfold Rq.uses; exact mem_insert_self _ _
        exact pr_pair_of_var hs P hP (r₁ := .len i j σ τ) (r₂ := .len i' j' σ' τ') hij hij' hi1 hi x y

end LargeTrees.LongChains
