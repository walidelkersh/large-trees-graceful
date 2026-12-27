import LargeTrees.Rows.Choose
import LargeTrees.Rows.Draw

/-!
# Colours and tokens

Every integer gets a colour: `A₀`, `P₀` or ordinary for the label, `D₀` or not for the length. For
boundedly many large hubs with labels `a j`, a contact at label `x` uses the label `x` together with
the length `x - a j`; such pairs are single tokens, available only in blocks of random type `j`.
All availabilities have prescribed probabilities (`mean_av`), depend on one block (`av_dep`), and
different available tokens own disjoint objects (`own_disj`).
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function RandomTree.Colour LargeTrees.Rows
open scoped Classical

section laws
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]

/-- Independent pair. -/
def both (p : Law A) (q : Law B) : Law (A × B) where
  mass z := p.mass z.1 * q.mass z.2
  pos z := mul_nonneg (p.pos _) (q.pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, q.total, mul_one, p.total]

theorem both_mul (p : Law A) (q : Law B) (f : A → ℝ) (g : B → ℝ) :
    mean (both p q) (fun z => f z.1 * g z.2) = mean p f * mean q g := by
  unfold mean
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by simp only [both]; ring

theorem both_fst (p : Law A) (q : Law B) (f : A → ℝ) : mean (both p q) (fun z => f z.1) = mean p f := by
  have h := both_mul p q f fun _ => 1
  simpa only [mul_one, constant] using h

theorem both_snd (p : Law A) (q : Law B) (g : B → ℝ) : mean (both p q) (fun z => g z.2) = mean q g := by
  have h := both_mul p q (fun _ => 1) g
  simpa only [one_mul, constant] using h

theorem mean_at (P : I → Law A) (i : I) (f : A → ℝ) :
    mean (product P) (fun y => f (y i)) = mean (P i) f := by
  rw [← RandomTree.Colour.resample P i]
  simp only [update_self]
  exact constant _ _

omit [Fintype A] [Fintype I] [DecidableEq I] in
theorem dep_at (i : I) (f : A → ℝ) : Depends {i} (fun y : I → A => f (y i)) := fun x y h => by
  show f (x i) = f (y i)
  rw [h i (mem_singleton_self i)]

end laws

abbrev Hue := Fin 3 × Bool

/-- Label colours `A₀` (0), `P₀` (1), ordinary (2), and membership in `D₀`; `A₀` and `D₀` are
disjoint. -/
def hue (q p : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1/4) (hp : 0 ≤ p) (hp1 : p ≤ 1/4) : Law Hue where
  mass z := if z.1 = 0 then (if z.2 then 0 else q) else
    (if z.1 = 1 then q else 1-2*q) * (if z.2 then p/(1-q) else 1 - p/(1-q))
  pos z := by
    have h1 : 0 < 1-q := by linarith only [hq1]
    have h2 : 0 ≤ p/(1-q) := div_nonneg hp h1.le
    have h3 : p/(1-q) ≤ 1 := (div_le_one h1).2 (by linarith only [hp1, hq1])
    split
    · split
      exacts [le_rfl, hq]
    · refine mul_nonneg ?_ ?_
      · split <;> linarith only [hq, hq1]
      · split <;> linarith only [h2, h3]
  total := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, if_true, if_false,
      Bool.false_eq_true, eq_false (by decide : (1:Fin 3) ≠ 0), eq_false (by decide : (2:Fin 3) ≠ 0),
      eq_false (by decide : (2:Fin 3) ≠ 1)]
    ring

/-- Type of a block. -/
def ty {H : ℕ} (β : Fin H → ℝ) (h0 : ∀ j, 0 ≤ β j) (h1 : ∑ j, β j ≤ 1) : Law (Option (Fin H)) where
  mass z := z.elim (1 - ∑ j, β j) β
  pos z := by cases z with
    | none => exact sub_nonneg.2 h1
    | some j => exact h0 j
  total := by rw [Fintype.sum_option]; simp

/-- Parameters of the colouring; β j b is the probability of type j for the block . -/
structure Colours (m H : ℕ) where
  B : ℕ
  a : Fin H → ℕ
  q : ℝ
  θ : ℝ
  pd : ℕ → ℝ
  β : Fin H → ℕ → ℝ
  t : Fin H → ℕ → ℝ
  dep : Bool
  B0 : 0 < B
  q0 : 0 < q
  q1 : q ≤ 1/4
  th0 : 0 < θ
  thq : θ ≤ q
  pd0 : ∀ d, 0 ≤ pd d
  pd1 : ∀ d, pd d ≤ 1/4
  bnn : ∀ j b, 0 ≤ β j b
  bsum : ∀ b, ∑ j, β j b ≤ 1
  t0 : ∀ j x, θ ≤ t j x
  t1 : ∀ j x, t j x ≤ β j (x/B) * ((1-2*q)*(1-q-pd (x - a j)))

abbrev Col (H : ℕ) := Hue × (Option (Fin H) × (Fin H → Bool))

/-- Tokens: labels of distinguished parents, ordinary labels, lengths, hub pairs, pieces. -/
inductive Tok (m H : ℕ) (ι : Type)
  | A (x : Fin (m+1))
  | O (x : Fin (m+1))
  | D (x : Fin (m+1))
  | Q (j : Fin H) (x : Fin (m+1))
  | I (i : ι)
  deriving DecidableEq, Fintype

namespace Colours
variable {m H : ℕ} (C : Colours m H) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- First integer of the block of `x`. -/
def st (x : Fin (m+1)) : Fin (m+1) :=
  ⟨C.B*(x.val/C.B), (Nat.mul_div_le _ _).trans_lt x.isLt⟩

def low (j : Fin H) (x : Fin (m+1)) : Fin (m+1) := ⟨x.val - C.a j, (Nat.sub_le _ _).trans_lt x.isLt⟩

def elig (j : Fin H) (x : Fin (m+1)) : Prop := C.a j < x.val % C.B

/-- Probability of the thinning coin. -/
def co (j : Fin H) (x : Fin (m+1)) : ℝ :=
  C.t j x / (C.β j (x.val/C.B) * ((1-2*C.q)*((1-C.q-C.pd (x.val - C.a j))/(if C.a j = 0 then 1-C.q else 1))))

theorem co_pos (j : Fin H) (x : Fin (m+1)) : 0 < C.β j (x.val/C.B) * ((1-2*C.q)*
    ((1-C.q-C.pd (x.val - C.a j))/(if C.a j = 0 then 1-C.q else 1))) ∧ C.t j x ≤ C.β j (x.val/C.B) * ((1-2*C.q)*
    ((1-C.q-C.pd (x.val - C.a j))/(if C.a j = 0 then 1-C.q else 1))) := by
  have h1 := C.th0.trans_le (C.t0 j x)
  have h2 := C.t1 j x
  have h3 := C.q0
  have h4 := C.q1
  have h5 := C.pd1 (x.val - C.a j)
  have h6 : 0 < C.β j (x.val/C.B) := by
    rcases (C.bnn j _).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h2; linarith only [h1, h2]
  have h7 : 0 < 1-C.q-C.pd (x.val - C.a j) := by linarith only [h4, h5]
  have h8 : 0 < 1-2*C.q := by linarith only [h4]
  have h9 : 0 < 1-C.q := by linarith only [h4]
  split
  · refine ⟨by positivity, h2.trans ?_⟩
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h8.le) h6.le
    rw [le_div_iff₀ h9]
    nlinarith only [mul_pos h7 h3]
  · rw [div_one]
    exact ⟨by positivity, h2⟩

theorem co_nn (j : Fin H) (x : Fin (m+1)) : 0 ≤ C.co j x :=
  div_nonneg (C.th0.le.trans (C.t0 j x)) (C.co_pos j x).1.le

theorem co_le (j : Fin H) (x : Fin (m+1)) : C.co j x ≤ 1 :=
  (div_le_one (C.co_pos j x).1).2 (C.co_pos j x).2

/-- Label rate and length rate; integer 0 is never coloured. -/
def qq (x : Fin (m+1)) : ℝ := if x.val = 0 then 0 else C.q
def pp (x : Fin (m+1)) : ℝ := if x.val = 0 then 0 else C.pd x

theorem qq_nn (x : Fin (m+1)) : 0 ≤ C.qq x := by unfold qq; split; exacts [le_rfl, C.q0.le]
theorem qq_le (x : Fin (m+1)) : C.qq x ≤ 1/4 := by unfold qq; split; exacts [by norm_num, C.q1]
theorem pp_nn (x : Fin (m+1)) : 0 ≤ C.pp x := by unfold pp; split; exacts [le_rfl, C.pd0 _]
theorem pp_le (x : Fin (m+1)) : C.pp x ≤ 1/4 := by unfold pp; split; exacts [by norm_num, C.pd1 _]

/-- The colour law at `x`. -/
def P (x : Fin (m+1)) : Law (Col H) :=
  both (hue (C.qq x) (C.pp x) (C.qq_nn x) (C.qq_le x) (C.pp_nn x) (C.pp_le x))
    (both (ty (fun j => C.β j (x.val/C.B)) (fun j => C.bnn j _) (C.bsum _)) (product fun j => coin (C.co j x) (C.co_nn j x) (C.co_le j x)))

/-- The coloured objects. -/
def sel (H : ℕ) (c : Col H) (i : Fin 3) : Prop :=
  if i = 0 then c.1.1 = 0 else if i = 1 then c.1.1 = 1 else c.1.2 = true ∧ c.1.1 ≠ 0

/-- The pair (label `x`, length `x - a j`) is available. -/
def claim (y : Fin (m+1) → Col H) (j : Fin H) (x : Fin (m+1)) : Prop :=
  C.elig j x ∧ (y (C.st x)).2.1 = some j ∧ ((y x).1.1 = 2 ∧ (y x).2.2 j = true) ∧
    ((y (C.low j x)).1.1 ≠ 0 ∧ (y (C.low j x)).1.2 = false)

/-- Availability. -/
def av (y : Fin (m+1) → Col H) : Tok m H ι → Prop
  | .A x => (y x).1.1 = 0
  | .O x => (y x).1.1 = 2 ∧ ∀ j, ¬ C.claim y j x
  | .D d => ((y d).1.2 = false ∧ (C.dep = true → (y d).1.1 ≠ 0)) ∧
      ∀ j x, C.low j x = d → ¬ C.claim y j x
  | .Q j x => C.claim y j x
  | .I _ => True

/-- Objects used up by a token. -/
def own : Tok m H ι → Finset (Nm m)
  | .A x => if C.dep then {(1, x), (2, x)} else {(1, x)}
  | .O x => {(1, x)}
  | .D d => {(2, d)}
  | .Q j x => {(1, x), (2, C.low j x)}
  | .I _ => ∅

variable {C}

theorem claim_one {y : Fin (m+1) → Col H} {j j' : Fin H} {x : Fin (m+1)} (h : C.claim y j x)
    (h' : C.claim y j' x) : j = j' := Option.some.inj (h.2.1.symm.trans h'.2.1)

theorem elig.low_val {j : Fin H} {x : Fin (m+1)} (h : C.elig j x) :
    (C.low j x).val / C.B = x.val / C.B ∧ (C.low j x).val % C.B = x.val % C.B - C.a j := by
  have h1 := Nat.div_add_mod x.val C.B
  have h2 := Nat.mod_lt x.val C.B0
  unfold elig at h
  have h3 : (C.low j x).val = C.B*(x.val/C.B) + (x.val % C.B - C.a j) := by
    show x.val - C.a j = _
    omega
  have h4 : x.val % C.B - C.a j < C.B := by omega
  rw [h3]
  constructor
  · rw [Nat.mul_add_div C.B0, Nat.div_eq_of_lt h4, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h4]

theorem low_inj {j : Fin H} {x x' : Fin (m+1)} (h : C.elig j x)
    (he : C.low j x = C.low j x') : x = x' := by
  have h1 := Nat.mod_le x.val C.B
  have h3 : x.val - C.a j = x'.val - C.a j := congrArg Fin.val he
  unfold elig at h
  exact Fin.ext (by omega)

theorem claim_low {y : Fin (m+1) → Col H} {j j' : Fin H} {x x' : Fin (m+1)} (h : C.claim y j x)
    (h' : C.claim y j' x') (he : C.low j x = C.low j' x') : j = j' ∧ x = x' := by
  have h1 : C.st x = C.st x' := Fin.ext (by
    show C.B*(x.val/C.B) = C.B*(x'.val/C.B)
    rw [← h.1.low_val.1, ← h'.1.low_val.1, he])
  have h2 : j = j' := Option.some.inj (h.2.1.symm.trans ((congrArg (fun z => (y z).2.1) h1).trans h'.2.1))
  subst h2
  exact ⟨rfl, low_inj h.1 he⟩

omit [Fintype ι] [DecidableEq ι] in
theorem own_ne {u : Tok m H ι} {s : Nm m} (hs : s ∈ C.own u) : s.1 = 1 ∨ s.1 = 2 := by
  cases u <;> simp only [own] at hs <;> (try split at hs) <;>
    simp only [mem_insert, mem_singleton, not_mem_empty] at hs
  · rcases hs with rfl | rfl <;> simp
  all_goals rcases hs with rfl | rfl <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem own_label {y : Fin (m+1) → Col H} {u : Tok m H ι} (hu : C.av y u) {x : Fin (m+1)}
    (hs : ((1, x) : Nm m) ∈ C.own u) : (u = .A x ∧ (y x).1.1 = 0) ∨
      (u = .O x ∧ (y x).1.1 = 2 ∧ ∀ j, ¬ C.claim y j x) ∨ ∃ j, u = .Q j x ∧ C.claim y j x := by
  have two : ((1 : Fin 3) = 2) = False := eq_false (by decide)
  cases u with
  | A x' =>
    simp only [own] at hs
    split at hs <;> simp only [mem_insert, mem_singleton, Prod.mk.injEq, two, false_and, or_false,
      true_and] at hs <;> subst hs <;> exact Or.inl ⟨rfl, hu⟩
  | O x' =>
    simp only [own, mem_singleton, Prod.mk.injEq, true_and] at hs
    subst hs; exact Or.inr (Or.inl ⟨rfl, hu⟩)
  | D x' => simp only [own, mem_singleton, Prod.mk.injEq, two, false_and] at hs
  | Q j x' =>
    simp only [own, mem_insert, mem_singleton, Prod.mk.injEq, two, false_and, or_false, true_and] at hs
    subst hs; exact Or.inr (Or.inr ⟨j, rfl, hu⟩)
  | I i => simp [own] at hs

omit [Fintype ι] [DecidableEq ι] in
theorem own_len {y : Fin (m+1) → Col H} {u : Tok m H ι} (hu : C.av y u) {d : Fin (m+1)}
    (hs : ((2, d) : Nm m) ∈ C.own u) : (u = .A d ∧ C.dep = true ∧ (y d).1.1 = 0) ∨
      (u = .D d ∧ (C.dep = true → (y d).1.1 ≠ 0) ∧ ∀ j x, C.low j x = d → ¬ C.claim y j x) ∨
      ∃ j x, u = .Q j x ∧ C.low j x = d ∧ C.claim y j x := by
  have two : ((2 : Fin 3) = 1) = False := eq_false (by decide)
  cases u with
  | A x' =>
    simp only [own] at hs
    split at hs <;> simp only [mem_insert, mem_singleton, Prod.mk.injEq, two, false_and, false_or,
      true_and] at hs
    next h => subst hs; exact Or.inl ⟨rfl, h, hu⟩
  | O x' => simp only [own, mem_singleton, Prod.mk.injEq, two, false_and] at hs
  | D x' =>
    simp only [own, mem_singleton, Prod.mk.injEq, true_and] at hs
    subst hs; exact Or.inr (Or.inl ⟨rfl, hu.1.2, hu.2⟩)
  | Q j x' =>
    simp only [own, mem_insert, mem_singleton, Prod.mk.injEq, two, false_and, false_or, true_and] at hs
    exact Or.inr (Or.inr ⟨j, x', rfl, hs.symm, hu⟩)
  | I i => simp [own] at hs

omit [Fintype ι] [DecidableEq ι] in
/-- **Different available tokens own disjoint objects.** -/
theorem own_disj {y : Fin (m+1) → Col H} {u v : Tok m H ι} (hu : C.av y u) (hv : C.av y v)
    (hne : u ≠ v) : Disjoint (C.own u) (C.own v) := by
  have two : (2 : Fin 3) ≠ 0 := by decide
  rw [disjoint_left]
  rintro ⟨i, x⟩ hs hs'
  apply hne
  rcases own_ne hs with rfl | rfl
  · rcases own_label hu hs with ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩ | ⟨j, rfl, h1⟩ <;>
      rcases own_label hv hs' with ⟨rfl, h3⟩ | ⟨rfl, h3, h4⟩ | ⟨j', rfl, h3⟩
    · rfl
    · exact absurd (h3.symm.trans h1) two
    · exact absurd (h3.2.2.1.1.symm.trans h1) two
    · exact absurd (h1.symm.trans h3) two
    · rfl
    · exact absurd h3 (h2 _)
    · exact absurd (h1.2.2.1.1.symm.trans h3) two
    · exact absurd h1 (h4 _)
    · rw [claim_one h1 h3]
  · rcases own_len hu hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨j, z, rfl, h1, h2⟩ <;>
      rcases own_len hv hs' with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩ | ⟨j', z', rfl, h3, h4⟩
    · rfl
    · exact absurd h2 (h3 h1)
    · exact absurd h2 (h3 ▸ h4.2.2.2.1)
    · exact absurd h4 (h1 h3)
    · rfl
    · exact absurd h4 (h2 _ _ h3)
    · exact absurd h4 (h1 ▸ h2.2.2.2.1)
    · exact absurd h2 (h4 _ _ h1)
    · obtain ⟨rfl, rfl⟩ := claim_low h2 h4 (h1.trans h3.symm)
      rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Available tokens own no coloured object. -/
theorem own_free {y : Fin (m+1) → Col H} {u : Tok m H ι} (hu : C.av y u) :
    Disjoint (C.own u) (drawn (sel H) y) := by
  rw [disjoint_left]
  rintro ⟨i, x⟩ hs hs'
  have h0 := (mem_filter.1 hs').2
  rcases own_ne hs with rfl | rfl
  · have h0 : (y x).1.1 = 1 := h0
    rcases own_label hu hs with ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩ | ⟨j, rfl, h1⟩
    · exact absurd (h0.symm.trans h1) (by decide)
    · exact absurd (h0.symm.trans h1) (by decide)
    · exact absurd (h0.symm.trans h1.2.2.1.1) (by decide)
  · obtain ⟨h0, h0'⟩ : (y x).1.2 = true ∧ (y x).1.1 ≠ 0 := h0
    rcases own_len hu hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨j, z, rfl, h1, h2⟩
    · exact h0' h2
    · exact absurd (h0.symm.trans hu.1.1) (by decide)
    · rw [← h1] at h0
      exact absurd (h0.symm.trans h2.2.2.2.2) (by decide)

/-! ### Probabilities -/

section marginals
variable {q p : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1/4) (hp : 0 ≤ p) (hp1 : p ≤ 1/4)

theorem hue_mean (f : Hue → ℝ) : mean (hue q p hq hq1 hp hp1) f = q*f (0, false) +
    q*(p/(1-q)*f (1, true) + (1-p/(1-q))*f (1, false)) +
    (1-2*q)*(p/(1-q)*f (2, true) + (1-p/(1-q))*f (2, false)) := by
  simp only [mean, hue, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, if_true,
    if_false, Bool.false_eq_true, eq_false (by decide : (1:Fin 3) ≠ 0),
    eq_false (by decide : (2:Fin 3) ≠ 0), eq_false (by decide : (2:Fin 3) ≠ 1)]
  ring

end marginals

variable (C)

theorem mean_hue (x : Fin (m+1)) (f : Hue → ℝ) : mean (C.P x) (fun z => f z.1) =
    mean (hue (C.qq x) (C.pp x) (C.qq_nn x) (C.qq_le x) (C.pp_nn x) (C.pp_le x)) f := both_fst _ _ f

theorem mean_ty (x : Fin (m+1)) (j : Fin H) :
    mean (C.P x) (fun z => if z.2.1 = some j then (1:ℝ) else 0) = C.β j (x.val/C.B) := by
  rw [P, both_snd _ _ fun z : Option (Fin H) × (Fin H → Bool) => if z.1 = some j then (1:ℝ) else 0,
    both_fst _ _ fun z : Option (Fin H) => if z = some j then (1:ℝ) else 0]
  simp [mean, ty]

theorem mean_coin (x : Fin (m+1)) (j : Fin H) (f : Hue → ℝ) :
    mean (C.P x) (fun z => f z.1 * if z.2.2 j = true then (1:ℝ) else 0) =
    mean (hue (C.qq x) (C.pp x) (C.qq_nn x) (C.qq_le x) (C.pp_nn x) (C.pp_le x)) f * C.co j x := by
  rw [P, both_mul _ _ f fun z : Option (Fin H) × (Fin H → Bool) => if z.2 j = true then (1:ℝ) else 0,
    both_snd _ _ fun z : Fin H → Bool => if z j = true then (1:ℝ) else 0,
    mean_at _ j fun z : Bool => if z = true then (1:ℝ) else 0]
  simp [mean, coin]

variable {C}

theorem elig.ne {j : Fin H} {x : Fin (m+1)} (h : C.elig j x) :
    C.st x ≠ x ∧ C.st x ≠ C.low j x ∧ x.val ≠ 0 ∧ (C.low j x).val ≠ 0 := by
  have h0 : (C.st x).val % C.B = 0 := Nat.mul_mod_right _ _
  have h1 := h.low_val.2
  unfold elig at h
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_⟩
  · rw [he] at h0; omega
  · rw [he] at h0; omega
  · rw [he, Nat.zero_mod] at h; omega
  · rw [he, Nat.zero_mod] at h1; omega

theorem mean_claim {j : Fin H} {x : Fin (m+1)} (h : C.elig j x) :
    mean (product C.P) (fun y => if C.claim y j x then (1:ℝ) else 0) = C.t j x := by
  obtain ⟨n1, n2, n3, n4⟩ := h.ne
  have e1 (y : Fin (m+1) → Col H) : (if C.claim y j x then (1:ℝ) else 0) =
      (if (y (C.st x)).2.1 = some j then (1:ℝ) else 0) *
        (((if (y x).1.1 = 2 then (1:ℝ) else 0) * if (y x).2.2 j = true then (1:ℝ) else 0) *
          if (y (C.low j x)).1.1 ≠ 0 ∧ (y (C.low j x)).1.2 = false then (1:ℝ) else 0) := by
    unfold claim
    by_cases a1 : (y (C.st x)).2.1 = some j <;> by_cases a2 : (y x).1.1 = 2 <;>
      by_cases a3 : (y x).2.2 j = true <;>
      by_cases a4 : (y (C.low j x)).1.1 ≠ 0 ∧ (y (C.low j x)).1.2 = false <;> simp [h, a1, a2, a3, a4]
  simp only [e1]
  have hq : C.qq x = C.q := if_neg n3
  have hq' : C.qq (C.low j x) = C.q := if_neg n4
  have hp' : C.pp (C.low j x) = C.pd (x.val - C.a j) := if_neg n4
  have hc := (C.co_pos j x).1
  have hs : (C.st x).val/C.B = x.val/C.B := Nat.mul_div_cancel_left _ C.B0
  have ht : C.β j (x.val/C.B) * ((1-2*C.q)*((1-C.q-C.pd (x.val - C.a j))/(if C.a j = 0 then 1-C.q else 1))) *
      C.co j x = C.t j x := mul_div_cancel₀ _ hc.ne'
  have hq1 : (1:ℝ) - C.q ≠ 0 := by linarith only [C.q1]
  have dF := dep_at (A:=Col H) (C.st x) fun z => if z.2.1 = some j then (1:ℝ) else 0
  have dG := dep_at (A:=Col H) x fun z => (if z.1.1 = 2 then (1:ℝ) else 0) *
    if z.2.2 j = true then (1:ℝ) else 0
  have dK := dep_at (A:=Col H) (C.low j x) fun z => if z.1.1 ≠ 0 ∧ z.1.2 = false then (1:ℝ) else 0
  have hne : (2:Fin 3) ≠ 0 := by decide
  by_cases ha : C.a j = 0
  · have hl : C.low j x = x := Fin.ext (by show x.val - C.a j = x.val; omega)
    rw [hl] at dK hp' ⊢
    rw [LargeTrees.Round.mean_mul_indep C.P dF (b:={x}) (fun y y' hy => by
        simp only [hy x (mem_singleton_self x)]) (disjoint_singleton.2 n1),
      mean_at C.P _ fun z : Col H => if z.2.1 = some j then (1:ℝ) else 0, C.mean_ty, hs]
    rw [mean_at C.P x fun z : Col H => ((if z.1.1 = 2 then (1:ℝ) else 0) *
      if z.2.2 j = true then (1:ℝ) else 0) * if z.1.1 ≠ 0 ∧ z.1.2 = false then (1:ℝ) else 0]
    have e2 (z : Col H) : ((if z.1.1 = 2 then (1:ℝ) else 0) * if z.2.2 j = true then (1:ℝ) else 0) *
        (if z.1.1 ≠ 0 ∧ z.1.2 = false then (1:ℝ) else 0) =
        (if z.1.1 = 2 ∧ z.1.2 = false then (1:ℝ) else 0) * if z.2.2 j = true then (1:ℝ) else 0 := by
      by_cases a1 : z.1.1 = 2 <;> by_cases a2 : z.1.2 = false <;>
        by_cases a3 : z.2.2 j = true <;> simp [a1, a2, a3]
    simp only [e2]
    rw [C.mean_coin x j fun z : Hue => if z.1 = 2 ∧ z.2 = false then (1:ℝ) else 0, hue_mean, hq, hp',
      ← ht, if_pos ha]
    have e3 : 1 - C.pd (x.val - C.a j)/(1-C.q) = (1-C.q-C.pd (x.val - C.a j))/(1-C.q) := by
      field_simp
    simp [e3]
    ring
  · have hl : x ≠ C.low j x := fun he => by
      have h1 : x.val = x.val - C.a j := congrArg Fin.val he
      omega
    rw [LargeTrees.Round.mean_mul_indep C.P dF (b:={x, C.low j x}) (fun y y' hy => by
        simp only [hy x (by simp), hy (C.low j x) (by simp)]) (by
          rw [disjoint_singleton_left, mem_insert, mem_singleton, not_or]; exact ⟨n1, n2⟩),
      LargeTrees.Round.mean_mul_indep C.P dG dK (disjoint_singleton.2 hl),
      mean_at C.P _ fun z : Col H => if z.2.1 = some j then (1:ℝ) else 0, C.mean_ty, hs,
      mean_at C.P x fun z : Col H => (if z.1.1 = 2 then (1:ℝ) else 0) *
        if z.2.2 j = true then (1:ℝ) else 0,
      mean_at C.P _ fun z : Col H => if z.1.1 ≠ 0 ∧ z.1.2 = false then (1:ℝ) else 0,
      C.mean_coin x j fun z : Hue => if z.1 = 2 then (1:ℝ) else 0,
      C.mean_hue _ fun z : Hue => if z.1 ≠ 0 ∧ z.2 = false then (1:ℝ) else 0, hue_mean, hue_mean,
      hq, hq', hp', ← ht, if_neg ha]
    simp
    field_simp
    ring

variable (C)

def rO (x : Fin (m+1)) : ℝ := 1 - 2*C.q - ∑ j, if C.elig j x then C.t j x else 0

def rD (d : Fin (m+1)) : ℝ := 1 - C.pd d - (if C.dep = true then C.q else 0) -
  ∑ z : Fin H × Fin (m+1), if C.elig z.1 z.2 ∧ C.low z.1 z.2 = d then C.t z.1 z.2 else 0

/-- Probability of a token. -/
def rate : Tok m H ι → ℝ
  | .A _ => C.q
  | .O x => C.rO x
  | .D d => C.rD d
  | .Q j x => C.t j x
  | .I _ => 1

/-- Tokens that may be used. -/
def good : Tok m H ι → Prop
  | .A x => x.val ≠ 0
  | .O x => x.val ≠ 0 ∧ C.θ ≤ C.rO x
  | .D d => d.val ≠ 0 ∧ C.θ ≤ C.rD d
  | .Q j x => C.elig j x
  | .I _ => True

/-- Block of a token. -/
def blk : Tok m H ι → Finset (Fin (m+1))
  | .A x => univ.filter fun z => z.val / C.B = x.val / C.B
  | .O x => univ.filter fun z => z.val / C.B = x.val / C.B
  | .D x => univ.filter fun z => z.val / C.B = x.val / C.B
  | .Q _ x => univ.filter fun z => z.val / C.B = x.val / C.B
  | .I _ => ∅

variable {C}

omit [Fintype ι] [DecidableEq ι] in
theorem rate_pos {v : Tok m H ι} (h : C.good v) : C.θ ≤ C.rate v := by
  cases v with
  | A x => exact C.thq
  | O x => exact h.2
  | D x => exact h.2
  | Q j x => exact C.t0 j x
  | I i => show C.θ ≤ 1; linarith only [C.thq, C.q1]

omit [Fintype ι] [DecidableEq ι] in
/-- **Exact availability.** -/
theorem mean_av {v : Tok m H ι} (h : C.good v) :
    mean (product C.P) (fun y => if C.av y v then (1:ℝ) else 0) = C.rate v := by
  cases v with
  | A x =>
    have hq : C.qq x = C.q := if_neg h
    have e (y : Fin (m+1) → Col H) : (if C.av y (Tok.A x : Tok m H ι) then (1:ℝ) else 0) =
        if (y x).1.1 = 0 then (1:ℝ) else 0 := if_congr Iff.rfl rfl rfl
    simp only [e]
    show _ = C.q
    rw [mean_at C.P x fun z : Col H => if z.1.1 = 0 then (1:ℝ) else 0,
      C.mean_hue _ fun z : Hue => if z.1 = 0 then (1:ℝ) else 0, hue_mean, hq]
    simp
  | O x =>
    have hq : C.qq x = C.q := if_neg h.1
    have e (y : Fin (m+1) → Col H) : (if C.av y (Tok.O x : Tok m H ι) then (1:ℝ) else 0) =
        (if (y x).1.1 = 2 then (1:ℝ) else 0) - ∑ j, if C.claim y j x then (1:ℝ) else 0 := by
      by_cases hc : ∃ j, C.claim y j x
      · obtain ⟨j, hj⟩ := hc
        rw [if_neg (fun h1 : C.av y (Tok.O x : Tok m H ι) => h1.2 j hj), if_pos hj.2.2.1.1, Finset.sum_eq_single j
          (fun j' _ hne => if_neg fun h1 => hne (claim_one h1 hj)) (fun h1 => absurd (mem_univ _) h1),
          if_pos hj, sub_self]
      · push_neg at hc
        rw [sum_eq_zero fun j _ => if_neg (hc j), sub_zero]
        simp only [av, hc, not_false_eq_true, implies_true, and_true]
    simp only [e]
    rw [RandomTree.Colour.sub, mean_sum, mean_at C.P x fun z : Col H => if z.1.1 = 2 then (1:ℝ) else 0,
      C.mean_hue _ fun z : Hue => if z.1 = 2 then (1:ℝ) else 0, hue_mean, hq]
    show _ = 1 - 2*C.q - _
    congr 1
    · simp
    · refine sum_congr rfl fun j _ => ?_
      by_cases hj : C.elig j x
      · rw [if_pos hj, mean_claim hj]
      · rw [if_neg hj]
        have (y : Fin (m+1) → Col H) : (if C.claim y j x then (1:ℝ) else 0) = 0 :=
          if_neg fun h1 => hj h1.1
        simp only [this]
        exact constant _ _
  | D d =>
    have hq : C.qq d = C.q := if_neg h.1
    have hp : C.pp d = C.pd d := if_neg h.1
    have e (y : Fin (m+1) → Col H) : (if C.av y (Tok.D d : Tok m H ι) then (1:ℝ) else 0) =
        (if (y d).1.2 = false ∧ (C.dep = true → (y d).1.1 ≠ 0) then (1:ℝ) else 0) -
          ∑ z : Fin H × Fin (m+1), if C.low z.1 z.2 = d ∧ C.claim y z.1 z.2 then (1:ℝ) else 0 := by
      by_cases hc : ∃ z : Fin H × Fin (m+1), C.low z.1 z.2 = d ∧ C.claim y z.1 z.2
      · obtain ⟨z, hz⟩ := hc
        have h2 : (y d).1.2 = false ∧ (C.dep = true → (y d).1.1 ≠ 0) := by
          rw [← hz.1]; exact ⟨hz.2.2.2.2.2, fun _ => hz.2.2.2.2.1⟩
        rw [if_neg (fun h1 : C.av y (Tok.D d : Tok m H ι) => h1.2 z.1 z.2 hz.1 hz.2), if_pos h2, Finset.sum_eq_single z
          (fun z' _ hne => if_neg fun h1 => hne ?_) (fun h1 => absurd (mem_univ _) h1),
          if_pos hz, sub_self]
        obtain ⟨h3, h4⟩ := claim_low h1.2 hz.2 (h1.1.trans hz.1.symm)
        exact Prod.ext h3 h4
      · push_neg at hc
        rw [sum_eq_zero fun z _ => if_neg fun h1 => hc z h1.1 h1.2, sub_zero]
        have h2 : (∀ j x, C.low j x = d → ¬ C.claim y j x) = True :=
          eq_true fun j x h1 => hc (j, x) h1
        simp only [av, h2, and_true]
    simp only [e]
    rw [RandomTree.Colour.sub, mean_sum, mean_at C.P d fun z : Col H =>
        if z.1.2 = false ∧ (C.dep = true → z.1.1 ≠ 0) then (1:ℝ) else 0,
      C.mean_hue _ fun z : Hue => if z.2 = false ∧ (C.dep = true → z.1 ≠ 0) then (1:ℝ) else 0,
      hue_mean, hq, hp]
    show _ = 1 - C.pd d - _ - _
    have hq1 : (1:ℝ) - C.q ≠ 0 := by linarith only [C.q1]
    congr 1
    · cases C.dep <;> simp <;> field_simp <;> ring
    · refine sum_congr rfl fun z _ => ?_
      by_cases hz : C.elig z.1 z.2 ∧ C.low z.1 z.2 = d
      · rw [if_pos hz, ← mean_claim hz.1]
        simp only [hz.2, true_and]
      · rw [if_neg hz]
        have (y : Fin (m+1) → Col H) :
            (if C.low z.1 z.2 = d ∧ C.claim y z.1 z.2 then (1:ℝ) else 0) = 0 :=
          if_neg fun h1 => hz ⟨h1.2.1, h1.1⟩
        simp only [this]
        exact constant _ _
  | Q j x => exact mean_claim h
  | I i => simp only [av, if_true]; exact constant _ _

theorem claim_congr {y y' : Fin (m+1) → Col H} {j : Fin H} {x : Fin (m+1)}
    (hy : ∀ z : Fin (m+1), z.val / C.B = x.val / C.B → y z = y' z) (h : C.claim y j x) :
    C.claim y' j x := by
  have h1 : (C.st x).val / C.B = x.val / C.B := Nat.mul_div_cancel_left _ C.B0
  have h2 := h.1.low_val.1
  unfold claim at h ⊢
  rw [← hy _ h1, ← hy _ rfl, ← hy _ h2]
  exact h

omit [Fintype ι] [DecidableEq ι] in
theorem av_congr {y y' : Fin (m+1) → Col H} {v : Tok m H ι} (hy : ∀ z ∈ C.blk v, y z = y' z)
    (h : C.av y v) : C.av y' v := by
  cases v with
  | A x =>
    have h1 : y x = y' x := hy x (mem_filter.2 ⟨mem_univ _, rfl⟩)
    show (y' x).1.1 = 0
    rw [← h1]; exact h
  | O x =>
    have h1 : y x = y' x := hy x (mem_filter.2 ⟨mem_univ _, rfl⟩)
    refine ⟨by rw [← h1]; exact h.1, fun j hj => h.2 j (claim_congr (fun z hz => ?_) hj)⟩
    exact (hy z (mem_filter.2 ⟨mem_univ _, hz⟩)).symm
  | D d =>
    have h1 : y d = y' d := hy d (mem_filter.2 ⟨mem_univ _, rfl⟩)
    refine ⟨by rw [← h1]; exact h.1, fun j x hx hj => h.2 j x hx (claim_congr (fun z hz => ?_) hj)⟩
    refine (hy z (mem_filter.2 ⟨mem_univ _, ?_⟩)).symm
    rw [hz, ← hj.1.low_val.1, hx]
  | Q j x => exact claim_congr (fun z hz => hy z (mem_filter.2 ⟨mem_univ _, hz⟩)) h
  | I i => trivial

omit [Fintype ι] [DecidableEq ι] in
theorem av_iff {y y' : Fin (m+1) → Col H} {v : Tok m H ι} (hy : ∀ z ∈ C.blk v, y z = y' z) :
    C.av y v ↔ C.av y' v :=
  ⟨av_congr hy, av_congr fun z hz => (hy z hz).symm⟩

theorem block_card (k : ℕ) : (univ.filter fun z : Fin (m+1) => z.val / C.B = k).card ≤ C.B := by
  have h1 : (univ.filter fun z : Fin (m+1) => z.val / C.B = k).card ≤ (range C.B).card :=
    card_le_card_of_injOn (fun z => z.val % C.B) (fun z _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ C.B0)))
      fun z hz z' hz' he => by
        have h1 := (mem_filter.1 hz).2
        have h2 := (mem_filter.1 hz').2
        have he : z.val % C.B = z'.val % C.B := he
        have h3 := Nat.div_add_mod z.val C.B
        have h4 := Nat.div_add_mod z'.val C.B
        rw [h1, he] at h3
        rw [h2] at h4
        exact Fin.ext (h3.symm.trans h4)
  rwa [card_range] at h1

omit [Fintype ι] [DecidableEq ι] in
theorem blk_card (v : Tok m H ι) : (C.blk v).card ≤ C.B := by
  cases v with
  | I i => exact Nat.zero_le _
  | _ => exact block_card _

/-- Integer and kind of a token. -/
def kind : Tok m H ι → Option ((Fin 3 ⊕ Fin H) × Fin (m+1))
  | .A x => some (.inl 0, x)
  | .O x => some (.inl 1, x)
  | .D x => some (.inl 2, x)
  | .Q j x => some (.inr j, x)
  | .I _ => none

omit [DecidableEq ι] in
theorem blk_few (i : Fin (m+1)) :
    (univ.filter fun v : Tok m H ι => i ∈ C.blk v).card ≤ (3+H)*C.B := by
  let S : Finset (Option ((Fin 3 ⊕ Fin H) × Fin (m+1))) :=
    ((univ : Finset (Fin 3 ⊕ Fin H)) ×ˢ (univ.filter fun z : Fin (m+1) =>
      z.val / C.B = i.val / C.B)).map ⟨some, Option.some_injective _⟩
  have h1 : (univ.filter fun v : Tok m H ι => i ∈ C.blk v).card ≤ S.card := by
    refine card_le_card_of_injOn kind (fun v hv => ?_) fun u hu v hv he => ?_
    · have hv := (mem_filter.1 hv).2
      cases v with
      | I j => exact absurd hv (not_mem_empty _)
      | _ => exact mem_coe.2 (mem_map.2 ⟨_, mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _,
          (mem_filter.1 hv).2.symm⟩⟩, rfl⟩)
    · have hu := (mem_filter.1 hu).2
      have hv := (mem_filter.1 hv).2
      cases u <;> cases v <;> first
        | exact absurd hu (not_mem_empty _)
        | exact absurd hv (not_mem_empty _)
        | (simp only [kind, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
            true_and, reduceCtorEq, false_and] at he <;> first
            | (rw [he])
            | (rw [he.1, he.2])
            | exact absurd he.1 (by decide))
  refine h1.trans ?_
  rw [card_map, card_product, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (block_card _)

end Colours

end LargeTrees.Place
