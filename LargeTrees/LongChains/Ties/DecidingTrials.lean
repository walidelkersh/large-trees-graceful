import LargeTrees.LongChains.Hubs.ColouringDefs

/-!
# Class 4: the trials that decide a slot (counting and collisions)

Pure combinatorics for `Palette4.exists_tied4`. `txR z`: trials used by slot `z` after all colouring stages; `TxOK`: what is needed of the trials of a hub pair.
`Zn`: low labels next to tied labels, whose main colour is given together with the ties; `cz y`: label that carries the coin of `y`.
**`txR_card`**, **`txR_few`**: size and incidence; **`txR_dis`**: two slots sharing a trial are tied or touch (`Tch`) slots with a common trial.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

abbrev IBig (H K_hub : ℕ) := Tr2 H ⊕ ((Fin K_hub × Fin H) ⊕ (Fin K_hub × Fin H))
abbrev ICt (H K_hub : ℕ) := IBig H K_hub ⊕ Fin H
abbrev IC1 (H K_hub : ℕ) := ICt H K_hub ⊕ (Fin 4 × Fin H)
abbrev IC2 (H K_hub : ℕ) := IC1 H K_hub ⊕ Fin H

set_option synthInstance.maxSize 2048 in
instance instDecIBig (H K_hub : ℕ) : DecidableEq (IBig H K_hub) := inferInstanceAs (DecidableEq (Tr2 H ⊕ ((Fin K_hub × Fin H) ⊕ (Fin K_hub × Fin H))))
set_option synthInstance.maxSize 2048 in
instance instFinIBig (H K_hub : ℕ) : Fintype (IBig H K_hub) := inferInstanceAs (Fintype (Tr2 H ⊕ ((Fin K_hub × Fin H) ⊕ (Fin K_hub × Fin H))))
instance instDecICt (H K_hub : ℕ) : DecidableEq (ICt H K_hub) := inferInstanceAs (DecidableEq (IBig H K_hub ⊕ Fin H))
instance instFinICt (H K_hub : ℕ) : Fintype (ICt H K_hub) := instFintypeSum _ _
instance instDecIC1 (H K_hub : ℕ) : DecidableEq (IC1 H K_hub) := inferInstanceAs (DecidableEq (ICt H K_hub ⊕ (Fin 4 × Fin H)))
instance instFinIC1 (H K_hub : ℕ) : Fintype (IC1 H K_hub) := instFintypeSum _ _
instance instDecIC2 (H K_hub : ℕ) : DecidableEq (IC2 H K_hub) := inferInstanceAs (DecidableEq (IC1 H K_hub ⊕ Fin H))
instance instFinIC2 (H K_hub : ℕ) : Fintype (IC2 H K_hub) := instFintypeSum _ _

variable {H K_hub : ℕ}

/-- Distance slot of a hub pair. -/
def hubD (eHub : Fin K_hub → ℤ) (p : Fin K_hub × Fin H) : Fin H := ⟨hubDist (eHub p.1) p.2 % H, Nat.mod_lt _ (by have := p.2.2; omega)⟩

/-- `y` is the label of a tied slot. -/
abbrev HasG (g : Fin H → Option (Fin H)) (y : Fin H) : Prop := ∃ d, g d = some y

/-- Label `y` gets its colour in the contact stage. -/
abbrev CtL (g : Fin H → Option (Fin H)) (Zn : Fin H → Prop) (y : Fin H) : Prop := HasG g y ∨ Zn y

/-- Trials `txB p` of the hub pairs `p`. -/
structure TxOK (eHub : Fin K_hub → ℤ) (bigOK : Fin K_hub → Fin H → Prop) (txB : Fin K_hub × Fin H → Finset (IBig H K_hub)) : Prop where
  ok : ∀ p k, k ∈ txB p → bigOK p.1 p.2
  mem : ∀ p k, k ∈ txB p → (∃ i₀ : Tr1 H, k = .inl (.inl i₀) ∧ ((∃ x ∈ cl3 p.2, i₀ ∈ tz1 (0, x)) ∨ i₀ ∈ tz1 (3, hubD eHub p))) ∨ (∃ x ∈ cl3 p.2, k = .inl (.inr (0, x))) ∨
    ∃ q ∈ insert p (rivBig eHub bigOK p), k = .inr (.inl q) ∨ k = .inr (.inr q)
  card : ∀ p, (txB p).card ≤ 226 + 7*K_hub
  few : ∀ j, (univ.filter fun p : Fin K_hub × Fin H => j ∈ txB p).card ≤ 700*(K_hub+1)^2

variable (cut : ℕ) (eHub : Fin K_hub → ℤ) (txB : Fin K_hub × Fin H → Finset (IBig H K_hub)) (g : Fin H → Option (Fin H)) (Zn : Fin H → Prop) (cz : Fin H → Option (Fin H))

def gamP (z : Fin 4 × Fin H) : Finset (IBig H K_hub) :=
  ((if z.1 = 3 ∧ cut < z.2.1 then ∅ else (tz1 z).image (Sum.inl ∘ Sum.inl)) ∪ (if z.1 = 0 then {Sum.inl (Sum.inr z)} else ∅)) ∪ (hubLoc eHub z).biUnion txB

/-- Trial that carries the coin of `y`. -/
def coinIx (y : Fin H) : Finset (IBig H K_hub) := (cz y).elim ∅ fun b => {Sum.inl (Sum.inr (0, b))}

def gamC (y : Fin H) : Finset (IBig H K_hub) :=
  if HasG g y then (((cl3 y).biUnion fun x => gamP cut eHub txB (0, x)) ∪ (univ.filter fun d => g d = some y).biUnion fun d => (hubLoc eHub (3, d)).biUnion txB) ∪ coinIx cz y
  else if Zn y then gamP cut eHub txB (0, y) ∪ coinIx cz y else ∅

def gam1 (z : Fin 4 × Fin H) : Finset (ICt H K_hub) :=
  if z.1 = 3 ∧ (g z.2).isSome then ∅
  else (gamP cut eHub txB z).image Sum.inl ∪ if z.1 = 0 ∧ CtL g Zn z.2 then (gamC cut eHub txB g Zn cz z.2).image Sum.inl ∪ {Sum.inr z.2} else ∅

def gam2 (d : Fin H) : Finset (IC1 H K_hub) :=
  match g d with
  | none => ∅
  | some y₀ => ((gamC cut eHub txB g Zn cz y₀).image Sum.inl ∪ {Sum.inr y₀}).image Sum.inl ∪ ((hubLoc eHub (3, d)).biUnion txB).image (Sum.inl ∘ Sum.inl)

def tzC (z : Fin 4 × Fin H) : Finset (IC1 H K_hub) := (gam1 cut eHub txB g Zn cz z).image Sum.inl ∪ {Sum.inr z}

def txR (z : Fin 4 × Fin H) : Finset (IC2 H K_hub) :=
  if z.1 = 0 ∧ CtL g Zn z.2 then (tzC cut eHub txB g Zn cz z).image Sum.inl ∪ ((gamC cut eHub txB g Zn cz z.2).image Sum.inl ∪ {Sum.inr z.2}).image (Sum.inl ∘ Sum.inl)
  else if z.1 = 3 ∧ (g z.2).isSome then (gam2 cut eHub txB g Zn cz z.2).image Sum.inl ∪ {Sum.inr z.2}
  else (tzC cut eHub txB g Zn cz z).image Sum.inl

variable {cut eHub txB g Zn cz} {bigOK : Fin K_hub → Fin H → Prop}

theorem mem_gamP {z : Fin 4 × Fin H} {j : IBig H K_hub} (h : j ∈ gamP cut eHub txB z) :
    (∃ i₀, j = .inl (.inl i₀) ∧ i₀ ∈ tz1 z) ∨ (j = .inl (.inr z)) ∨ ∃ p ∈ hubLoc eHub z, j ∈ txB p := by
  rcases mem_union.1 h with h | h
  · rcases mem_union.1 h with h | h
    · split_ifs at h
      · exact absurd h (not_mem_empty _)
      · obtain ⟨i₀, h1, rfl⟩ := mem_image.1 h; exact .inl ⟨i₀, rfl, h1⟩
    · split_ifs at h
      · exact .inr (.inl (mem_singleton.1 h))
      · exact absurd h (not_mem_empty _)
  · obtain ⟨p, h1, h2⟩ := mem_biUnion.1 h; exact .inr (.inr ⟨p, h1, h2⟩)

theorem mem_cix {y : Fin H} {j : IBig H K_hub} (h : j ∈ coinIx cz y) : ∃ b, cz y = some b ∧ j = .inl (.inr (0, b)) := by
  unfold coinIx at h; cases hc : cz y with
  | none => rw [hc] at h; exact absurd h (not_mem_empty _)
  | some b => rw [hc] at h; exact ⟨b, rfl, mem_singleton.1 h⟩

theorem mem_gamC {y : Fin H} {j : IBig H K_hub} (h : j ∈ gamC cut eHub txB g Zn cz y) :
    CtL g Zn y ∧ ((HasG g y ∧ ((∃ x ∈ cl3 y, j ∈ gamP cut eHub txB (0, x)) ∨ ∃ d, g d = some y ∧ ∃ p ∈ hubLoc eHub (3, d), j ∈ txB p)) ∨ j ∈ gamP cut eHub txB (0, y) ∨ ∃ b, cz y = some b ∧ j = .inl (.inr (0, b))) := by
  unfold gamC at h; split_ifs at h with h1 h2
  · refine ⟨.inl h1, ?_⟩
    rcases mem_union.1 h with h | h
    · refine .inl ⟨h1, ?_⟩
      rcases mem_union.1 h with h | h
      · obtain ⟨x, h2, h3⟩ := mem_biUnion.1 h; exact .inl ⟨x, h2, h3⟩
      · obtain ⟨d, h2, h3⟩ := mem_biUnion.1 h
        obtain ⟨p, h4, h5⟩ := mem_biUnion.1 h3
        exact .inr ⟨d, (mem_filter.1 h2).2, p, h4, h5⟩
    · exact .inr (.inr (mem_cix h))
  · exact ⟨.inr h2, .inr ((mem_union.1 h).imp id mem_cix)⟩
  · exact absurd h (not_mem_empty _)

theorem gam2_some {d y₀ : Fin H} (h : g d = some y₀) : gam2 cut eHub txB g Zn cz d =
    ((gamC cut eHub txB g Zn cz y₀).image Sum.inl ∪ {Sum.inr y₀}).image Sum.inl ∪ ((hubLoc eHub (3, d)).biUnion txB).image (Sum.inl ∘ Sum.inl) := by
  unfold gam2; rw [h]

theorem gam2_isSome {d : Fin H} {k : IC1 H K_hub} (h : k ∈ gam2 cut eHub txB g Zn cz d) : ∃ y₀, g d = some y₀ := by
  cases hd : g d with
  | none => unfold gam2 at h; rw [hd] at h; exact absurd h (not_mem_empty _)
  | some y₀ => exact ⟨y₀, rfl⟩

/-- Trials of the last stage. -/
theorem mem_txR_a {z : Fin 4 × Fin H} {d : Fin H} (h : (.inr d : IC2 H K_hub) ∈ txR cut eHub txB g Zn cz z) : z = (3, d) := by
  unfold txR at h; split_ifs at h with h1 h2
  · rcases mem_union.1 h with h | h <;> obtain ⟨_, -, h4⟩ := mem_image.1 h <;> cases h4
  · simp only [mem_union, mem_image, reduceCtorEq, and_false, exists_false, mem_singleton, Sum.inr.injEq, false_or] at h
    exact Prod.ext h2.1 h.symm
  · obtain ⟨_, -, h4⟩ := mem_image.1 h; cases h4

theorem mem_txR_b {z w : Fin 4 × Fin H} (h : (.inl (.inr w) : IC2 H K_hub) ∈ txR cut eHub txB g Zn cz z) : z = w := by
  have key : (.inr w : IC1 H K_hub) ∈ tzC cut eHub txB g Zn cz z → z = w := fun h => by
    unfold tzC at h; simp only [mem_union, mem_image, reduceCtorEq, and_false, exists_false, mem_singleton, Sum.inr.injEq, false_or] at h; exact h.symm
  unfold txR at h; split_ifs at h with h1 h2
  · rcases mem_union.1 h with h | h
    · obtain ⟨k, h3, h4⟩ := mem_image.1 h; cases h4; exact key h3
    · obtain ⟨k, -, h4⟩ := mem_image.1 h; cases h4
  · rcases mem_union.1 h with h | h
    · obtain ⟨k, h3, h4⟩ := mem_image.1 h; cases h4
      obtain ⟨y₀, hy⟩ := gam2_isSome h3; rw [gam2_some hy] at h3
      rcases mem_union.1 h3 with h3 | h3 <;> obtain ⟨_, -, h4⟩ := mem_image.1 h3 <;> cases h4
    · cases mem_singleton.1 h
  · obtain ⟨k, h3, h4⟩ := mem_image.1 h; cases h4; exact key h3

theorem mem_gam1_c {z : Fin 4 × Fin H} {y : Fin H} (h : (.inr y : ICt H K_hub) ∈ gam1 cut eHub txB g Zn cz z) : z = (0, y) ∧ CtL g Zn y := by
  unfold gam1 at h; split_ifs at h with h1 h2
  · exact absurd h (not_mem_empty _)
  · rcases mem_union.1 h with h | h
    · obtain ⟨_, -, h4⟩ := mem_image.1 h; cases h4
    · rcases mem_union.1 h with h | h
      · obtain ⟨_, -, h4⟩ := mem_image.1 h; cases h4
      · obtain rfl : y = z.2 := Sum.inr.inj (mem_singleton.1 h); exact ⟨Prod.ext h2.1 rfl, h2.2⟩
  · rcases mem_union.1 h with h | h
    · obtain ⟨_, -, h4⟩ := mem_image.1 h; cases h4
    · exact absurd h (not_mem_empty _)

theorem mem_gam1_e {z : Fin 4 × Fin H} {j : IBig H K_hub} (h : (.inl j : ICt H K_hub) ∈ gam1 cut eHub txB g Zn cz z) :
    j ∈ gamP cut eHub txB z ∨ (z.1 = 0 ∧ j ∈ gamC cut eHub txB g Zn cz z.2) := by
  unfold gam1 at h; split_ifs at h with h1 h2
  · exact absurd h (not_mem_empty _)
  · rcases mem_union.1 h with h | h
    · obtain ⟨_, h3, h4⟩ := mem_image.1 h; cases h4; exact .inl h3
    · rcases mem_union.1 h with h | h
      · obtain ⟨_, h3, h4⟩ := mem_image.1 h; cases h4; exact .inr ⟨h2.1, h3⟩
      · cases mem_singleton.1 h
  · rcases mem_union.1 h with h | h
    · obtain ⟨_, h3, h4⟩ := mem_image.1 h; cases h4; exact .inl h3
    · exact absurd h (not_mem_empty _)

theorem mem_tzC_l {z : Fin 4 × Fin H} {k : ICt H K_hub} (h : (.inl k : IC1 H K_hub) ∈ tzC cut eHub txB g Zn cz z) : k ∈ gam1 cut eHub txB g Zn cz z := by
  rcases mem_union.1 h with h | h
  · obtain ⟨_, h3, h4⟩ := mem_image.1 h; cases h4; exact h3
  · cases mem_singleton.1 h

theorem mem_txR_c {z : Fin 4 × Fin H} {y : Fin H} (h : (.inl (.inl (.inr y)) : IC2 H K_hub) ∈ txR cut eHub txB g Zn cz z) :
    (z = (0, y) ∧ CtL g Zn y) ∨ (z.1 = 3 ∧ g z.2 = some y) := by
  unfold txR at h; split_ifs at h with h1 h2
  · rcases mem_union.1 h with h | h
    · obtain ⟨k, h3, h4⟩ := mem_image.1 h; cases h4; exact .inl (mem_gam1_c (mem_tzC_l h3))
    · obtain ⟨k, h3, h4⟩ := mem_image.1 h; cases h4
      rcases mem_union.1 h3 with h3 | h3
      · obtain ⟨_, -, h4⟩ := mem_image.1 h3; cases h4
      · obtain rfl : y = z.2 := Sum.inr.inj (mem_singleton.1 h3); exact .inl ⟨Prod.ext h1.1 rfl, h1.2⟩
  · rcases mem_union.1 h with h | h
    · obtain ⟨k, h3, h4⟩ := mem_image.1 h; cases h4
      obtain ⟨y₀, hy⟩ := gam2_isSome h3; rw [gam2_some hy] at h3
      rcases mem_union.1 h3 with h3 | h3 <;> obtain ⟨k, h5, h4⟩ := mem_image.1 h3 <;> cases h4
      rcases mem_union.1 h5 with h5 | h5
      · obtain ⟨_, -, h4⟩ := mem_image.1 h5; cases h4
      · obtain rfl : y = y₀ := Sum.inr.inj (mem_singleton.1 h5); exact .inr ⟨h2.1, hy⟩
    · cases mem_singleton.1 h
  · obtain ⟨k, h3, h4⟩ := mem_image.1 h; cases h4; exact .inl (mem_gam1_c (mem_tzC_l h3))

theorem mem_txR_e {z : Fin 4 × Fin H} {j : IBig H K_hub} (h : (.inl (.inl (.inl j)) : IC2 H K_hub) ∈ txR cut eHub txB g Zn cz z) :
    j ∈ gamP cut eHub txB z ∨ (z.1 = 0 ∧ j ∈ gamC cut eHub txB g Zn cz z.2) ∨ ∃ y₀, z.1 = 3 ∧ g z.2 = some y₀ ∧ (j ∈ gamC cut eHub txB g Zn cz y₀ ∨ ∃ p ∈ hubLoc eHub (3, z.2), j ∈ txB p) := by
  unfold txR at h; split_ifs at h with h1 h2
  · rcases mem_union.1 h with h | h
    · obtain ⟨k, h3, h4⟩ := mem_image.1 h; cases h4; exact (mem_gam1_e (mem_tzC_l h3)).imp id .inl
    · obtain ⟨k, h3, h4⟩ := mem_image.1 h; cases h4
      rcases mem_union.1 h3 with h3 | h3
      · obtain ⟨_, h5, h4⟩ := mem_image.1 h3; cases h4; exact .inr (.inl ⟨h1.1, h5⟩)
      · cases mem_singleton.1 h3
  · rcases mem_union.1 h with h | h
    · obtain ⟨k, h3, h4⟩ := mem_image.1 h; cases h4
      obtain ⟨y₀, hy⟩ := gam2_isSome h3; rw [gam2_some hy] at h3
      refine .inr (.inr ⟨y₀, h2.1, hy, ?_⟩)
      rcases mem_union.1 h3 with h3 | h3 <;> obtain ⟨k, h5, h4⟩ := mem_image.1 h3 <;> cases h4
      · rcases mem_union.1 h5 with h5 | h5
        · obtain ⟨_, h6, h4⟩ := mem_image.1 h5; cases h4; exact .inl h6
        · cases mem_singleton.1 h5
      · obtain ⟨p, h6, h7⟩ := mem_biUnion.1 h5; exact .inr ⟨p, h6, h7⟩
    · cases mem_singleton.1 h
  · obtain ⟨k, h3, h4⟩ := mem_image.1 h; cases h4; exact (mem_gam1_e (mem_tzC_l h3)).imp id .inl

/-! ### Collisions -/

/-- Slot `z` uses the contact stage at the label `y`. -/
def CtS (g : Fin H → Option (Fin H)) (Zn : Fin H → Prop) (z : Fin 4 × Fin H) (y : Fin H) : Prop := (z = (0, y) ∧ CtL g Zn y) ∨ (z.1 = 3 ∧ g z.2 = some y)

/-- Hub pairs that a slot sees: its own and those next to its tie. -/
def Sees (eHub : Fin K_hub → ℤ) (g : Fin H → Option (Fin H)) (Zn : Fin H → Prop) (z : Fin 4 × Fin H) (p : Fin K_hub × Fin H) : Prop :=
  p ∈ hubLoc eHub z ∨ ∃ y, CtS g Zn z y ∧ HasG g y ∧ ((∃ x ∈ cl3 y, p ∈ hubLoc eHub (0, x)) ∨ ∃ d, g d = some y ∧ p ∈ hubLoc eHub (3, d))

/-- Slots whose first trials can decide `z`: `z` itself, labels next to its tie, the coin, and the slots of the hub pairs it sees and of their rivals. -/
def Tch (eHub : Fin K_hub → ℤ) (bigOK : Fin K_hub → Fin H → Prop) (g : Fin H → Option (Fin H)) (Zn : Fin H → Prop) (cz : Fin H → Option (Fin H)) (z w : Fin 4 × Fin H) : Prop :=
  w = z ∨ (∃ y, CtS g Zn z y ∧ w.1 = 0 ∧ ((HasG g y ∧ w.2 ∈ cl3 y) ∨ w.2 = y ∨ cz y = some w.2)) ∨
    ∃ p q, Sees eHub g Zn z p ∧ bigOK p.1 p.2 ∧ bigOK q.1 q.2 ∧ (q = p ∨ q ∈ hubRiv eHub p) ∧ ((w.1 = 0 ∧ w.2 ∈ cl3 q.2) ∨ w = (3, hubD eHub q))

/-- Every trial of `z` in the first stages belongs to a slot that `z` touches. -/
theorem cls_e (tx : TxOK eHub bigOK txB) {z : Fin 4 × Fin H} {j : IBig H K_hub}
    (h : (.inl (.inl (.inl j)) : IC2 H K_hub) ∈ txR cut eHub txB g Zn cz z) : ∃ w, Tch eHub bigOK g Zn cz z w ∧
      ((∃ i₀, j = .inl (.inl i₀) ∧ i₀ ∈ tz1 w) ∨ j = .inl (.inr w) ∨ ∃ q : Fin K_hub × Fin H, (j = .inr (.inl q) ∨ j = .inr (.inr q)) ∧ w = (0, q.2)) := by
  have hub : ∀ p, Sees eHub g Zn z p → j ∈ txB p → ∃ w, Tch eHub bigOK g Zn cz z w ∧
      ((∃ i₀, j = .inl (.inl i₀) ∧ i₀ ∈ tz1 w) ∨ j = .inl (.inr w) ∨ ∃ q : Fin K_hub × Fin H, (j = .inr (.inl q) ∨ j = .inr (.inr q)) ∧ w = (0, q.2)) := fun p hs hj => by
    have hok := tx.ok p j hj
    rcases tx.mem p j hj with ⟨i₀, e, ⟨x, hx, hi⟩ | hi⟩ | ⟨x, hx, e⟩ | ⟨q, hq, e⟩
    · exact ⟨(0, x), .inr (.inr ⟨p, p, hs, hok, hok, .inl rfl, .inl ⟨rfl, hx⟩⟩), .inl ⟨i₀, e, hi⟩⟩
    · exact ⟨_, .inr (.inr ⟨p, p, hs, hok, hok, .inl rfl, .inr rfl⟩), .inl ⟨i₀, e, hi⟩⟩
    · exact ⟨(0, x), .inr (.inr ⟨p, p, hs, hok, hok, .inl rfl, .inl ⟨rfl, hx⟩⟩), .inr (.inl e)⟩
    · have hq' : bigOK q.1 q.2 ∧ (q = p ∨ q ∈ hubRiv eHub p) := by
        rcases mem_insert.1 hq with rfl | hq
        exacts [⟨hok, .inl rfl⟩, ⟨(mem_filter.1 hq).2, .inr (mem_filter.1 hq).1⟩]
      exact ⟨(0, q.2), .inr (.inr ⟨p, q, hs, hok, hq'.1, hq'.2, .inl ⟨rfl, cl3_self _⟩⟩), .inr (.inr ⟨q, e, rfl⟩)⟩
  have own : ∀ w, Tch eHub bigOK g Zn cz z w → (∀ p ∈ hubLoc eHub w, Sees eHub g Zn z p) → j ∈ gamP cut eHub txB w → ∃ w, Tch eHub bigOK g Zn cz z w ∧
      ((∃ i₀, j = .inl (.inl i₀) ∧ i₀ ∈ tz1 w) ∨ j = .inl (.inr w) ∨ ∃ q : Fin K_hub × Fin H, (j = .inr (.inl q) ∨ j = .inr (.inr q)) ∧ w = (0, q.2)) := fun w hw hs hj => by
    rcases mem_gamP hj with h1 | h1 | ⟨p, hp, h1⟩
    · exact ⟨w, hw, .inl h1⟩
    · exact ⟨w, hw, .inr (.inl h1)⟩
    · exact hub p (hs p hp) h1
  have con : ∀ y, CtS g Zn z y → j ∈ gamC cut eHub txB g Zn cz y → ∃ w, Tch eHub bigOK g Zn cz z w ∧
      ((∃ i₀, j = .inl (.inl i₀) ∧ i₀ ∈ tz1 w) ∨ j = .inl (.inr w) ∨ ∃ q : Fin K_hub × Fin H, (j = .inr (.inl q) ∨ j = .inr (.inr q)) ∧ w = (0, q.2)) := fun y hy hj => by
    obtain ⟨-, ⟨hG, ⟨x, hx, h⟩ | ⟨d, hd, p, hp, h⟩⟩ | h | ⟨b, hb, h⟩⟩ := mem_gamC hj
    · exact own (0, x) (.inr (.inl ⟨y, hy, rfl, .inl ⟨hG, hx⟩⟩)) (fun p hp => .inr ⟨y, hy, hG, .inl ⟨x, hx, hp⟩⟩) h
    · exact hub p (.inr ⟨y, hy, hG, .inr ⟨d, hd, hp⟩⟩) h
    · refine own (0, y) (.inr (.inl ⟨y, hy, rfl, .inr (.inl rfl)⟩)) (fun p hp => ?_) h
      rcases hy with ⟨e, -⟩ | hy
      · exact .inl (e ▸ hp)
      · exact .inr ⟨y, .inr hy, ⟨_, hy.2⟩, .inl ⟨y, cl3_self y, hp⟩⟩
    · exact ⟨(0, b), .inr (.inl ⟨y, hy, rfl, .inr (.inr hb)⟩), .inr (.inl h)⟩
  rcases mem_txR_e h with h | ⟨h0, h⟩ | ⟨y₀, h3, hy, h | ⟨p, hp, h⟩⟩
  · exact own _ (.inl rfl) (fun p hp => .inl hp) h
  · exact con z.2 (.inl ⟨Prod.ext h0 rfl, (mem_gamC h).1⟩) h
  · exact con y₀ (.inr ⟨h3, hy⟩) h
  · exact hub p (.inl (by rwa [← h3] at hp)) h

/-- **Collisions.** -/
theorem txR_dis (tx : TxOK eHub bigOK txB) {c : Fin 4} {x d : Fin H} (hc : c ≠ 3)
    (h : ¬ Disjoint (txR cut eHub txB g Zn cz (c, x)) (txR cut eHub txB g Zn cz (3, d))) :
    (c = 0 ∧ ∃ d₀, g d₀ = some x ∧ g d = some x) ∨ ∃ w₁ w₂, Tch eHub bigOK g Zn cz (c, x) w₁ ∧ Tch eHub bigOK g Zn cz (3, d) w₂ ∧ ¬ Disjoint (tz1 w₁) (tz1 w₂) := by
  obtain ⟨i, h1, h2⟩ := not_disjoint_iff.1 h
  rcases i with (((j | y) | w) | d')
  · obtain ⟨w₁, m1, k1⟩ := cls_e tx h1
    obtain ⟨w₂, m2, k2⟩ := cls_e tx h2
    refine .inr ⟨w₁, w₂, m1, m2, ?_⟩
    have same : w₁ = w₂ → ¬ Disjoint (tz1 w₁) (tz1 w₂) := fun e => by
      obtain ⟨t, ht⟩ := tz1_nonempty w₁; exact not_disjoint_iff.2 ⟨t, ht, e ▸ ht⟩
    rcases k1 with ⟨i₁, e1, n1⟩ | e1 | ⟨q₁, e1, n1⟩ <;> rcases k2 with ⟨i₂, e2, n2⟩ | e2 | ⟨q₂, e2, n2⟩
    · rw [e1] at e2; cases e2; exact not_disjoint_iff.2 ⟨i₁, n1, n2⟩
    · rw [e1] at e2; cases e2
    · rw [e1] at e2; rcases e2 with e2 | e2 <;> cases e2
    · rw [e1] at e2; cases e2
    · rw [e1] at e2; cases e2; exact same rfl
    · rw [e1] at e2; rcases e2 with e2 | e2 <;> cases e2
    · rw [e2] at e1; rcases e1 with e1 | e1 <;> cases e1
    · rw [e2] at e1; rcases e1 with e1 | e1 <;> cases e1
    · refine same ?_
      rcases e1 with e1 | e1 <;> rw [e1] at e2 <;> rcases e2 with e2 | e2 <;> cases e2 <;> exact n1.trans n2.symm
  · rcases mem_txR_c h1 with ⟨e, h3⟩ | ⟨e, -⟩
    · cases e
      rcases mem_txR_c h2 with ⟨e, -⟩ | ⟨-, h4⟩
      · exact absurd (congrArg Prod.fst e) (show (3 : Fin 4) ≠ 0 by decide)
      · exact .inl ⟨rfl, d, h4, h4⟩
    · exact absurd e hc
  · exact absurd (congrArg Prod.fst ((mem_txR_b h1).trans (mem_txR_b h2).symm)) hc
  · exact absurd (congrArg Prod.fst (mem_txR_a h1)) hc

/-! ### Counting -/

theorem gamP_card (tx : TxOK eHub bigOK txB) (z : Fin 4 × Fin H) : (gamP cut eHub txB z).card ≤ 57 + 3*K_hub*(226 + 7*K_hub) := by
  have c1 : (if z.1 = 3 ∧ cut < z.2.1 then (∅ : Finset (IBig H K_hub)) else (tz1 z).image (Sum.inl ∘ Sum.inl)).card ≤ 56 := by
    split_ifs
    · simp
    · exact card_image_le.trans ((card_le_card_of_injOn Sum.inl (fun i hi => mem_coe.2 (fi_an hi).2) Sum.inl_injective.injOn).trans (tzN_card z))
  have c2 : (if z.1 = 0 then ({Sum.inl (Sum.inr z)} : Finset (IBig H K_hub)) else ∅).card ≤ 1 := by split_ifs <;> simp
  have c3 : ((hubLoc eHub z).biUnion txB).card ≤ 3*K_hub*(226 + 7*K_hub) :=
    (card_biUnion_le_card_mul _ _ _ fun p _ => tx.card p).trans (Nat.mul_le_mul_right _ (hubLoc_card eHub z))
  exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add c1 c2)) c3)

theorem cix_card (y : Fin H) : (coinIx cz y : Finset (IBig H K_hub)).card ≤ 1 := by unfold coinIx; cases cz y <;> simp

theorem gamC_card (tx : TxOK eHub bigOK txB) (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (y : Fin H) :
    (gamC cut eHub txB g Zn cz y).card ≤ 172 + 4*(3*K_hub*(226 + 7*K_hub)) := by
  obtain ⟨M, hM⟩ : ∃ M, M = 3*K_hub*(226 + 7*K_hub) := ⟨_, rfl⟩
  have cP := gamP_card (cut := cut) tx
  rw [← hM] at cP ⊢
  have cx := cix_card (K_hub := K_hub) (cz := cz) y
  unfold gamC; split_ifs with h h'
  · obtain ⟨d, hd⟩ := h
    rw [show (univ.filter fun d' => g d' = some y) = {d} from ext fun d' => by simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact ⟨fun h => hg d' d y h hd, fun h => h ▸ hd⟩, singleton_biUnion]
    have c3 : ((hubLoc eHub (3, d)).biUnion txB).card ≤ M := by
      rw [hM]; exact (card_biUnion_le_card_mul _ _ _ fun p _ => tx.card p).trans (Nat.mul_le_mul_right _ (hubLoc_card eHub (3, d)))
    have c4 : ((cl3 y).biUnion fun x => gamP cut eHub txB (0, x)).card ≤ 3*(57 + M) := (card_biUnion_le_card_mul _ _ _ fun x _ => cP (0, x)).trans (Nat.mul_le_mul_right _ (cl3_card y))
    exact (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add c4 c3)) cx).trans (by omega))
  · exact (card_union_le _ _).trans ((Nat.add_le_add (cP (0, y)) cx).trans (by omega))
  · simp

theorem txR_card (tx : TxOK eHub bigOK txB) (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (z : Fin 4 × Fin H) :
    (txR cut eHub txB g Zn cz z).card ≤ 7000*(K_hub+1)^2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = 3*K_hub*(226 + 7*K_hub) := ⟨_, rfl⟩
  have cP := gamP_card (cut := cut) tx z
  have cC := gamC_card (cut := cut) (Zn := Zn) (cz := cz) tx hg
  rw [← hM] at cP cC
  have hB : 404 + 9*M ≤ 7000*(K_hub+1)^2 := by rw [hM]; nlinarith
  have c1 : (gam1 cut eHub txB g Zn cz z).card ≤ 230 + 5*M := by
    unfold gam1; split_ifs
    · simp
    · refine (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans cP) ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (cC z.2)) (card_singleton _).le))).trans (by omega))
    · refine (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans cP) card_empty.le).trans (by omega))
  have c2 : ((tzC cut eHub txB g Zn cz z).image (Sum.inl : _ → IC2 H K_hub)).card ≤ 231 + 5*M :=
    card_image_le.trans ((card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans c1) (card_singleton _).le).trans (by omega)))
  have c3 (y : Fin H) : ((gamC cut eHub txB g Zn cz y).image (Sum.inl : _ → ICt H K_hub) ∪ {Sum.inr y}).card ≤ 173 + 4*M :=
    (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans (cC y)) (card_singleton _).le).trans (by omega))
  unfold txR; split_ifs with h1 h2
  · exact (card_union_le _ _).trans ((Nat.add_le_add c2 (card_image_le.trans (c3 z.2))).trans (by omega))
  · obtain ⟨y₀, hy⟩ := Option.isSome_iff_exists.1 h2.2
    rw [gam2_some hy]
    have c4 : ((hubLoc eHub (3, z.2)).biUnion txB).card ≤ M := by
      rw [hM]; exact (card_biUnion_le_card_mul _ _ _ fun p _ => tx.card p).trans (Nat.mul_le_mul_right _ (hubLoc_card eHub (3, z.2)))
    exact (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (c3 y₀)) (card_image_le.trans c4)))) (card_singleton _).le).trans (by omega))
  · exact c2.trans (by omega)

theorem hubLoc_eq (hd : ∀ a y, bigOK a y → hubDist (eHub a) y < H) {z : Fin 4 × Fin H} {p : Fin K_hub × Fin H} (hok : bigOK p.1 p.2) (h : p ∈ hubLoc eHub z) :
    (z.1 = 0 ∧ z.2 ∈ cl3 p.2) ∨ z = (3, hubD eHub p) := by
  unfold hubLoc at h; split_ifs at h with h0 h3
  · exact .inl ⟨h0, (mem_filter.1 h).2⟩
  · refine .inr (Prod.ext h3 (Fin.ext ?_))
    show z.2.1 = hubDist (eHub p.1) p.2 % H
    rw [Nat.mod_eq_of_lt (hd _ _ hok)]; exact (mem_filter.1 h).2.symm
  · exact absurd h (not_mem_empty _)

theorem gamP_few (tx : TxOK eHub bigOK txB) (hd : ∀ a y, bigOK a y → hubDist (eHub a) y < H) (j : IBig H K_hub) :
    (univ.filter fun z : Fin 4 × Fin H => j ∈ gamP cut eHub txB z).card ≤ 57 + 2800*(K_hub+1)^2 := by
  have hsub : (univ.filter fun z : Fin 4 × Fin H => j ∈ gamP cut eHub txB z) ⊆
      ((univ.filter fun z : Fin 4 × Fin H => ∃ i₀, j = .inl (.inl i₀) ∧ i₀ ∈ tz1 z) ∪ (univ.filter fun z : Fin 4 × Fin H => j = .inl (.inr z))) ∪
      (univ.filter fun p : Fin K_hub × Fin H => j ∈ txB p).biUnion fun p => insert (3, hubD eHub p) ((cl3 p.2).image fun x => (0, x)) := fun z hz => by
    rcases mem_gamP (mem_filter.1 hz).2 with h | h | ⟨p, hp, h⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
    · refine mem_union_right _ (mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_univ _, h⟩, ?_⟩)
      rcases hubLoc_eq hd (tx.ok p j h) hp with ⟨e, h1⟩ | e
      · exact mem_insert_of_mem (mem_image.2 ⟨z.2, h1, Prod.ext e.symm rfl⟩)
      · rw [e]; exact mem_insert_self _ _
  have h1 : (univ.filter fun z : Fin 4 × Fin H => ∃ i₀, j = .inl (.inl i₀) ∧ i₀ ∈ tz1 z).card ≤ 56 := by
    by_cases h : ∃ i₀ : Tr1 H, j = .inl (.inl i₀)
    · obtain ⟨i₀, rfl⟩ := h
      refine (card_le_card fun z hz => ?_).trans (tzN_few (.inl i₀))
      obtain ⟨-, i₁, e, h2⟩ := mem_filter.1 hz; cases e
      exact mem_filter.2 ⟨mem_univ _, (fi_an h2).2⟩
    · rw [filter_eq_empty_iff.2 fun z _ ⟨i₀, e, _⟩ => h ⟨i₀, e⟩]; simp
  have h2 : (univ.filter fun z : Fin 4 × Fin H => j = .inl (.inr z)).card ≤ 1 := card_le_one.2 fun a ha b hb => by
    have e := (mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2; cases e; rfl
  have h3 : ((univ.filter fun p : Fin K_hub × Fin H => j ∈ txB p).biUnion fun p => (insert (3, hubD eHub p) ((cl3 p.2).image fun x => (0, x)) : Finset (Fin 4 × Fin H))).card ≤ 700*(K_hub+1)^2*4 :=
    (card_biUnion_le_card_mul _ _ 4 fun p _ => (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (cl3_card p.2)) 1)).trans (Nat.mul_le_mul_right 4 (tx.few j))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3).trans (by omega)))

theorem gamC_few (tx : TxOK eHub bigOK txB) (hd : ∀ a y, bigOK a y → hubDist (eHub a) y < H) {Mc : ℕ} (hMc : ∀ b, (univ.filter fun y : Fin H => cz y = some b).card ≤ Mc) (j : IBig H K_hub) :
    (univ.filter fun y : Fin H => j ∈ gamC cut eHub txB g Zn cz y).card ≤ 171 + 9100*(K_hub+1)^2 + Mc := by
  have hsub : (univ.filter fun y : Fin H => j ∈ gamC cut eHub txB g Zn cz y) ⊆
      ((univ.filter fun z : Fin 4 × Fin H => j ∈ gamP cut eHub txB z).biUnion fun z => univ.filter fun y : Fin H => z.2 ∈ cl3 y) ∪
      (univ.filter fun p : Fin K_hub × Fin H => j ∈ txB p).biUnion (fun p => (g (hubD eHub p)).toFinset) ∪ univ.filter fun y : Fin H => ∃ b, cz y = some b ∧ j = .inl (.inr (0, b)) := fun y hy => by
    obtain ⟨-, ⟨-, ⟨x, hx, h⟩ | ⟨d, h1, p, hp, h⟩⟩ | h | h⟩ := mem_gamC (mem_filter.1 hy).2
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨(0, x), mem_filter.2 ⟨mem_univ _, h⟩, mem_filter.2 ⟨mem_univ _, hx⟩⟩))
    · refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_univ _, h⟩, ?_⟩))
      rcases hubLoc_eq hd (tx.ok p j h) hp with ⟨e, -⟩ | e
      · exact absurd e (show (3 : Fin 4) ≠ 0 by decide)
      · rw [← (Prod.mk.inj e).2, h1]; simp
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨(0, y), mem_filter.2 ⟨mem_univ _, h⟩, mem_filter.2 ⟨mem_univ _, cl3_self y⟩⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
  have h1 := (card_biUnion_le_card_mul (univ.filter fun z : Fin 4 × Fin H => j ∈ gamP cut eHub txB z) (fun z => univ.filter fun y : Fin H => z.2 ∈ cl3 y) 3 fun z _ => cl3_inv z.2).trans (Nat.mul_le_mul_right 3 (gamP_few (cut := cut) tx hd j))
  have h2 : ((univ.filter fun p : Fin K_hub × Fin H => j ∈ txB p).biUnion fun p => (g (hubD eHub p)).toFinset).card ≤ 700*(K_hub+1)^2 :=
    (card_biUnion_le_card_mul _ _ 1 fun p _ => by cases g (hubD eHub p) <;> simp).trans (by rw [mul_one]; exact tx.few j)
  have h3 : (univ.filter fun y : Fin H => ∃ b, cz y = some b ∧ j = .inl (.inr (0, b))).card ≤ Mc := by
    by_cases hj : ∃ b, j = .inl (.inr (0, b))
    · obtain ⟨b, rfl⟩ := hj
      refine (card_le_card fun y hy => ?_).trans (hMc b)
      obtain ⟨b', h4, h5⟩ := (mem_filter.1 hy).2
      cases h5; exact mem_filter.2 ⟨mem_univ _, h4⟩
    · rw [filter_eq_empty_iff.2 fun y _ ⟨b, _, e⟩ => hj ⟨b, e⟩]; simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3).trans (by omega)))

theorem txR_few (tx : TxOK eHub bigOK txB) (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (hd : ∀ a y, bigOK a y → hubDist (eHub a) y < H) {Mc : ℕ} (hMc : ∀ b, (univ.filter fun y : Fin H => cz y = some b).card ≤ Mc) (i : IC2 H K_hub) :
    (univ.filter fun z : Fin 4 × Fin H => i ∈ txR cut eHub txB g Zn cz z).card ≤ 23000*(K_hub+1)^2 + 2*Mc := by
  have K1 : 1 ≤ (K_hub+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hG : ∀ S : Finset (Fin H), (univ.filter fun z : Fin 4 × Fin H => ∃ y₀, z.1 = 3 ∧ g z.2 = some y₀ ∧ y₀ ∈ S).card ≤ S.card := fun S =>
    card_le_card_of_injOn (fun z => (g z.2).getD z.2)
      (fun z hz => by obtain ⟨y₀, _, h1, hS⟩ := (mem_filter.1 (mem_coe.1 hz)).2; dsimp only; rw [h1]; exact mem_coe.2 hS)
      fun z₁ h₁ z₂ h₂ e => by
        obtain ⟨y₁, c₁, g₁, _⟩ := (mem_filter.1 (mem_coe.1 h₁)).2
        obtain ⟨y₂, c₂, g₂, _⟩ := (mem_filter.1 (mem_coe.1 h₂)).2
        dsimp only at e; rw [g₁, g₂] at e; obtain rfl : y₁ = y₂ := e
        exact Prod.ext (c₁.trans c₂.symm) (hg z₁.2 z₂.2 y₁ g₁ g₂)
  rcases i with (((j | y) | w) | d)
  · have hsub : (univ.filter fun z : Fin 4 × Fin H => (.inl (.inl (.inl j)) : IC2 H K_hub) ∈ txR cut eHub txB g Zn cz z) ⊆
        ((univ.filter fun z : Fin 4 × Fin H => j ∈ gamP cut eHub txB z) ∪ (univ.filter fun y : Fin H => j ∈ gamC cut eHub txB g Zn cz y).image fun y => ((0 : Fin 4), y)) ∪
        ((univ.filter fun z : Fin 4 × Fin H => ∃ y₀, z.1 = 3 ∧ g z.2 = some y₀ ∧ y₀ ∈ univ.filter fun y : Fin H => j ∈ gamC cut eHub txB g Zn cz y) ∪
          (univ.filter fun p : Fin K_hub × Fin H => j ∈ txB p).image fun p => ((3 : Fin 4), hubD eHub p)) := fun z hz => by
      rcases mem_txR_e (mem_filter.1 hz).2 with h | ⟨h0, h⟩ | ⟨y₀, h3, hy, h | ⟨p, hp, h⟩⟩
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨z.2, mem_filter.2 ⟨mem_univ _, h⟩, Prod.ext h0.symm rfl⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, y₀, h3, hy, mem_filter.2 ⟨mem_univ _, h⟩⟩))
      · refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨p, mem_filter.2 ⟨mem_univ _, h⟩, ?_⟩))
        rcases hubLoc_eq hd (tx.ok p j h) hp with ⟨e, -⟩ | e
        · exact absurd e (show (3 : Fin 4) ≠ 0 by decide)
        · exact e.symm.trans (Prod.ext h3.symm rfl)
    have c1 := gamP_few (cut := cut) tx hd j
    have c2 := gamC_few (cut := cut) (g := g) (Zn := Zn) tx hd hMc j
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add c1 (card_image_le.trans c2))) ((card_union_le _ _).trans (Nat.add_le_add ((hG _).trans c2) (card_image_le.trans (tx.few j))))).trans (by omega)))
  · refine (card_le_card (t := {(0, y)} ∪ univ.filter fun z : Fin 4 × Fin H => ∃ y₀, z.1 = 3 ∧ g z.2 = some y₀ ∧ y₀ ∈ ({y} : Finset (Fin H))) fun z hz => ?_).trans ((card_union_le _ _).trans ((Nat.add_le_add (card_singleton _).le ((hG {y}).trans (card_singleton _).le)).trans (by omega)))
    rcases mem_txR_c (mem_filter.1 hz).2 with ⟨e, -⟩ | ⟨h3, hy⟩
    · exact mem_union_left _ (mem_singleton.2 e)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, y, h3, hy, mem_singleton_self _⟩)
  · exact (card_le_card (t := {w}) fun z hz => mem_singleton.2 (mem_txR_b (mem_filter.1 hz).2)).trans ((card_singleton _).le.trans (by omega))
  · exact (card_le_card (t := {(3, d)}) fun z hz => mem_singleton.2 (mem_txR_a (mem_filter.1 hz).2)).trans ((card_singleton _).le.trans (by omega))

end LargeTrees.LongChains
