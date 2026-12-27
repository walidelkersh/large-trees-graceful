import LargeTrees.LongChains.Class4.RowsWithContacts
import LargeTrees.LongChains.Hubs.ColouringForLoads
import LargeTrees.LongChains.Hubs.RowsAndBundles

/-!
# Class 4: the colouring at one outcome

`colH`: colour of a slot at the outcome `y`: main rows and bundles (`none`), reserve (`some none`), public colours (`some (some k)`). **`colH_core`**: it satisfies `PalCore`, so `LongChains/Class4/RowsWithContacts` and `LongChains/Class4/LabelRest` apply. `rep_colH`: repair lists.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- Colour of a slot at the outcome `y`. -/
def colH {H Kh : ℕ} {K I A : Type} (eHub : Fin Kh → ℤ) (co : Fin 4 × Fin H → (I → A) → Option (Option K)) (sel : Fin Kh × Fin H → (I → A) → Prop) (av : Fin 4 × Fin H → (I → A) → Prop) (y : I → A) (z : Fin 4 × Fin H) : Option (Option (Option K)) :=
  if av z y ∨ ∃ p ∈ bunLoc eHub z, sel p y then some none else (co z y).map some

section
variable {H Kh cut : ℕ} {q : ℝ} {K : Type} {rsvP : Fin H → ℝ} {aPub : Fin 4 × Fin H → K → ℝ} {aMain : Fin 4 × Fin H → ℝ} {C : K → Prop} {g cz : Fin H → Option (Fin H)} {Mc : ℕ} {eHub : Fin Kh → ℤ} {bigOK : Fin Kh → Fin H → Prop} {tBig : Fin Kh × Fin H → ℝ}
  {A₀ A : Type} [Fintype A₀] [Fintype A] {P₀ : Tr2 H → Law A₀} {base : (Tr2 H → A₀) → Completion.Draw H → Completion.Hue} {cr : Fin 4 × Fin H → (Tr2 H → A₀) → Option Unit} {P : IC2 H Kh → Law A} {pj : (IC2 H Kh → A) → (Tr2 H → A₀)}
  {co : Fin 4 × Fin H → (IC2 H Kh → A) → Option (Option K)} {sel : Fin Kh × Fin H → (IC2 H Kh → A) → Prop} {av : Fin 4 × Fin H → (IC2 H Kh → A) → Prop} {txB : Fin Kh × Fin H → Finset (IC2 H Kh)} {tx0 : Fin 4 × Fin H → Finset (IC2 H Kh)}
  (pal : HPal cut q rsvP aPub aMain C g cz Mc eHub bigOK tBig P₀ base cr P pj co sel av txB tx0) (hOK : ∀ a y, bigOK a y → hubDist (eHub a) y < H) {y : IC2 H Kh → A}

include pal hOK in
theorem colH_free {z : Fin 4 × Fin H} (h : av z y ∨ ∃ p ∈ bunLoc eHub z, sel p y) : co z y = none := by
  rcases h with h | ⟨p, hp, h⟩
  · exact (pal.avs z y h).1
  · obtain ⟨g1, -, g3, -, g4, -⟩ := pal.seo p y h
    rcases mem_loc.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : z = (1, p.2) := Prod.ext h1 h2.symm; exact g4
    · obtain rfl : z = (3, hubD eHub p) := Prod.ext h1 (Fin.ext (h2.symm.trans (Nat.mod_eq_of_lt (hOK _ _ g1)).symm)); exact g3

include pal hOK in
theorem colH_pub {z : Fin 4 × Fin H} {o : Option K} (h : co z y = some o) : colH eHub co sel av y z = some (some o) := by
  unfold colH
  rw [if_neg (fun h2 => by rw [colH_free pal hOK h2] at h; cases h), h]; rfl

omit [Fintype A] in
theorem colH_main {z : Fin 4 × Fin H} (h : av z y ∨ ∃ p ∈ bunLoc eHub z, sel p y) : colH eHub co sel av y z = some none := if_pos h

omit [Fintype A] in
theorem colH_cases {z : Fin 4 × Fin H} {k} (h : colH eHub co sel av y z = some k) : (av z y ∨ ∃ p ∈ bunLoc eHub z, sel p y) ∨ ∃ o, co z y = some o := by
  unfold colH at h
  split_ifs at h with h1
  · exact .inl h1
  · rcases h2 : co z y with _ | o
    · rw [h2] at h; cases h
    · exact .inr ⟨o, rfl⟩

include pal hOK in
/-- **The colouring at one outcome.** -/
theorem colH_core (hV : ∀ a y, bigOK a y → Val H y) : PalCore (I := Fin 4 × Fin H) (A := Bool) cut (fun _ => base (pj y)) (fun z _ => colH eHub co sel av y z) := by
  have hD {p : Fin Kh × Fin H} (h : bigOK p.1 p.2) : (hubD eHub p).1 = hubDist (eHub p.1) p.2 := Nat.mod_eq_of_lt (hOK _ _ h)
  have occ {z : Fin 4 × Fin H} {k} (hz : z.1 ≠ 3) (h : colH eHub co sel av y z = some k) : (∃ o, co z y = some o) ∨ av z y ∨ ∃ p, z = (1, p.2) ∧ sel p y := by
    rcases colH_cases h with (h | ⟨p, hp, h⟩) | h
    · exact .inr (.inl h)
    · rcases mem_loc.1 hp with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact .inr (.inr ⟨p, Prod.ext h1 h2.symm, h⟩)
      · exact absurd h1 hz
    · exact .inl h
  refine ⟨fun x k ω h => ?_, fun x k ω h => ?_, fun x k ω h => ?_, fun d k ω h hd => ?_, fun z z' k k' ω n n' hne h h' => pal.dis z z' y n n' hne (occ n h) (occ n' h')⟩
  · rcases colH_cases h with (h | ⟨p, hp, h⟩) | ⟨o, h⟩
    · exact ((pal.avs _ y h).2.1 rfl).1
    · rcases mem_loc.1 hp with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 (show ¬ (0 : Fin 4) = 1 by decide)
      · exact absurd h1 (show ¬ (0 : Fin 4) = 3 by decide)
    · exact pal.palX.col0 x o y h
  · rcases colH_cases h with (h | ⟨p, hp, h⟩) | ⟨o, h⟩
    · exact (pal.avs _ y h).2.2.1 rfl
    · obtain ⟨g1, g2, -⟩ := pal.seo p y h
      rcases mem_loc.1 hp with ⟨_, h3⟩ | ⟨h1, _⟩
      · obtain rfl : p.2 = x := h3
        exact ⟨hV _ _ g1, fun y' h4 => (g2 y' (mem_filter.2 ⟨mem_univ _, h4⟩)).2.2⟩
      · exact absurd h1 (show ¬ (1 : Fin 4) = 3 by decide)
    · exact pal.palX.col1 x o y h
  · rcases colH_cases h with (h | ⟨p, hp, h⟩) | ⟨o, h⟩
    · exact (pal.avs _ y h).2.2.2.1 rfl
    · rcases mem_loc.1 hp with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 (show ¬ (2 : Fin 4) = 1 by decide)
      · exact absurd h1 (show ¬ (2 : Fin 4) = 3 by decide)
    · exact pal.palX.col2 x o y h
  · rcases colH_cases h with (h | ⟨p, hp, h⟩) | ⟨o, h⟩
    · exact ((pal.avs _ y h).2.2.2.2 rfl).1 hd
    · obtain ⟨g1, -, -, h2, -⟩ := pal.seo p y h
      rcases mem_loc.1 hp with ⟨h1, _⟩ | ⟨_, h3⟩
      · exact absurd h1 (show ¬ (3 : Fin 4) = 1 by decide)
      · have h4 : hubD eHub p = d := Fin.ext ((hD g1).trans h3)
        rw [h4] at h2; exact h2 hd
    · exact pal.palX.col3 d o y h hd

include pal in
/-- **Labels next to a placed contact** with the same coin are free for the main rows, not reserved, and in no other gadget. -/
theorem colH_rcv {d v : Fin H} (hd : g d = some v) {k : K} (hk : C k) (h : co (0, v) y = some (some k)) {x : Fin H} (hx : x ∈ cl3 v) :
    base (pj y) (false, x) = 2 ∧ colH eHub co sel av y (0, x) ≠ some (some none) ∧ (cz x = cz v → colH eHub co sel av y (0, x) ≠ some none) ∧ ∀ x', x ∈ cl3 x' → colH eHub co sel av y (1, x') = none := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pal.rcv d v hd k hk y h x hx
  have n0 (p) : p ∉ bunLoc eHub ((0 : Fin 4), x) := fun hp => (mem_loc.1 hp).elim (fun h => absurd h.1 (show ¬ (0 : Fin 4) = 1 by decide)) fun h => absurd h.1 (show ¬ (0 : Fin 4) = 3 by decide)
  refine ⟨h1, fun h' => ?_, fun hc h' => ?_, fun x' hx' => ?_⟩
  · unfold colH at h'; split_ifs at h' with h6
    · cases h'
    · rcases h7 : co (0, x) y with _ | o <;> rw [h7] at h' <;> cases h'; exact h2 h7
  · unfold colH at h'; split_ifs at h' with h6
    · exact h6.elim (h3 hc) fun ⟨p, hp, _⟩ => n0 p hp
    · rcases h7 : co (0, x) y with _ | o <;> rw [h7] at h' <;> cases h'
  · unfold colH; rw [if_neg, (h5 x' hx').1]
    · rfl
    · rintro (h6 | ⟨p, hp, h6⟩)
      · exact (h5 x' hx').2 h6
      · rcases mem_loc.1 hp with ⟨-, h7⟩ | ⟨h7, -⟩
        · exact h4 p (by rw [show p.2 = x' from h7]; exact hx') h6
        · exact absurd h7 (show ¬ (1 : Fin 4) = 3 by decide)

include pal hOK in
/-- Repair lists at the outcome. -/
theorem rep_colH {h x : ℕ} (hr : RepOk cr () h x (pj y)) (ω : Fin 4 × Fin H → Bool) : RepOk (fun z (_ : Fin 4 × Fin H → Bool) => colH eHub co sel av y z) (some none) h x ω := by
  obtain ⟨z, z', h1, h2, h3, h4⟩ := hr
  exact ⟨z, z', h1, h2, colH_pub pal hOK ((pal.res _ y).2 ⟨rfl, h3⟩), colH_pub pal hOK ((pal.res _ y).2 ⟨rfl, h4⟩)⟩
end
end LargeTrees.LongChains
