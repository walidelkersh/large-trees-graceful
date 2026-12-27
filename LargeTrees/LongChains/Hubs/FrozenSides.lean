import Mathlib

/-!
# Class 4: which frozen units are low

`P`: contact sites, all at even depth `ev` of the frozen forest; `Hs`: the other hubs; `w₀`: first site, if it is a unit; `Xt`: units at the vertices of `X`.
**`frz_sides`**: sites, hubs, `w₀` and the parents of hubs of odd depth are low (`Z`: the last ones and `Hs`); the parents of sites and hubs that are not low already are high; units of `Xt` are low otherwise, all other units take the side opposite to their parent, or the side that makes the link to a constant long.
No link joins two high units, and only `|Xt| + 6 (|P| + |Hs|) + 1` links are short.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {Θ : Type}

/-- Two-colouring from the top: `F₀` fixes some colours, all other units differ from their parent. -/
theorem col_ex (up : Θ → Option (ℤ ⊕ Θ)) (rk : Θ → ℕ) (hr : ∀ i j, up i = some (.inr j) → rk j < rk i) (F₀ : Θ → Option Bool) (r₀ : Θ → Bool) :
    ∃ c : Θ → Bool, (∀ i b, F₀ i = some b → c i = b) ∧ (∀ i j, F₀ i = none → up i = some (.inr j) → c i = !c j) ∧ ∀ i, F₀ i = none → (∀ j, up i ≠ some (.inr j)) → c i = r₀ i := by
  let R : ∀ i : Θ, (∀ j, rk j < rk i → Bool) → Bool := fun i ih => (F₀ i).elim (if h : ∃ j, up i = some (.inr j) then !(ih h.choose (hr _ _ h.choose_spec)) else r₀ i) id
  let c : Θ → Bool := (measure rk).wf.fix R
  have hc : ∀ i, c i = R i fun j _ => c j := fun i => (measure rk).wf.fix_eq R i
  refine ⟨c, fun i b h => ?_, fun i j h h' => ?_, fun i h h' => ?_⟩
  · rw [hc]; show (F₀ i).elim _ id = b; rw [h]; rfl
  · rw [hc]; show (F₀ i).elim _ id = _
    have ex : ∃ j, up i = some (.inr j) := ⟨j, h'⟩
    have e : ex.choose = j := Sum.inr.inj (Option.some.inj (ex.choose_spec.symm.trans h'))
    rw [h]; show (if h : ∃ j, up i = some (.inr j) then !(c h.choose) else r₀ i) = _
    rw [dif_pos ex, e]
  · rw [hc]; show (F₀ i).elim _ id = _
    rw [h]; show (if h : ∃ j, up i = some (.inr j) then !(c h.choose) else r₀ i) = _
    rw [dif_neg fun ⟨j, h⟩ => h' j h]

theorem frz_sides [Fintype Θ] (up : Θ → Option (ℤ ⊕ Θ)) (rk : Θ → ℕ) (hr : ∀ i j, up i = some (.inr j) → rk j < rk i) (N : ℕ) (ev Xt P Hs w₀ : Θ → Prop) (hev : ∀ i j, up i = some (.inr j) → (ev i ↔ ¬ ev j))
    (hPe : ∀ i, P i → ev i) (hPH : ∀ i, P i → ¬ Hs i) (hwP : ∀ i, w₀ i → ¬ P i ∧ ¬ Hs i) (hu : ∀ i j, w₀ i → w₀ j → i = j) :
    ∃ lw Z : Θ → Prop, (∀ i, w₀ i → lw i) ∧ (∀ i, P i → lw i ∧ ¬ w₀ i) ∧ (∀ i, Z i → lw i ∧ ¬ w₀ i ∧ ¬ P i) ∧ (∀ i, Hs i → Z i) ∧ (∀ i, Z i → Hs i ∨ ∃ w, Hs w ∧ up w = some (.inr i)) ∧
      (∀ i j, up i = some (.inr j) → ¬ w₀ i → ¬ w₀ j → lw i ∨ lw j) ∧ (∀ i j, up i = some (.inr j) → ¬ w₀ j → P i ∨ Z i → ¬ lw j ∨ P j ∨ Z j) ∧ (∀ i j, up i = some (.inr j) → P i → ¬ P j) ∧ (∀ i, Xt i → ev i → lw i) ∧
      (univ.filter fun i => (lw i ∧ ∃ j, up i = some (.inr j) ∧ lw j) ∨ ∃ c, up i = some (.inl c) ∧ (lw i ↔ c ≤ N)).card ≤ (univ.filter Xt).card + 6*((univ.filter P).card + (univ.filter Hs).card) + 1 := by
  let U : Θ → Prop := fun u => ¬ w₀ u ∧ ¬ P u ∧ ¬ Hs u ∧ ∃ w, Hs w ∧ ¬ ev w ∧ up w = some (.inr u)
  let pre : Θ → Prop := fun i => P i ∨ Hs i ∨ U i
  let B : Θ → Prop := fun u => ¬ w₀ u ∧ ¬ pre u ∧ ∃ w, pre w ∧ up w = some (.inr u)
  let R : Θ → Prop := fun y => ∃ u, B u ∧ up u = some (.inr y)
  have uev : ∀ u, U u → ev u := fun u ⟨_, _, _, w, _, h1, h2⟩ => by_contra fun h => h1 ((hev w u h2).2 h)
  have bev : ∀ u, B u → ¬ ev u := fun u ⟨h1, h2, w, h3, h4⟩ => by
    refine (hev w u h4).1 (by_contra fun h => ?_)
    rcases h3 with h3 | h3 | h3
    · exact h (hPe w h3)
    · exact h2 (.inr (.inr ⟨h1, fun g => h2 (.inl g), fun g => h2 (.inr (.inl g)), w, h3, h, h4⟩))
    · exact h (uev w h3)
  have rev : ∀ y, R y → ev y := fun y ⟨u, h1, h2⟩ => by_contra fun h => bev u h1 ((hev u y h2).2 h)
  obtain ⟨c, c1, c2, c3⟩ := col_ex up rk hr (fun i => if w₀ i ∨ pre i then some true else if B i then some false else if Xt i ∨ R i then some true else none) (fun i => if ∃ c : ℤ, up i = some (.inl c) ∧ c ≤ N then false else true)
  have cp : ∀ i, w₀ i ∨ pre i → c i = true := fun i h => c1 i true (if_pos h)
  have cB : ∀ i, B i → c i = false := fun i h => c1 i false (by rw [if_neg (not_or.2 ⟨h.1, h.2.1⟩), if_pos h])
  have cX : ∀ i, ¬ B i → Xt i ∨ R i → c i = true := fun i h h' => by
    by_cases g : w₀ i ∨ pre i
    · exact cp i g
    · exact c1 i true (by rw [if_neg g, if_neg h, if_pos h'])
  have ot : ∀ i, w₀ i ∨ pre i ∨ B i ∨ Xt i ∨ R i ∨ (if w₀ i ∨ pre i then some true else if B i then some false else if Xt i ∨ R i then some true else none) = none := fun i => by
    by_cases g1 : w₀ i ∨ pre i
    · rcases g1 with g | g
      · exact .inl g
      · exact .inr (.inl g)
    by_cases g2 : B i
    · exact .inr (.inr (.inl g2))
    by_cases g3 : Xt i ∨ R i
    · rcases g3 with g | g
      · exact .inr (.inr (.inr (.inl g)))
      · exact .inr (.inr (.inr (.inr (.inl g))))
    · exact .inr (.inr (.inr (.inr (.inr (by rw [if_neg g1, if_neg g2, if_neg g3])))))
  refine ⟨fun i => c i = true, fun i => Hs i ∨ U i, fun i h => cp i (.inl h), fun i h => ⟨cp i (.inr (.inl h)), fun g => (hwP i g).1 h⟩, fun i h => ⟨cp i (.inr (.inr h)), ?_, ?_⟩, fun i h => .inl h, fun i h => ?_, fun i j h hi hj => ?_, fun i j h hj hp => ?_, fun i j h h1 h2 => ?_, fun i h h' => cX i (fun g => bev i g h') (.inl h), ?_⟩
  · rcases h with h | h
    · exact fun g => (hwP i g).2 h
    · exact h.1
  · rcases h with h | h
    · exact fun g => hPH i g h
    · exact h.2.1
  · rcases h with h | ⟨-, -, -, w, h1, -, h2⟩
    · exact .inl h
    · exact .inr ⟨w, h1, h2⟩
  · -- no link with two high ends
    dsimp only
    rcases ot i with g | g | g | g | g | g
    · exact absurd g hi
    · exact .inl (cp i (.inr g))
    · refine .inr ?_
      by_cases gj : B j
      · exact absurd (by_contra fun h' => bev i g ((hev i j h).2 h')) (bev j gj)
      · exact cX j gj (.inr ⟨i, g, h⟩)
    · by_cases gi : B i
      · refine .inr ?_
        by_cases gj : B j
        · exact absurd (by_contra fun h' => bev i gi ((hev i j h).2 h')) (bev j gj)
        · exact cX j gj (.inr ⟨i, gi, h⟩)
      · exact .inl (cX i gi (.inl g))
    · exact .inl (cX i (fun h' => bev i h' (rev i g)) (.inr g))
    · have := c2 i j g h
      rcases hc : c j with _ | _
      · rw [hc] at this; exact .inl this
      · exact .inr rfl
  · by_cases g : pre j
    · exact .inr g
    · refine .inl fun h' => ?_
      have : c j = false := cB j ⟨hj, g, i, hp, h⟩
      have h' : c j = true := h'
      rw [this] at h'; exact absurd h' (by decide)
  · exact ((hev i j h).1 (hPe i h1)) (hPe j h2)
  · -- short links
    obtain ⟨pf, hpf⟩ : ∃ pf : Θ → Θ, pf = fun i => (up i).elim i (Sum.elim (fun _ => i) id) := ⟨_, rfl⟩
    have pf_i : ∀ {i j}, up i = some (.inr j) → pf i = j := fun {i j} h => by rw [hpf]; dsimp only; rw [h]; rfl
    have nU : (univ.filter U).card ≤ (univ.filter Hs).card := (card_le_card fun u hu => by
      obtain ⟨-, -, -, w, h1, -, h2⟩ := (mem_filter.1 hu).2
      exact mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, h1⟩, pf_i h2⟩).trans (card_image_le (f := pf))
    have npre : (univ.filter pre).card ≤ (univ.filter P).card + 2*(univ.filter Hs).card := by
      have h1 : univ.filter pre ⊆ univ.filter P ∪ (univ.filter Hs ∪ univ.filter U) := fun i hi => by
        simp only [mem_union, mem_filter, mem_univ, true_and]; exact (mem_filter.1 hi).2
      have := card_le_card h1; have := card_union_le (univ.filter P) (univ.filter Hs ∪ univ.filter U); have := card_union_le (univ.filter Hs) (univ.filter U); omega
    have nB : (univ.filter B).card ≤ (univ.filter pre).card := (card_le_card fun u hu => by
      obtain ⟨-, -, w, h1, h2⟩ := (mem_filter.1 hu).2
      exact mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, h1⟩, pf_i h2⟩).trans (card_image_le (f := pf))
    have nR : (univ.filter R).card ≤ (univ.filter B).card := (card_le_card fun u hu => by
      obtain ⟨w, h1, h2⟩ := (mem_filter.1 hu).2
      exact mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, h1⟩, pf_i h2⟩).trans (card_image_le (f := pf))
    have nw : (univ.filter w₀).card ≤ 1 := card_le_one.2 fun i hi j hj => hu i j (mem_filter.1 hi).2 (mem_filter.1 hj).2
    have sub : (univ.filter fun i => (c i = true ∧ ∃ j, up i = some (.inr j) ∧ c j = true) ∨ ∃ d, up i = some (.inl d) ∧ (c i = true ↔ d ≤ N)) ⊆ univ.filter w₀ ∪ (univ.filter pre ∪ (univ.filter B ∪ (univ.filter Xt ∪ univ.filter R))) := fun i hi => by
      simp only [mem_union, mem_filter, mem_univ, true_and]
      rcases ot i with g | g | g | g | g | g
      · exact .inl g
      · exact .inr (.inl g)
      · exact .inr (.inr (.inl g))
      · exact .inr (.inr (.inr (.inl g)))
      · exact .inr (.inr (.inr (.inr g)))
      · exfalso
        rcases (mem_filter.1 hi).2 with ⟨h1, j, h2, h3⟩ | ⟨d, h1, h2⟩
        · have := c2 i j g h2; rw [h1, h3] at this; exact absurd this (by decide)
        · have h3 := c3 i g fun j h => by rw [h1] at h; cases h
          by_cases h4 : d ≤ N
          · rw [if_pos ⟨d, h1, h4⟩] at h3; have := h2.2 h4; rw [h3] at this; exact absurd this (by decide)
          · rw [if_neg fun ⟨d', h5, h6⟩ => h4 (by rw [h1] at h5; rw [Sum.inl.inj (Option.some.inj h5)]; exact h6)] at h3
            exact h4 (h2.1 h3)
    refine le_trans (le_of_eq ?_) ((card_le_card sub).trans ?_)
    · congr!
    have t2 := card_union_le (univ.filter w₀) (univ.filter pre ∪ (univ.filter B ∪ (univ.filter Xt ∪ univ.filter R)))
    have t3 := card_union_le (univ.filter pre) (univ.filter B ∪ (univ.filter Xt ∪ univ.filter R))
    have t4 := card_union_le (univ.filter B) (univ.filter Xt ∪ univ.filter R)
    have t5 := card_union_le (univ.filter Xt) (univ.filter R)
    omega

end LargeTrees.LongChains
