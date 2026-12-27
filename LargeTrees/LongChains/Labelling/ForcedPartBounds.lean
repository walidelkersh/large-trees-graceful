import LargeTrees.LongChains.Constants.FamilyAllotments
import LargeTrees.LongChains.Deficits.Shortest
import LargeTrees.LongChains.Finish.MissingLongLengths
import LargeTrees.LongChains.Rows.MainFamily

/-!
# Classes 3/4: what the rows and repairs see of the forced part

`Fst`: state after the forced part: deficits `1..2s` paid, labels near the ends, one tip label `y`, spike labels `Y` of depth `≥ X`, and any number of further labels `Y₂` and long lengths `Z₂` of depth between `X₂` and `6X₂` (hubs labelled in advance). `Fst.of_odd`: `odd_part` gives it. `Fst.blk`: few pairs of labels are blocked for the repairs.
`Fst.hit_bd`, `Fst.hit_bk`: few forced labels can be hit by the rows. `bk_dld`: long lengths of the main rows.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {V 𝓛 : Type} [Fintype V] {H s X y o : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S₀ : Finset V} {q₀ : V → ℕ} {X₂ : ℕ} {Y Y₂ Z₂ : Finset ℕ}

/-- **State after the forced part.** -/
structure Fst (H s X X₂ y o : ℕ) (Y Y₂ Z₂ : Finset ℕ) (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S₀ : Finset V) (q₀ : V → ℕ) : Prop where
  part : Part H a b S₀ q₀
  low : ∀ h, 0 < h → h ≤ 2*s → ∃ l, Ins a b S₀ l ∧ llen a b q₀ l + h = H
  len : ∀ l, Ins a b S₀ l → H ≤ llen a b q₀ l + 2*s ∨ llen a b q₀ l ∈ Z₂
  lz : ∀ z ∈ Z₂, z + X₂ ≤ H ∧ H ≤ z + 6*X₂
  lab : ∀ w ∈ S₀.image q₀, (w ≤ s ∧ (w % 2 = 1 → w = o)) ∨ H ≤ w + s ∨ w = y ∨ (w ∈ Y ∧ X ≤ w ∧ w + X ≤ H) ∨ (w ∈ Y₂ ∧ X₂ ≤ w ∧ w + X₂ ≤ H ∧ (w ≤ 6*X₂ ∨ H ≤ w + 6*X₂))

theorem card_opt {α : Type} [DecidableEq α] {T A B C : Finset α} {p q : Prop} [Decidable p] [Decidable q] {n m k : ℕ} (hA : A.card ≤ n) (hB : B.card ≤ m) (hC : C.card ≤ k) (h : ∀ x ∈ T, x ∈ A ∨ (p ∧ x ∈ B) ∨ (q ∧ x ∈ C)) :
    T.card ≤ n + (if p then m else 0) + if q then k else 0 := by
  have h1 : T ⊆ A ∪ ((if p then B else ∅) ∪ if q then C else ∅) := fun x hx => by
    rw [mem_union, mem_union]
    rcases h x hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr (.inl (by rw [if_pos h1]; exact h2))
    · exact .inr (.inr (by rw [if_pos h1]; exact h2))
  have h3 : (if p then B else ∅).card ≤ if p then m else 0 := by split_ifs; exacts [hB, (card_empty).le]
  have h4 : (if q then C else ∅).card ≤ if q then k else 0 := by split_ifs; exacts [hC, (card_empty).le]
  rw [Nat.add_assoc]
  exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add hA ((card_union_le _ _).trans (Nat.add_le_add h3 h4))))

omit [Fintype V] in
/-- **Blocked pairs.** -/
theorem Fst.blk (f : Fst H s X X₂ y o Y Y₂ Z₂ a b S₀ q₀) (hs : 4*s + 8 ≤ H) {h : ℕ} (h1 : 2*s < h) (h2 : 2*h ≤ H) :
    ((RS h).filter fun x => x ∈ S₀.image q₀ ∨ H + x - h ∈ S₀.image q₀).card ≤ 3 + (if X ≤ h then 2*Y.card else 0) + if X₂ ≤ h then 2*Y₂.card else 0 := by
  have two : ∀ W : Finset ℕ, (W ∪ W.image fun v => v + h - H).card ≤ 2*W.card := fun W => (card_union_le _ _).trans (by have := card_image_le (s := W) (f := fun v => v + h - H); omega)
  refine card_opt (A := {o, y, y+h-H}) card_le_three (two Y) (two Y₂) fun x hx => ?_
  suffices h0 : (x = o ∨ x = y ∨ x = y + h - H) ∨ (X ≤ h ∧ (x ∈ Y ∨ x ∈ Y.image fun v => v + h - H)) ∨ (X₂ ≤ h ∧ (x ∈ Y₂ ∨ x ∈ Y₂.image fun v => v + h - H)) by
    rw [mem_union, mem_union]; exact h0.imp_left fun h => by simpa using h
  obtain ⟨g1, g2⟩ := mem_filter.1 hx
  have g3 := (mem_filter.1 g1).2
  rcases g2 with g2 | g2
  · rcases f.lab x g2 with ⟨g4, g5⟩ | g4 | g4 | ⟨g4, g5, g6⟩ | ⟨g4, g5, g6⟩
    · exact .inl (.inl (g5 g3.2.2))
    · omega
    · exact .inl (.inr (.inl g4))
    · exact .inr (.inl ⟨by omega, .inl g4⟩)
    · exact .inr (.inr ⟨by omega, .inl g4⟩)
  · rcases f.lab _ g2 with ⟨g4, g5⟩ | g4 | g4 | ⟨g4, g5, g6⟩ | ⟨g4, g5, g6⟩
    · omega
    · omega
    · exact .inl (.inr (.inr (by omega)))
    · exact .inr (.inl ⟨by omega, .inr (mem_image.2 ⟨_, g4, by omega⟩)⟩)
    · exact .inr (.inr ⟨by omega, .inr (mem_image.2 ⟨_, g4, by omega⟩)⟩)

variable {Ω : Type} [Fintype Ω] {P : Tr2 H → Law Ω} {n r : ℕ} {c p₀ b₁ : ℝ}

omit [Fintype V] in
/-- **Forced labels and lengths hit by the bundles of a scale.** -/
theorem Fst.hit_bd (f : Fst H s X X₂ y o Y Y₂ Z₂ a b S₀ q₀) {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] {I U A j : ℕ} {Qf : ℕ → ℕ} {η : ℕ → ℝ} {B : Bun J E} (ok : B.Ok A) (hU : 0 < U) (hQ : ∀ j, Qf j ≤ 2^j*U) (hI : I + 2*s = H) (hI0 : 0 < I) {D : Fam P H n r c p₀ b₁}
    (hD : D.X₀ ⊆ univ.filter fun z => 0 < B.loadS U Qf η I s j z) :
    (hitF D (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ 3 + (if X ≤ 3*(A*(2^j*U)) + s + 1 then Y.card else 0) + if X₂ ≤ 6*(A*(2^j*U)) + 2*s + 2 then Y₂.card + Z₂.card else 0 := by
  refine card_opt (A := ({s, H-s, y} : Finset ℕ).image .inl) (B := Y.image .inl) (C := Y₂.disjSum Z₂) (card_image_le.trans card_le_three) card_image_le (card_disjSum _ _).le fun w hw => ?_
  rcases w with w | w
  · suffices h0 : (w = s ∨ w = H - s ∨ w = y) ∨ (X ≤ 3*(A*(2^j*U)) + s + 1 ∧ w ∈ Y) ∨ (X₂ ≤ 6*(A*(2^j*U)) + 2*s + 2 ∧ w ∈ Y₂) from
      h0.imp (fun h => mem_image_of_mem _ (by simpa using h)) fun h => h.imp (fun h => ⟨h.1, mem_image_of_mem _ h.2⟩) fun h => ⟨h.1, inl_mem_disjSum.2 h.2⟩
    obtain ⟨g1, z, g2, g3, g4⟩ := mem_filter.1 (inl_mem_disjSum.1 hw)
    replace g2 := hD g2
    have g5 := loadS_win ok hU hQ (mem_filter.1 g2).2.ne'
    rw [if_neg g3] at g5
    obtain ⟨-, ⟨g6, g7⟩, g8⟩ := g5
    have g9 : w = z.2.1 ∨ w = H - z.2.1 ∨ w = H - 1 - z.2.1 := g4.imp id fun h => h.2
    rcases f.lab w g1 with ⟨h1, -⟩ | h1 | h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inl (.inl (by omega))
    · exact .inl (.inr (.inl (by omega)))
    · exact .inl (.inr (.inr h1))
    · exact .inr (.inl ⟨by omega, h1⟩)
    · exact .inr (.inr ⟨by omega, h1⟩)
  · obtain ⟨g1, z, g2, g3, g4⟩ := mem_filter.1 (inr_mem_disjSum.1 hw)
    obtain ⟨-, l, g5, g6⟩ := mem_filter.1 g1
    have g7 := loadS_win ok hU hQ (mem_filter.1 (hD g2)).2.ne'
    rw [if_pos g3] at g7
    obtain ⟨g7, g8, -⟩ := g7
    rcases f.len l g5 with h | h
    · omega
    · rw [g6] at h
      have := f.lz w h
      exact .inr (.inr ⟨by omega, inr_mem_disjSum.2 h⟩)

omit [Fintype V] in
/-- **Forced labels and lengths hit by the main rows.** The further labels lie outside the window of the main rows. -/
theorem Fst.hit_bk (f : Fst H s X X₂ y o Y Y₂ Z₂ a b S₀ q₀) {u b' T : ℕ} (hH : 20*(u*b') + 2*T = H) (hT : 2*s + 2 ≤ T) (hX₂ : 6*X₂ + 2 ≤ T) {D : Fam P H n r c p₀ b₁} (hD : D.X₀ = bkS u b' T H) : (hitF D (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ 3 + Y.card := by
  suffices h : hitF D (S₀.image q₀) (lenS H a b S₀ q₀) ⊆ ({y} : Finset ℕ).image Sum.inl ∪ Y.image Sum.inl from
    (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp)) card_image_le))
  intro w hw
  rcases w with w | w
  · suffices h0 : w = y ∨ w ∈ Y from mem_union.2 (h0.imp (fun h => mem_image_of_mem _ (by simpa using h)) fun h => mem_image_of_mem _ h)
    obtain ⟨g1, z, g2, g3, g4⟩ := mem_filter.1 (inl_mem_disjSum.1 hw)
    rw [hD] at g2
    have g5 := (mem_filter.1 g2).2
    have g6 : T ≤ z.2.1 ∧ z.2.1 < T + 20*(u*b') + 1 := by split_ifs at g5 <;> omega
    have g9 : w = z.2.1 ∨ w = H - z.2.1 ∨ w = H - 1 - z.2.1 := g4.imp id fun h => h.2
    rcases f.lab w g1 with ⟨h1, -⟩ | h1 | h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · omega
    · omega
    · exact .inl h1
    · exact .inr h1
    · omega
  · exfalso
    obtain ⟨g1, z, g2, g3, g4⟩ := mem_filter.1 (inr_mem_disjSum.1 hw)
    obtain ⟨-, l, g5, g6⟩ := mem_filter.1 g1
    rw [hD] at g2
    have g7 := (mem_filter.1 g2).2
    rw [if_neg (by rw [g3]; decide), if_neg (by rw [g3]; decide), if_neg (by rw [g3]; decide)] at g7
    rcases f.len l g5 with h | h
    · omega
    · rw [g6] at h; have := f.lz w h; omega

omit [Fintype V] in
/-- **The forced part gives this state.** -/
theorem Fst.of_odd {c : ℕ} {x : ℕ → ℕ} {W : Fx → V} (hS : ∀ v, v ∈ S₀ ↔ ∃ p, fok s c p ∧ W p = v) (hc : 1 ≤ c ∧ c+1 ≤ s) (part : Part H a b S₀ q₀) (val : ∀ p, fok s c p → q₀ (W p) = flb H c y x p)
    (low : ∀ h, 0 < h → h ≤ 2*s → ∃ l, Ins a b S₀ l ∧ llen a b q₀ l + h = H) (len : ∀ l, Ins a b S₀ l → H ≤ llen a b q₀ l + 2*s) (hx : ∀ i < s, X ≤ x i ∧ x i + X + 1 ≤ H) :
    ∃ o, Fst H s X X₂ y o ((range s).image x ∪ ((range s).image (fun i => H - x i) ∪ (range s).image fun i => H - 1 - x i)) ∅ ∅ a b S₀ q₀ := by
  refine ⟨if c % 2 = 1 then c else c+1, part, low, fun l hl => .inl (len l hl), fun z hz => absurd hz (not_mem_empty z), fun w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
  obtain ⟨p, hp, rfl⟩ := (hS v).1 hv
  rw [val p hp]
  rcases p with _ | k | ⟨i, _ | _ | _⟩
  · exact .inr (.inr (.inl rfl))
  · have hp : k ≤ s+2 := hp
    show ((if k % 2 = 0 then pdp c k else H - pdp c k) ≤ s ∧ ((if k % 2 = 0 then pdp c k else H - pdp c k) % 2 = 1 → (if k % 2 = 0 then pdp c k else H - pdp c k) = _)) ∨ H ≤ (if k % 2 = 0 then pdp c k else H - pdp c k) + s ∨ _
    have h1 := pdp_le hc.2 hp
    by_cases h2 : k % 2 = 0
    · rw [if_pos h2]
      refine .inl ⟨h1, fun h3 => ?_⟩
      unfold pdp at h3 ⊢
      split_ifs at h3 ⊢ <;> omega
    · rw [if_neg h2]; exact .inr (.inl (by omega))
  all_goals have h1 := hx i hp.1; have h2 := mem_range.2 hp.1
  · exact .inr (.inr (.inr (.inl ⟨mem_union_left _ (mem_image.2 ⟨i, h2, rfl⟩), h1.1, by show x i + X ≤ H; omega⟩)))
  · exact .inr (.inr (.inr (.inl ⟨mem_union_right _ (mem_union_right _ (mem_image.2 ⟨i, h2, rfl⟩)), by show X ≤ H - 1 - x i; omega, by show H - 1 - x i + X ≤ H; omega⟩)))
  · exact .inr (.inr (.inr (.inl ⟨mem_union_right _ (mem_union_left _ (mem_image.2 ⟨i, h2, rfl⟩)), by show X ≤ H - x i; omega, by show H - x i + X ≤ H; omega⟩)))

/-- Labels whose long length is used by the main rows. -/
theorem bk_dld {u b T : ℕ} (hH : 20*(u*b) + 2*T = H) {D : Fam P H n r c p₀ b₁} (hD : ∀ d : Fin H, T + 20*(u*b) ≤ d.1 → D.load (3, d) = 0) {x : ℕ} (h : dld D x ≠ 0) : T < x ∧ x ≤ H := by
  unfold dld at h
  split_ifs at h with h2
  · refine ⟨?_, h2.2⟩
    by_contra h3
    exact h (hD _ (by dsimp only; omega))
  · exact absurd rfl h

end LargeTrees.LongChains
