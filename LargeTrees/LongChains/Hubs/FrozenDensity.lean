import LargeTrees.LongChains.Labelling.Joined

/-!
# Class 4: many frozen labels, bounded by density

In `Fst` the labels below `X₂ ≥ b'/4` are at most `yc + 2`, so the contacts of small depth hang on constantly many sites, and some site has a number of branches linear in `H`. This excludes trees all of whose hubs are small (for example `√m` hubs with `√m` children).
**`FstD`**: the further labels `Y₂` and lengths `Z₂` start at a constant depth `X₂` and are bounded by their number `y₂ h` up to every depth `h`.
`FrzD`: the numbers, as `FrzNum`; `FstD.blk`, `FstD.hit_bd`, `FstD.hit_bk`: blocked pairs and hits.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- **Numbers for the labels fixed in advance**, by density. -/structure FrzD (U A σ T j₀ qB X₂ X₃ mJ n Wb nF : ℕ) (y₂ : ℕ → ℕ) (εD εB r₀ r₁ : ℝ) : Prop where
  e1 : εD ≤ εB
  up : X₃ + 2 ≤ T
  lo : ∀ j < j₀, 6*(A*(2^j*U)) + 2*σ + 2 < X₂
  hi : ∀ j, X₂ ≤ 6*(A*(2^j*U)) + 2*σ + 2 → εD*(2^j*U : ℕ) + ((qB:ℝ)+1)*y₂ (6*(A*(2^j*U)) + 2*σ + 2) ≤ εB*(2^j*U : ℕ)
  bl : ∀ h, X₂ ≤ h → (2*y₂ h : ℝ) < r₀^2/240*h ∧ (2*y₂ h : ℝ) < r₁^2/240*h
  lost : n*(∑ j : Fin mJ, if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ (6*(A*(2^j.1*U)) + 2*σ + 2) else 0)*Wb ≤ nF

/-- Error of a scale with the labels fixed in advance. -/
theorem FrzD.ce {U A σ T j₀ qB X₂ X₃ mJ n Wb nF : ℕ} {y₂ : ℕ → ℕ} {εD εB r₀ r₁ : ℝ} (f : FrzD U A σ T j₀ qB X₂ X₃ mJ n Wb nF y₂ εD εB r₀ r₁) {εe : ℝ} {j r q h sp : ℕ} (hq : q ≤ qB+1) (hr : r ≤ q) (hh : h ≤ sp + if X₂ ≤ 6*(A*(2^j*U)) + 2*σ + 2 then y₂ (6*(A*(2^j*U)) + 2*σ + 2) else 0) :
    (if j < j₀ then εe else εD)*(2^j*U : ℕ) + r*h ≤ (if j < j₀ then εe else εB)*(2^j*U : ℕ) + q*(sp : ℕ) := by
  have p0 : (0:ℝ) ≤ ((2^j*U : ℕ):ℝ) := Nat.cast_nonneg _
  have h1 : (r:ℝ)*h ≤ q*((sp + if X₂ ≤ 6*(A*(2^j*U)) + 2*σ + 2 then y₂ (6*(A*(2^j*U)) + 2*σ + 2) else 0 : ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul hr hh
  by_cases g : X₂ ≤ 6*(A*(2^j*U)) + 2*σ + 2
  · have g1 : ¬ j < j₀ := fun g1 => absurd (f.lo j g1) (not_lt.2 g)
    rw [if_pos g, Nat.cast_add] at h1
    rw [if_neg g1, if_neg g1]
    have h2 := f.hi j g
    have h3 : (q:ℝ)*y₂ (6*(A*(2^j*U)) + 2*σ + 2) ≤ ((qB:ℝ)+1)*y₂ (6*(A*(2^j*U)) + 2*σ + 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (Nat.cast_nonneg _)
    linarith
  · rw [if_neg g, add_zero] at h1
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ p0) h1
    split_ifs; exacts [le_rfl, f.e1]

/-- **Packets of all rows that are lost.** -/
theorem FrzD.rows {U A σ T j₀ qB X₂ X₃ mJ n W Wb nF b yc zs : ℕ} {y₂ : ℕ → ℕ} {εe εD εB r₀ r₁ : ℝ} (f : FrzD U A σ T j₀ qB X₂ X₃ mJ n Wb nF y₂ εD εB r₀ r₁) (hW : Wb ≤ W) (e0 : 0 ≤ εe) (d0 : 0 ≤ εD) {hit : Option (Fin mJ) → ℕ} (h0 : hit none ≤ 3 + yc + zs)
    (h1 : ∀ j : Fin mJ, hit (some j) ≤ (3 + yc) + if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ (6*(A*(2^j.1*U)) + 2*σ + 2) else 0) :
    ∑ k, n*(erS εe εD b U j₀ mJ k + hit k)*(wS W Wb k : ℕ) ≤ n*((εD*b + (3 + yc : ℕ)) + ∑ j : Fin mJ, ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ)))*W + (nF + n*zs*W) := by
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hW' : (Wb:ℝ) ≤ W := by exact_mod_cast hW
  have h2 : ∀ j : Fin mJ, n*(erS εe εD b U j₀ mJ (some j) + hit (some j))*(Wb:ℝ) ≤ n*((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ))*W + n*((if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ (6*(A*(2^j.1*U)) + 2*σ + 2) else 0 : ℕ):ℝ)*Wb := fun j => by
    have h3 : (0:ℝ) ≤ (if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ) := mul_nonneg (by split_ifs <;> assumption) (Nat.cast_nonneg _)
    have h4 : (hit (some j) : ℝ) ≤ (3 + yc : ℕ) + ((if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ (6*(A*(2^j.1*U)) + 2*σ + 2) else 0 : ℕ):ℝ) := by exact_mod_cast h1 j
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left h4 ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ))) n0) (Nat.cast_nonneg (α := ℝ) Wb)
    have h6 := mul_le_mul_of_nonneg_left hW' (mul_nonneg n0 (add_nonneg h3 (Nat.cast_nonneg (3 + yc))))
    refine h5.trans ?_
    rw [← add_assoc, mul_add (n:ℝ), add_mul _ _ (Wb:ℝ)]; exact add_le_add_right h6 _
  have h3 : n*(erS εe εD b U j₀ mJ none + hit none)*(W:ℝ) ≤ n*(εD*b + (3 + yc : ℕ))*W + n*zs*W := by
    have h0' : (hit none : ℝ) ≤ (3 + yc : ℕ) + zs := by exact_mod_cast h0
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left h0' _) n0) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    show (n:ℝ)*(εD*b + ((3 + yc : ℕ) + zs))*W = _
    ring
  have h4 : ∑ j : Fin mJ, n*((if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ (6*(A*(2^j.1*U)) + 2*σ + 2) else 0 : ℕ):ℝ)*Wb ≤ nF := by
    rw [← sum_mul, ← mul_sum]; exact_mod_cast f.lost
  rw [Fintype.sum_option]
  refine (add_le_add h3 (sum_le_sum fun j _ => h2 j)).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, mul_add (n:ℝ) (εD*b + _), add_mul _ _ (W:ℝ)]
  linarith only [h4]

/-- Pairs blocked by them. -/
theorem FrzD.pr {U A σ T j₀ qB X₂ X₃ mJ n Wb nF : ℕ} {y₂ : ℕ → ℕ} {εD εB r₀ r₁ : ℝ} (f : FrzD U A σ T j₀ qB X₂ X₃ mJ n Wb nF y₂ εD εB r₀ r₁) (h : ℕ) : ∃ Bz : ℝ, ((if X₂ ≤ h then 2*y₂ h else 0 : ℕ):ℝ) = Bz ∧ (Bz = 0 ∨ Bz < r₀^2/240*h ∧ Bz < r₁^2/240*h) := by
  refine ⟨_, rfl, ?_⟩
  split_ifs with g
  · refine .inr ⟨?_, ?_⟩ <;> push_cast
    exacts [(f.bl h g).1, (f.bl h g).2]
  · exact .inl Nat.cast_zero

section frc
variable {V 𝓛 : Type} [Fintype V] {H s X o : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S₀ : Finset V} {q₀ : V → ℕ} {X₂ X₃ : ℕ} {y₂ : ℕ → ℕ} {Y₀ Y Y₂ Z₂ : Finset ℕ}

/-- Labels of depth at most `h`, from both ends. -/
def dpY (H : ℕ) (Y : Finset ℕ) (h : ℕ) : Finset ℕ := Y.filter fun w => w ≤ h ∨ H ≤ w + h

/-- Lengths of deficit at most `h`. -/
def dpZ (H : ℕ) (Z : Finset ℕ) (h : ℕ) : Finset ℕ := Z.filter fun z => H ≤ z + h

/-- **State after the forced part**, further labels by density. `Y₀`: at most three labels without a bound on the depth (a first site and its sides, or one end of the start). -/
structure FstD (H s X X₂ X₃ : ℕ) (Y₀ : Finset ℕ) (o : ℕ) (y₂ : ℕ → ℕ) (Y Y₂ Z₂ : Finset ℕ) (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S₀ : Finset V) (q₀ : V → ℕ) : Prop where
  part : Part H a b S₀ q₀
  low : ∀ h, 0 < h → h ≤ 2*s → ∃ l, Ins a b S₀ l ∧ llen a b q₀ l + h = H
  len : ∀ l, Ins a b S₀ l → H ≤ llen a b q₀ l + 2*s ∨ llen a b q₀ l ∈ Z₂
  lz : ∀ z ∈ Z₂, z + X₂ ≤ H
  lab : ∀ w ∈ S₀.image q₀, (w ≤ s ∧ (w % 2 = 1 → w = o)) ∨ H ≤ w + s ∨ w ∈ Y₀ ∨ (w ∈ Y ∧ X ≤ w ∧ w + X ≤ H) ∨ (w ∈ Y₂ ∧ X₂ ≤ w ∧ w + X₂ ≤ H ∧ (w ≤ X₃ ∨ H ≤ w + X₃))
  dns : ∀ h, X₂ ≤ h → (dpY H Y₂ h).card + 2*(dpZ H Z₂ h).card ≤ y₂ h
  y3 : Y₀.card ≤ 3

omit [Fintype V] in
/-- **Blocked pairs.** -/
theorem FstD.blk (f : FstD H s X X₂ X₃ Y₀ o y₂ Y Y₂ Z₂ a b S₀ q₀) (hs : 4*s + 8 ≤ H) {h : ℕ} (h1 : 2*s < h) (h2 : 2*h ≤ H) :
    ((RS h).filter fun x => x ∈ S₀.image q₀ ∨ H + x - h ∈ S₀.image q₀).card ≤ 7 + (if X ≤ h then 2*Y.card else 0) + if X₂ ≤ h then 2*y₂ h else 0 := by
  have two : ∀ W : Finset ℕ, (W ∪ W.image fun v => v + h - H).card ≤ 2*W.card := fun W => (card_union_le _ _).trans (by have := card_image_le (s := W) (f := fun v => v + h - H); omega)
  have lst : (if X₂ ≤ h then 2*(dpY H Y₂ h).card else 0) ≤ if X₂ ≤ h then 2*y₂ h else 0 := by
    split_ifs with g
    exacts [Nat.mul_le_mul_left 2 ((Nat.le_add_right _ _).trans (f.dns h g)), le_rfl]
  refine le_trans ?_ (Nat.add_le_add_left lst _)
  refine card_opt (A := {o} ∪ (Y₀ ∪ Y₀.image fun v => v + h - H)) ((card_union_le _ _).trans (by have := two Y₀; have := f.y3; rw [card_singleton]; omega)) (two Y) (two (dpY H Y₂ h)) fun x hx => ?_
  suffices h0 : (x = o ∨ x ∈ Y₀ ∨ x ∈ Y₀.image fun v => v + h - H) ∨ (X ≤ h ∧ (x ∈ Y ∨ x ∈ Y.image fun v => v + h - H)) ∨ (X₂ ≤ h ∧ (x ∈ dpY H Y₂ h ∨ x ∈ (dpY H Y₂ h).image fun v => v + h - H)) by
    simp only [mem_union, mem_singleton]; exact h0
  obtain ⟨g1, g2⟩ := mem_filter.1 hx
  have g3 := (mem_filter.1 g1).2
  rcases g2 with g2 | g2
  · rcases f.lab x g2 with ⟨g4, g5⟩ | g4 | g4 | ⟨g4, g5, g6⟩ | ⟨g4, g5, g6⟩
    · exact .inl (.inl (g5 g3.2.2))
    · omega
    · exact .inl (.inr (.inl g4))
    · exact .inr (.inl ⟨by omega, .inl g4⟩)
    · exact .inr (.inr ⟨by omega, .inl (mem_filter.2 ⟨g4, .inl (by omega)⟩)⟩)
  · rcases f.lab _ g2 with ⟨g4, g5⟩ | g4 | g4 | ⟨g4, g5, g6⟩ | ⟨g4, g5, g6⟩
    · omega
    · omega
    · exact .inl (.inr (.inr (mem_image.2 ⟨_, g4, by omega⟩)))
    · exact .inr (.inl ⟨by omega, .inr (mem_image.2 ⟨_, g4, by omega⟩)⟩)
    · exact .inr (.inr ⟨by omega, .inr (mem_image.2 ⟨_, mem_filter.2 ⟨g4, .inr (by omega)⟩, by omega⟩)⟩)

variable {I₀ Ω : Type} [Fintype I₀] [DecidableEq I₀] [Fintype Ω] {P : I₀ → Law Ω} {n r : ℕ} {c p₀ b₁ : ℝ}
omit [Fintype V] in
/-- **Forced labels and lengths hit by the bundles of a scale.** The interval of the bundles may start at `σc ≥ s` if no label of `Y` lies in it (contacts of a site with a negative label). -/
theorem FstD.hit_bd (f : FstD H s X X₂ X₃ Y₀ o y₂ Y Y₂ Z₂ a b S₀ q₀) {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] {I U A j σc σf : ℕ} {Qf : ℕ → ℕ} {η : ℕ → ℝ} {B : Bun J E} (ok : B.Ok A) (hU : 0 < U) (hQ : ∀ j, Qf j ≤ 2^j*U) (hI : I + 2*σc = H) (hs : s ≤ σc) (hf : σc ≤ σf) (oY : σc = s ∨ ∀ w ∈ Y, w < σc ∨ H < w + σc) (hI0 : 0 < I) {D : Fam P H n r c p₀ b₁}
    (hD : D.X₀ ⊆ univ.filter fun z => 0 < B.loadS U Qf η I σc j z) :
    (hitF D (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ 5 + (if X ≤ 3*(A*(2^j*U)) + s + 1 then Y.card else 0) + if X₂ ≤ 6*(A*(2^j*U)) + 2*σf + 2 then (dpY H Y₂ (6*(A*(2^j*U)) + 2*σf + 2)).card + (dpZ H Z₂ (6*(A*(2^j*U)) + 2*σf + 2)).card else 0 := by
  refine card_opt (A := (({s, H-s} : Finset ℕ) ∪ Y₀).image .inl) (B := Y.image .inl) (C := (dpY H Y₂ (6*(A*(2^j*U)) + 2*σf + 2)).disjSum (dpZ H Z₂ (6*(A*(2^j*U)) + 2*σf + 2))) (card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add card_le_two f.y3))) card_image_le (card_disjSum _ _).le fun w hw => ?_
  rcases w with w | w
  · suffices h0 : (w = s ∨ w = H - s ∨ w ∈ Y₀) ∨ (X ≤ 3*(A*(2^j*U)) + s + 1 ∧ w ∈ Y) ∨ (X₂ ≤ 6*(A*(2^j*U)) + 2*σf + 2 ∧ w ∈ dpY H Y₂ (6*(A*(2^j*U)) + 2*σf + 2)) from
      h0.imp (fun h => mem_image_of_mem _ (by simpa [or_assoc] using h)) fun h => h.imp (fun h => ⟨h.1, mem_image_of_mem _ h.2⟩) fun h => ⟨h.1, inl_mem_disjSum.2 h.2⟩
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
    · rcases oY with oY | oY
      · exact .inr (.inl ⟨by omega, h1⟩)
      · have := oY w h1; omega
    · exact .inr (.inr ⟨by omega, mem_filter.2 ⟨h1, by omega⟩⟩)
  · obtain ⟨g1, z, g2, g3, g4⟩ := mem_filter.1 (inr_mem_disjSum.1 hw)
    obtain ⟨-, l, g5, g6⟩ := mem_filter.1 g1
    have g7 := loadS_win ok hU hQ (mem_filter.1 (hD g2)).2.ne'
    rw [if_pos g3] at g7
    obtain ⟨g7, g8, -⟩ := g7
    rcases f.len l g5 with h | h
    · omega
    · rw [g6] at h
      have := f.lz w h
      exact .inr (.inr ⟨by omega, inr_mem_disjSum.2 (mem_filter.2 ⟨h, by omega⟩)⟩)

omit [Fintype V] in
/-- **Forced labels and lengths hit by the main rows.** The further labels lie outside the window of the main rows. -/
theorem FstD.hit_bk (f : FstD H s X X₂ X₃ Y₀ o y₂ Y Y₂ Z₂ a b S₀ q₀) {u b' T : ℕ} (hH : 20*(u*b') + 2*T = H) (hT : 2*s + 2 ≤ T) (hX₂ : X₃ + 2 ≤ T) {D : Fam P H n r c p₀ b₁} (hD : D.X₀ = bkS u b' T H) : (hitF D (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ 3 + Y.card + (Z₂.filter fun z => z + X₃ < H).card := by
  suffices h : hitF D (S₀.image q₀) (lenS H a b S₀ q₀) ⊆ (Y₀.image Sum.inl ∪ Y.image Sum.inl) ∪ (Z₂.filter fun z => z + X₃ < H).image Sum.inr from
    (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans f.y3) card_image_le)) card_image_le))
  intro w hw
  rcases w with w | w
  · suffices h0 : w ∈ Y₀ ∨ w ∈ Y from mem_union_left _ <| mem_union.2 (h0.imp (fun h => mem_image_of_mem _ h) fun h => mem_image_of_mem _ h)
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
  · refine mem_union_right _ (mem_image_of_mem _ ?_)
    obtain ⟨g1, z, g2, g3, g4⟩ := mem_filter.1 (inr_mem_disjSum.1 hw)
    obtain ⟨-, l, g5, g6⟩ := mem_filter.1 g1
    rw [hD] at g2
    have g7 := (mem_filter.1 g2).2
    rw [if_neg (by rw [g3]; decide), if_neg (by rw [g3]; decide), if_neg (by rw [g3]; decide)] at g7
    rcases f.len l g5 with h | h
    · omega
    · rw [g6] at h; exact mem_filter.2 ⟨h, by omega⟩
end frc
end LargeTrees.LongChains
