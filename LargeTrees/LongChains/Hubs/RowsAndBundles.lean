import LargeTrees.LongChains.Finish.MissingLengths
import LargeTrees.LongChains.Hubs.BundledSlots
import LargeTrees.LongChains.Hubs.ColouringDefs

/-!
# Class 4: rows and bundles as one family

After the placement only one outcome `y` matters. `pinP`: trials on which every slot is available with probability one, and `pin0`: the outcome of probability zero that stands for `y`. `Fam.pin D y`: the family `D` seen at `y`. `Fam.plus`: the family `D` with two more
requests per bundle, its label and its distance to the hub. **`place_plus`**: this family is placed.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- One trial per slot; `false` stands for the outcome looked at. -/
def pinL : Law Bool := ⟨fun b => if b then 1 else 0, fun b => by cases b <;> norm_num, by simp⟩
def pinP (H : ℕ) : Fin 4 × Fin H → Law Bool := fun _ => pinL
def pin0 (H : ℕ) : Fin 4 × Fin H → Bool := fun _ => false

theorem pin_mn {H : ℕ} (z : Fin 4 × Fin H) (Q : Prop) : mean (product (pinP H)) (fun ω => ch (ω z = true ∨ Q)) = 1 := by
  rw [mean_coord (pinP H) z fun b => ch (b = true ∨ Q)]
  unfold mean pinP pinL; simp [ch]
theorem pin_dep {H : ℕ} (z : Fin 4 × Fin H) (Q : Prop) : Depends {z} fun ω : Fin 4 × Fin H → Bool => ch (ω z = true ∨ Q) := fun x y h => by dsimp only; rw [h z (mem_singleton_self _)]
theorem pin_av {H : ℕ} {z : Fin 4 × Fin H} {Q : Prop} : (pin0 H z = true ∨ Q) ↔ Q := by simp [pin0]
theorem pin_few {H r : ℕ} (hr : 1 ≤ r) (X : Finset (Fin 4 × Fin H)) (t : Fin 4 × Fin H) : (X.filter fun x => t ∈ ({x} : Finset (Fin 4 × Fin H))).card ≤ r :=
  (card_le_one.2 fun _ ha _ hb => (mem_singleton.1 (mem_filter.1 ha).2).symm.trans (mem_singleton.1 (mem_filter.1 hb).2)).trans hr

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r K : ℕ} {c p₀ b : ℝ}

/-- **A family at one outcome.** -/
def Fam.pin (D : Fam P H n r c p₀ b) (hr : 1 ≤ r) (hp1 : p₀ ≤ 1) (y : I → A) : Fam (pinP H) H n r c p₀ b where
  R := D.R
  J := D.J
  Req := D.Req
  fR := D.fR
  fJ := D.fJ
  dJ := D.dJ
  fQ := D.fQ
  f := D.f
  p := D.p
  cls := D.cls
  W := D.W
  X₀ := D.X₀
  av z ω := ω z = true ∨ D.av z y
  tx z := {z}
  px _ := 1
  cR := D.cR
  cX := D.cX
  cQ := D.cQ
  p0 _ _ := hp1
  p1 _ _ := le_rfl
  dep x _ := pin_dep x _
  mn x _ := pin_mn x _
  txc x _ := (card_singleton x).trans_le hr
  few t := pin_few hr _ t
  ind := D.ind
  spr := D.spr
  sup := D.sup
  cap x hx := (D.cap x hx).trans (D.p1 x hx)

theorem Fam.pin_done {D : Fam P H n r c p₀ b} {hr : 1 ≤ r} {hp1 : p₀ ≤ 1} {y : I → A} {e : ℝ} (h : D.Done y e) : (D.pin hr hp1 y).Done (pin0 H) e := by
  obtain ⟨M, g, h1, h2, h3, h4⟩ := h
  exact ⟨M, g, fun ρ hρ => ⟨(h1 ρ hρ).1, fun q x h => ⟨((h1 ρ hρ).2.1 q x h).1, pin_av.2 ((h1 ρ hρ).2.1 q x h).2⟩, (h1 ρ hρ).2.2⟩, h2, h3, h4⟩

/-- Requests of a row together with the label and the hub distance of its bundles. -/
def fP (D : Fam P H n r c p₀ b) {S : Type} (v : S → D.J) (hb : D.R → S → Option (Fin K)) (e : Fin K → ℤ) (ρ : D.R) : D.Req ⊕ (S ⊕ S) → Rq D.J :=
  Sum.elim (D.f ρ) (Sum.elim (fun s => (hb ρ s).elim .no fun _ => .lab 1 (v s)) fun s => (hb ρ s).elim .no fun a => .fix (v s) none (e a))

/-- Bundles at a slot: `(a, y)` takes the gadget with the centre `y` and one length. -/
def bunLoc {H K : ℕ} (e : Fin K → ℤ) (z : Fin 4 × Fin H) : Finset (Fin K × Fin H) :=
  if z.1 = 1 then univ.filter fun p => p.2 = z.2 else if z.1 = 3 then univ.filter fun p => hubDist (e p.1) p.2 = z.2.1 else ∅

/-- What the combined family needs. -/
structure PBun (D : Fam P H n r c p₀ b) {S : Type} [Fintype S] (v : S → D.J) (hb : D.R → S → Option (Fin K)) (Y₀ : Finset (Fin K × Fin H))
    (avB : Fin K × Fin H → (I → A) → Prop) (txB : Fin K × Fin H → Finset I) (pxB : Fin K × Fin H → ℝ) (e : Fin K → ℤ) : Prop where
  bun : HBun D v hb Y₀ avB txB pxB
  rng : ∀ p ∈ Y₀, 0 < hubDist (e p.1) p.2 ∧ hubDist (e p.1) p.2 < H
  sub : ∀ p ∈ Y₀, ∀ z, p ∈ bunLoc e z → z ∈ D.X₀
  dj1 : ∀ z ω p, p ∈ bunLoc e z → D.av z ω → ¬ avB p ω
  dj2 : ∀ z ω p p', p ∈ bunLoc e z → p' ∈ bunLoc e z → avB p ω → avB p' ω → p = p'
  cQ2 : Fintype.card D.Req + 2*Fintype.card S ≤ r
  cap1 : ∀ z ∈ D.X₀, D.load z + ∑ p ∈ bunLoc e z, ∑ ρ, ∑ s, pr (D.p ρ) (fun ω => hb ρ s = some p.1 ∧ ω (v s) = p.2) ≤ 1

section
variable {D : Fam P H n r c p₀ b} {S : Type} {v : S → D.J} {hb : D.R → S → Option (Fin K)} {e : Fin K → ℤ}

theorem mem_loc {p : Fin K × Fin H} {z : Fin 4 × Fin H} : p ∈ bunLoc e z ↔ (z.1 = 1 ∧ p.2 = z.2) ∨ (z.1 = 3 ∧ hubDist (e p.1) p.2 = z.2.1) := by
  unfold bunLoc
  split_ifs with h1 h2
  · rw [mem_filter]; exact ⟨fun h => .inl ⟨h1, h.2⟩, fun h => ⟨mem_univ _, h.elim (·.2) fun h => absurd (h1.symm.trans h.1) (by decide)⟩⟩
  · rw [mem_filter]; exact ⟨fun h => .inr ⟨h2, h.2⟩, fun h => ⟨mem_univ _, h.elim (fun h => absurd h.1 h1) (·.2)⟩⟩
  · exact ⟨fun h => absurd h (not_mem_empty _), fun h => h.elim (fun h => absurd h.1 h1) fun h => absurd h.1 h2⟩

theorem fP_slot {ρ : D.R} {q ω} {x : Fin 4 × Fin H} (h : (fP D v hb e ρ q).slot ω = some x) : (∃ q₀, q = .inl q₀ ∧ (D.f ρ q₀).slot ω = some x) ∨
    ∃ s a, hb ρ s = some a ∧ (a, ω (v s)) ∈ bunLoc e x ∧ ((q = .inr (.inl s) ∧ x.1 = 1) ∨ (q = .inr (.inr s) ∧ x.1 = 3)) := by
  rcases q with q | s | s
  · exact .inl ⟨q, rfl, h⟩
  · right
    unfold fP at h; dsimp only [Sum.elim_inr, Sum.elim_inl] at h
    rcases h1 : hb ρ s with _ | a <;> rw [h1] at h
    · cases h
    · have h2 : ((1 : Fin 4), ω (v s)) = x := Option.some.inj h
      subst h2
      exact ⟨s, a, h1, mem_loc.2 (.inl ⟨rfl, rfl⟩), .inl ⟨rfl, rfl⟩⟩
  · right
    unfold fP at h; dsimp only [Sum.elim_inr, Sum.elim_inl] at h
    rcases h1 : hb ρ s with _ | a <;> rw [h1] at h
    · cases h
    · unfold Rq.slot at h; dsimp only [Option.elim_some] at h
      split_ifs at h with h3
      have h2 := Option.some.inj h
      subst h2
      exact ⟨s, a, h1, mem_loc.2 (.inr ⟨rfl, rfl⟩), .inr ⟨rfl, rfl⟩⟩

/-- **Load of the combined family.** -/
theorem fP_load [Fintype S] (z : Fin 4 × Fin H) : ∑ ρ, ∑ q, pr (D.p ρ) (fun ω => (fP D v hb e ρ q).slot ω = some z) =
    D.load z + ∑ p ∈ bunLoc e z, ∑ ρ, ∑ s, pr (D.p ρ) (fun ω => hb ρ s = some p.1 ∧ ω (v s) = p.2) := by
  unfold Fam.load
  rw [sum_comm (s := bunLoc e z), ← sum_add_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_comm (s := bunLoc e z), ← sum_add_distrib]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun s _ => ?_)
  unfold pr mean
  rw [← sum_add_distrib, sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_add, ← mul_sum]
  congr 1
  rcases h : hb ρ s with _ | a
  · rw [sum_eq_zero fun p _ => ch_not fun h2 => by cases h2.1]
    unfold fP; dsimp only [Sum.elim_inr, Sum.elim_inl]; rw [h]
    rw [ch_not fun h2 => (by cases h2), ch_not fun h2 => (by cases h2), add_zero]
  · have e1 : ∑ p ∈ bunLoc e z, ch (some a = some p.1 ∧ ω (v s) = p.2) = ch ((a, ω (v s)) ∈ bunLoc e z) := by
      by_cases h2 : (a, ω (v s)) ∈ bunLoc e z
      · rw [ch_of h2, sum_eq_single_of_mem _ h2 fun p _ hp => ch_not fun h3 => hp (Prod.ext (Option.some.inj h3.1).symm h3.2.symm)]
        exact ch_of ⟨rfl, rfl⟩
      · rw [ch_not h2]
        exact sum_eq_zero fun p hp => ch_not fun h3 => h2 (by rw [Option.some.inj h3.1, h3.2]; exact hp)
    rw [e1]
    have s1 : (fP D v hb e ρ (.inr (.inl s))).slot ω = some z ↔ z.1 = 1 ∧ ω (v s) = z.2 := by
      unfold fP; dsimp only [Sum.elim_inr, Sum.elim_inl]; rw [h]
      exact ⟨fun h2 => by have h3 : ((1 : Fin 4), ω (v s)) = z := Option.some.inj h2
                          subst h3; exact ⟨rfl, rfl⟩, fun h2 => congrArg some (Prod.ext h2.1.symm h2.2)⟩
    have s2 : (fP D v hb e ρ (.inr (.inr s))).slot ω = some z ↔ z.1 = 3 ∧ hubDist (e a) (ω (v s)) = z.2.1 := by
      constructor
      · intro h2
        rcases fP_slot h2 with ⟨q₀, h3, _⟩ | ⟨s', a', h3, h4, ⟨h5, _⟩ | ⟨h5, h6⟩⟩
        · cases h3
        · cases h5
        · cases h5; rw [h] at h3; cases h3
          rcases mem_loc.1 h4 with h7 | h7
          · exact absurd (h7.1.symm.trans h6) (by decide)
          · exact h7
      · rintro ⟨h2, h3⟩
        unfold fP; dsimp only [Sum.elim_inr, Sum.elim_inl]; rw [h]
        have h4 : fxl (v s) none (e a) ω = z.2.1 := h3
        show (if h' : fxl (v s) none (e a) ω < H then some ((3 : Fin 4), (⟨fxl (v s) none (e a) ω, h'⟩ : Fin H)) else none) = some z
        rw [dif_pos (h4 ▸ z.2.2)]
        exact congrArg some (Prod.ext h2.symm (Fin.ext h4))
    beta_reduce
    by_cases h0 : z.1 = 1
    · have h3 : ¬ z.1 = 3 := fun h3 => absurd (h0.symm.trans h3) (by decide)
      rw [ch_not (p := (fP D v hb e ρ (.inr (.inr s))).slot ω = some z) fun h4 => h3 (s2.1 h4).1, add_zero]
      exact congrArg ch (propext (s1.trans ⟨fun h4 => mem_loc.2 (.inl h4), fun h4 => (mem_loc.1 h4).elim id fun h5 => absurd h5.1 h3⟩))
    · rw [ch_not (p := (fP D v hb e ρ (.inr (.inl s))).slot ω = some z) fun h4 => h0 (s1.1 h4).1, zero_add]
      exact congrArg ch (propext (s2.trans ⟨fun h4 => mem_loc.2 (.inr h4), fun h4 => (mem_loc.1 h4).elim (fun h5 => absurd h5.1 h0) id⟩))

variable [Fintype S] {Y₀ : Finset (Fin K × Fin H)} {avB : Fin K × Fin H → (I → A) → Prop} {txB : Fin K × Fin H → Finset I} {pxB : Fin K × Fin H → ℝ}

theorem fP_ind (B : PBun D v hb Y₀ avB txB pxB e) (ρ : D.R) : Rq.Indep (fP D v hb e ρ) := by
  have g := D.ind ρ
  have L1 {s k i} (h : fP D v hb e ρ (.inr (.inl s)) = .lab k i) : ∃ a, hb ρ s = some a ∧ v s = i := by
    unfold fP at h; dsimp only [Sum.elim_inr, Sum.elim_inl] at h
    rcases h1 : hb ρ s with _ | a <;> rw [h1] at h
    · cases h
    · cases h; exact ⟨a, rfl, rfl⟩
  have L2 {s i σ e'} (h : fP D v hb e ρ (.inr (.inr s)) = .fix i σ e') : ∃ a, hb ρ s = some a ∧ v s = i := by
    unfold fP at h; dsimp only [Sum.elim_inr, Sum.elim_inl] at h
    rcases h1 : hb ρ s with _ | a <;> rw [h1] at h
    · cases h
    · cases h; exact ⟨a, rfl, rfl⟩
  have N1 {s i σ e'} : fP D v hb e ρ (.inr (.inl s)) ≠ .fix i σ e' := fun h => by
    unfold fP at h; dsimp only [Sum.elim_inr, Sum.elim_inl] at h; rcases h1 : hb ρ s with _ | a <;> rw [h1] at h <;> cases h
  have N2 {s k i} : fP D v hb e ρ (.inr (.inr s)) ≠ .lab k i := fun h => by
    unfold fP at h; dsimp only [Sum.elim_inr, Sum.elim_inl] at h; rcases h1 : hb ρ s with _ | a <;> rw [h1] at h <;> cases h
  have N3 {t i j σ τ} : fP D v hb e ρ (.inr t) ≠ .len i j σ τ := fun h => by
    rcases t with s | s <;> unfold fP at h <;> dsimp only [Sum.elim_inr, Sum.elim_inl] at h <;> rcases h1 : hb ρ s with _ | a <;> rw [h1] at h <;> cases h
  refine ⟨fun q q' k k' i h1 h2 => ?_, fun q i j σ τ h1 => ?_, fun q q' i j σ τ i' j' σ' τ' hq h1 h2 => ?_, fun q q' i σ e₁ σ' e₂ h1 h2 => ?_⟩
  · rcases q with q | s | s
    · rcases q' with q' | s' | s'
      · exact congrArg _ (g.lab q q' k k' i h1 h2)
      · obtain ⟨a, h3, rfl⟩ := L1 h2; exact absurd h1 (B.bun.lab ρ s' a h3 q k)
      · exact absurd h2 N2
    · rcases q' with q' | s' | s'
      · obtain ⟨a, h3, rfl⟩ := L1 h1; exact absurd h2 (B.bun.lab ρ s a h3 q' k')
      · obtain ⟨a, -, h3⟩ := L1 h1; obtain ⟨a', -, h4⟩ := L1 h2; rw [B.bun.inj (h3.trans h4.symm)]
      · exact absurd h2 N2
    · exact absurd h1 N2
  · rcases q with q | t
    · exact g.ne q i j σ τ h1
    · exact absurd h1 N3
  · rcases q with q | t
    · rcases q' with q' | t'
      · exact g.len q q' i j σ τ i' j' σ' τ' (fun h => hq (congrArg _ h)) h1 h2
      · exact absurd h2 N3
    · exact absurd h1 N3
  · rcases q with q | s | s
    · rcases q' with q' | s' | s'
      · exact congrArg _ (g.fix q q' i σ e₁ σ' e₂ h1 h2)
      · exact absurd h2 N1
      · obtain ⟨a, h3, rfl⟩ := L2 h2; exact absurd h1 (B.bun.fix ρ s' a h3 q σ e₁)
    · exact absurd h1 N1
    · rcases q' with q' | s' | s'
      · obtain ⟨a, h3, rfl⟩ := L2 h1; exact absurd h2 (B.bun.fix ρ s a h3 q' σ' e₂)
      · exact absurd h2 N1
      · obtain ⟨a, -, h3⟩ := L2 h1; obtain ⟨a', -, h4⟩ := L2 h2; rw [B.bun.inj (h3.trans h4.symm)]

theorem fP_sup (B : PBun D v hb Y₀ avB txB pxB e) (s0 : 0 ≤ c/b) (ρ : D.R) (q) : pr (D.p ρ) (fun ω => ∃ x ∉ D.X₀, (fP D v hb e ρ q).slot ω = some x) ≤ c/b := by
  rcases q with q | t
  · exact D.sup ρ q
  · obtain ⟨s, hs⟩ : ∃ s, t = .inl s ∨ t = .inr s := by rcases t with s | s; exacts [⟨s, .inl rfl⟩, ⟨s, .inr rfl⟩]
    have key : ∀ ω, (∃ x ∉ D.X₀, (fP D v hb e ρ (.inr t)).slot ω = some x) → ∃ a, hb ρ s = some a ∧ (a, ω (v s)) ∉ Y₀ := by
      rintro ω ⟨x, hx, h⟩
      rcases fP_slot h with ⟨q₀, h1, _⟩ | ⟨s', a, h1, h2, h3⟩
      · cases h1
      · have h4 : s' = s := by rcases hs with rfl | rfl <;> rcases h3 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> cases h3 <;> rfl
        subst h4
        exact ⟨a, h1, fun h5 => hx (B.sub _ h5 _ h2)⟩
    rcases h : hb ρ s with _ | a
    · refine ((congrArg _ (funext fun ω => ch_not fun h2 => ?_)).trans (constant (D.p ρ) 0)).trans_le s0
      obtain ⟨a, h3, _⟩ := key ω h2; rw [h] at h3; cases h3
    · refine (pr_mono fun ω h2 => ?_).trans (B.bun.sup ρ s a h)
      obtain ⟨a', h3, h4⟩ := key ω h2; rw [h] at h3; cases h3; exact h4
end

/-- **Rows and bundles as one family**, at the outcome `y`. -/
def Fam.plus (D : Fam P H n r c p₀ b) {S : Type} [Fintype S] (v : S → D.J) (hb : D.R → S → Option (Fin K)) (Y₀ : Finset (Fin K × Fin H)) (avB : Fin K × Fin H → (I → A) → Prop) (txB : Fin K × Fin H → Finset I)
    (pxB : Fin K × Fin H → ℝ) (e : Fin K → ℤ) (B : PBun D v hb Y₀ avB txB pxB e) (hr : 1 ≤ r) (hp1 : p₀ ≤ 1) (y : I → A) (s0 : 0 ≤ c/b) : Fam (pinP H) H n r c p₀ b where
  R := D.R
  J := D.J
  Req := D.Req ⊕ (S ⊕ S)
  fR := D.fR
  fJ := D.fJ
  dJ := D.dJ
  fQ := inferInstance
  f := fP D v hb e
  p := D.p
  cls := D.cls
  W := D.W
  X₀ := D.X₀
  av z ω := ω z = true ∨ (D.av z y ∨ ∃ p ∈ bunLoc e z, avB p y)
  tx z := {z}
  px _ := 1
  cR := D.cR
  cX := D.cX
  cQ := by rw [Fintype.card_sum, Fintype.card_sum]; have := B.cQ2; omega
  p0 _ _ := hp1
  p1 _ _ := le_rfl
  dep x _ := pin_dep x _
  mn x _ := pin_mn x _
  txc x _ := (card_singleton x).trans_le hr
  few t := pin_few hr _ t
  ind := fP_ind B
  spr := D.spr
  sup := fP_sup B s0
  cap x hx := (fP_load x).trans_le (B.cap1 x hx)

/-- Requests in the windows, bundles included. -/
def colP (D : Fam P H n r c p₀ b) {S : Type} [Fintype S] (v : S → D.J) (hb : D.R → S → Option (Fin K)) (e : Fin K → ℤ) (i : Fin n) (ρ : D.R) (ω : D.J → Fin H) : ℝ := ∑ q, ch (∃ x, (fP D v hb e ρ q).slot ω = some x ∧ D.W i x)

section
variable {D : Fam P H n r c p₀ b} {S : Type} [Fintype S] {v : S → D.J} {hb : D.R → S → Option (Fin K)} {e : Fin K → ℤ} {Y₀ : Finset (Fin K × Fin H)} {avB : Fin K × Fin H → (I → A) → Prop} {txB : Fin K × Fin H → Finset I} {pxB : Fin K × Fin H → ℝ}

theorem colP_le (B : PBun D v hb Y₀ avB txB pxB e) (i ρ ω) : colP D v hb e i ρ ω ≤ r :=
  (sum_le_sum fun _ _ => ch_le _).trans (by rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_sum, Fintype.card_sum]; exact Nat.cast_le.2 (by have := B.cQ2; omega))

theorem plus_load (B : PBun D v hb Y₀ avB txB pxB e) (hr : 1 ≤ r) (hp1 : p₀ ≤ 1) (y : I → A) (s0 : 0 ≤ c/b) (z) :
    (D.plus v hb Y₀ avB txB pxB e B hr hp1 y s0).load z = D.load z + ∑ p ∈ bunLoc e z, ∑ ρ, ∑ s, pr (D.p ρ) (fun ω => hb ρ s = some p.1 ∧ ω (v s) = p.2) := by
  refine Eq.trans ?_ (fP_load (D := D) (v := v) (hb := hb) (e := e) z)
  rfl

theorem plus_of (B : PBun D v hb Y₀ avB txB pxB e) (b0 : 0 < b) (hc : 1 ≤ c) (hr : 1 ≤ r) {z : ℝ} (ht : D.Tame z) (hr1 : 1 ≤ r) (hp1 : p₀ ≤ 1) (s0 : 0 ≤ c/b) {y : I → A} {e' : ℝ} (h : (sysB B.bun b0 hc hr ht).PlacedF y (colP D v hb e) e') :
    (D.plus v hb Y₀ avB txB pxB e B hr1 hp1 y s0).Done (pin0 H) e' := by
  obtain ⟨M, g, h1, h2, h3, h4⟩ := h
  have key {ρ : D.R} (hρ : ρ ∈ M) {q x} (h : (D.f ρ q).slot (g ρ) = some x) : x ∈ D.X₀ := Classical.byContradiction fun hx => (h1 ρ hρ).1.1 (.inl ⟨q, .inr ⟨x, hx, h⟩⟩)
  have keyB {ρ : D.R} (hρ : ρ ∈ M) {s a} (h : hb ρ s = some a) : (a, g ρ (v s)) ∈ Y₀ := Classical.byContradiction fun hx => (h1 ρ hρ).1.1 (.inr ⟨s, a, h, hx⟩)
  have tk {ρ : D.R} (hρ : ρ ∈ M) {s a} (h : hb ρ s = some a) : slB D v hb Y₀ ρ (.inr s) (g ρ) = some (.inr ⟨_, keyB hρ h⟩) := slB_rr.2 ⟨h, rfl⟩
  have ll {ρ : D.R} {q ω} {x : {x // x ∈ D.X₀}} (h : (D.f ρ q).slot ω = some x.1) : slB D v hb Y₀ ρ (.inl q) ω = some (.inl x) := slB_ll.2 h
  have avS {ρ : D.R} (hρ : ρ ∈ M) {q x} (h : (D.f ρ q).slot (g ρ) = some x) : D.av x y := (h1 ρ hρ).2 (.inl q) (.inl ⟨x, key hρ h⟩) (ll h)
  have avT {ρ : D.R} (hρ : ρ ∈ M) {s a} (h : hb ρ s = some a) : avB (a, g ρ (v s)) y := (h1 ρ hρ).2 (.inr s) (.inr ⟨_, keyB hρ h⟩) (tk hρ h)
  -- a slot stands for one request
  have uq {ρ ρ' : D.R} (hρ : ρ ∈ M) (hρ' : ρ' ∈ M) {q q' x} (h : (fP D v hb e ρ q).slot (g ρ) = some x) (h' : (fP D v hb e ρ' q').slot (g ρ') = some x) : ρ = ρ' ∧ q = q' := by
    have tok {q₀ q₀' : D.Req ⊕ S} {X} (e1 : slB D v hb Y₀ ρ q₀ (g ρ) = some X) (e2 : slB D v hb Y₀ ρ' q₀' (g ρ') = some X) : ρ = ρ' ∧ q₀ = q₀' := by
      by_cases hρρ : ρ = ρ'
      · subst hρρ; exact ⟨rfl, (h1 ρ hρ).1.2 _ _ _ e1 e2⟩
      · exact absurd e2 (h2 ρ hρ ρ' hρ' hρρ _ _ _ e1)
    rcases fP_slot h with ⟨q₀, rfl, h5⟩ | ⟨s, a, h5, h6, h7⟩
    · rcases fP_slot h' with ⟨q₀', rfl, h5'⟩ | ⟨s', a', h5', h6', -⟩
      · obtain ⟨e1, e2⟩ := tok (X := .inl ⟨x, key hρ h5⟩) (ll h5) (slB_ll.2 h5')
        exact ⟨e1, by rw [Sum.inl_injective e2]⟩
      · exact absurd (avT hρ' h5') (B.dj1 _ _ _ h6' (avS hρ h5))
    · rcases fP_slot h' with ⟨q₀', rfl, h5'⟩ | ⟨s', a', h5', h6', h7'⟩
      · exact absurd (avT hρ h5) (B.dj1 _ _ _ h6 (avS hρ' h5'))
      · have h8 := B.dj2 _ _ _ _ h6 h6' (avT hρ h5) (avT hρ' h5')
        obtain ⟨e1, e2⟩ := tok (tk hρ h5) ((tk hρ' h5').trans (congrArg (fun p => some (Sum.inr p)) (Subtype.ext h8.symm)))
        have e2 := Sum.inr_injective e2; subst e2
        refine ⟨e1, ?_⟩
        rcases h7 with ⟨rfl, h9⟩ | ⟨rfl, h9⟩ <;> rcases h7' with ⟨rfl, h9'⟩ | ⟨rfl, h9'⟩
        · rfl
        · exact absurd (h9.symm.trans h9') (by decide)
        · exact absurd (h9.symm.trans h9') (by decide)
        · rfl
  refine ⟨M, g, fun ρ hρ => ⟨fun q hq => ?_, fun q x h => ?_, fun q q' x hq h h' => hq (uq hρ hρ h h').2⟩, fun ρ hρ ρ' hρ' hne q q' x h h' => hne (uq hρ hρ' h h').1, h3, fun i => ?_⟩
  · -- no bad length
    have hq : (fP D v hb e ρ q).bad (g ρ) := hq
    rcases q with q | s | s
    · exact (h1 ρ hρ).1.1 (.inl ⟨q, .inl hq⟩)
    · unfold fP at hq; dsimp only [Sum.elim_inr, Sum.elim_inl] at hq
      rcases h5 : hb ρ s with _ | a <;> rw [h5] at hq <;> exact hq
    · unfold fP at hq; dsimp only [Sum.elim_inr, Sum.elim_inl] at hq
      rcases h5 : hb ρ s with _ | a <;> rw [h5] at hq
      · exact hq
      · have h6 := B.rng _ (keyB hρ h5)
        have hq : hubDist (e a) (g ρ (v s)) = 0 ∨ H ≤ hubDist (e a) (g ρ (v s)) := hq
        dsimp only at h6; omega
  · have h : (fP D v hb e ρ q).slot (g ρ) = some x := h
    rcases fP_slot h with ⟨q₀, rfl, h5⟩ | ⟨s, a, h5, h6, -⟩
    · exact ⟨key hρ h5, pin_av.2 (.inl (avS hρ h5))⟩
    · exact ⟨B.sub _ (keyB hρ h5) _ h6, pin_av.2 (.inr ⟨_, h6, avT hρ h5⟩)⟩
  · have h5 := h4 i
    have h6 : ∀ ρ, mean (D.p ρ) (colP D v hb e i ρ) = ∑ q, pr (D.p ρ) fun ω => ∃ x, (fP D v hb e ρ q).slot ω = some x ∧ D.W i x := fun ρ => mean_sum _ _ _
    have h7 : ∑ ρ, mean (D.p ρ) (colP D v hb e i ρ) - e' ≤ ∑ ρ ∈ M, colP D v hb e i ρ (g ρ) := h5
    simp only [h6] at h7; exact h7
end
/-- **Placing one family with bundles**, as the combined family. -/
theorem place_plus (n r : ℕ) {c p₀ ε η : ℝ} (hr : 1 ≤ r) (hc : 1 ≤ c) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) (hε : 0 < ε) (hη : 0 < η) : ∃ z : ℝ, 0 < z ∧ ∃ U₀ : ℕ, 1 ≤ U₀ ∧ ∀ U ≥ U₀, ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (P : I → Law A) (H K : ℕ) (D : Fam P H n r c p₀ U) {S : Type} [Fintype S] (v : S → D.J) (hb : D.R → S → Option (Fin K)) (Y₀ : Finset (Fin K × Fin H)) (avB : Fin K × Fin H → (I → A) → Prop) (txB : Fin K × Fin H → Finset I) (pxB : Fin K × Fin H → ℝ) (hr1 : 1 ≤ r) (hp1 : p₀ ≤ 1) (e : Fin K → ℤ) (B : PBun D v hb Y₀ avB txB pxB e),
      D.Tame z → prob (product P) (fun y => ¬ (D.plus v hb Y₀ avB txB pxB e B hr1 hp1 y (div_nonneg (zero_le_one.trans hc) (Nat.cast_nonneg U))).Done (pin0 H) (ε*U)) ≤ η := by
  obtain ⟨z, z0, U₀, h⟩ := place_scalesF n r (C := 6*r^3*c^3) (by positivity) hp hp1 hε hη
  refine ⟨z, z0, max U₀ 1, le_max_right _ _, fun U hU I A _ _ _ P H K D S _ v hb Y₀ avB txB pxB hr1 hp1 e B ht => ?_⟩
  have U1 : 1 ≤ U := (le_max_right _ _).trans hU
  have hbj (j : ℕ) : (0:ℝ) < (2^j*U : ℕ) := Nat.cast_pos.2 (Nat.mul_pos (pow_pos two_pos j) U1)
  -- the system at the scale `0`
  have cast : ∀ b' : ℝ, (U:ℝ) = b' → 0 < b' → ∃ (D' : Sys P n r (6*r^3*c^3) p₀ z b') (F : Fin n → D'.R → D'.Ω → ℝ), (∀ i ρ ω, 0 ≤ F i ρ ω) ∧ (∀ i ρ ω, F i ρ ω ≤ r) ∧ ∀ y, D'.PlacedF y F (ε*b') → (D.plus v hb Y₀ avB txB pxB e B hr1 hp1 y (div_nonneg (zero_le_one.trans hc) (Nat.cast_nonneg U))).Done (pin0 H) (ε*U) := fun b' eb b0 => by
    subst eb; exact ⟨sysB B.bun b0 hc hr ht, colP D v hb e, fun _ _ _ => sum_nonneg fun _ _ => ch_nn _, colP_le B, fun y hy => plus_of B b0 hc hr ht hr1 hp1 _ hy⟩
  obtain ⟨D₀, F₀, f0, f1, h₀⟩ := cast ((2^0*U : ℕ) : ℝ) (by rw [pow_zero, one_mul]) (hbj 0)
  have nT (j : ℕ) : (noFam P H n r c p₀ (Nat.cast_nonneg (2^(j+1)*U))).Tame z := Fam.tame_of z0.le (hbj _) hc fun ρ => ρ.elim
  let Dn : ∀ j : ℕ, Fam P H n r c p₀ ((2^(j+1)*U : ℕ) : ℝ) := fun j => noFam P H n r c p₀ (Nat.cast_nonneg _)
  let D' : ∀ j : ℕ, Sys P n r (6*r^3*c^3) p₀ z ((2^j*U : ℕ) : ℝ) := fun j => match j with
    | 0 => D₀
    | j+1 => sysB (noHBun (K := K) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg (2^(j+1)*U))) (hbj _) hc hr (nT j)
  let F' : ∀ j, Fin n → (D' j).R → (D' j).Ω → ℝ := fun j => match j with
    | 0 => F₀
    | j+1 => (Dn j).col
  refine le_trans (mono (product P) fun y => ?_) (h U ((le_max_left _ _).trans hU) 1 P D' F' (fun j => match j with
    | 0 => f0
    | j+1 => (Dn j).col_nn) fun j => match j with
    | 0 => f1
    | j+1 => (Dn j).col_le)
  by_cases h1 : (D.plus v hb Y₀ avB txB pxB e B hr1 hp1 y (div_nonneg (zero_le_one.trans hc) (Nat.cast_nonneg U))).Done (pin0 H) (ε*U)
  · rw [if_neg (not_not.2 h1)]; split_ifs; exacts [zero_le_one, le_rfl]
  · rw [if_pos h1, if_pos ⟨0, one_pos, fun h4 => h1 (h₀ y h4)⟩]
end LargeTrees.LongChains
