import LargeTrees.LongChains.Boundary.Bundle
import LargeTrees.LongChains.Boundary.BundlePackets
import LargeTrees.LongChains.Layout.Positions

/-!
# Classes 3/4: the bundles of a layout

`Lay.Fo`: every bundle `r` consists of its centres `cu r c` (units with one packet) and a piece of `K.n` packets of the unit `pu r`, from place `po r` on. `boV`: packets of the variables.
**`Lay.Fo.pk`**: these are bundles in the sense of `BunPk`; `Lay.Fo.st_iff`: status of the packets (field `bst` of `Lay.Rl`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {X R Γ Ix 𝔹 C E J : Type} {F : UF X} {K : Fk C E}

/-- Packet of a variable. -/
def boV (F : UF X) (K : Fk C E) (cu : 𝔹 → C → X) (pu : 𝔹 → X) (po : 𝔹 → ℕ) (r : 𝔹) : K.J → Option Bool → F.P
  | .inl c, none => F.pk (cu r c) 0
  | .inl c, some τ => F.pk (pu r) (po r + K.fl (c, τ))
  | .inr p, _ => F.pk (pu r) (po r + p.1)

/-- Bundles in a layout. -/
structure Lay.Fo (Y : Lay X R Γ Ix 𝔹 K.J) (F : UF X) (cu : 𝔹 → C → X) (pu : 𝔹 → X) (po : 𝔹 → ℕ) : Prop where
  bc : ∀ r c, F.len (cu r c) = 1 ∧ Y.base (cu r c) = none ∧ Y.sp (cu r c) 0 = .b r (.inl c) none
  bp : ∀ r, Y.base (pu r) = none ∧ 1 ≤ po r ∧ po r + K.n < F.len (pu r) ∧ ∀ p : Fin K.n, Y.sp (pu r) (po r + p) = .b r (K.loc p).1 (K.loc p).2
  bo : ∀ x k r i σ, Y.base x = none → k < F.len x → Y.sp x k = .b r i σ → (∃ c, x = cu r c) ∨ (x = pu r ∧ po r ≤ k ∧ k < po r + K.n)
  be : ∀ r e, F.up (cu r (K.e1 e)) = some (.inr (cu r (K.e2 e))) ∨ F.up (cu r (K.e2 e)) = some (.inr (cu r (K.e1 e)))
  bu : ∀ r c c', F.up (cu r c) = some (.inr (cu r c')) → ∃ e, (K.e1 e = c ∧ K.e2 e = c') ∨ (K.e1 e = c' ∧ K.e2 e = c)
  br : ∀ r r' c c', F.up (cu r c) = some (.inr (cu r' c')) → r = r'
  pj : ∀ r r', pu r = pu r' → r = r' ∨ po r + K.n < po r' ∨ po r' + K.n < po r

/-- Packets of a row carry no bundle. -/
theorem sa_b {Y : Lay X R Γ Ix 𝔹 J} {x : X} {k : ℕ} {r i σ} (h : Y.sa x k = .b r i σ) : Y.base x = none := by
  rcases hb : Y.base x with _ | c
  · rfl
  exfalso
  have h1 : ∀ B p, Y.bs c B p ≠ .b r i σ := fun B p h => by
    rcases B with _ | _ | j | γ
    · cases h
    · cases h
    · have h : (if p = 3 ∨ p = 4 then .r j else .g : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h
    · have h : (if p = 1 + Y.ep γ then .s γ false c else if p = 5 + Y.ep γ then .s γ true c else .m c : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h
  have h2 : ∀ o p, Y.zs c o p ≠ .b r i σ := fun o p h => by
    rcases o with _ | j
    · cases h
    · have h : (if p < Y.n₁ then .t c j false (Y.n₁-1-p) else if p < Y.n₁+6 then .i else if p < 2*Y.n₁+6 then .t c j true (p-Y.n₁-6) else .m c : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h
  by_cases hk : k < 8*Y.Zb
  · rw [Lay.sa_blk hb hk] at h; exact h1 _ _ h
  · rw [show k = 8*Y.Zb + (k - 8*Y.Zb) by omega, Lay.sa_zone hb] at h; exact h2 _ _ h

namespace Lay.Fo
variable {Y : Lay X R Γ Ix 𝔹 K.J} {cu : 𝔹 → C → X} {pu : 𝔹 → X} {po : 𝔹 → ℕ} {A : ℕ}

/-- Path packet of a place. -/
theorem loV (ok : K.Ok A) (r : 𝔹) (p : Fin K.n) : boV F K cu pu po r (K.loc p).1 (K.loc p).2 = F.pk (pu r) (po r + p) := by
  by_cases h : ∃ x, K.fl x = p
  · obtain ⟨⟨c, σ⟩, h⟩ := h
    rw [ok.loc_fl h, ← h]; rfl
  · rw [Fk.loc_or h]; rfl

variable (fo : Y.Fo F cu pu po)
include fo

theorem st_bv (ok : K.Ok A) {r : 𝔹} {i : K.J} {σ : Option Bool} (h : σ ≠ none → K.bun.ce i) : Y.st (boV F K cu pu po r i σ) = .b r i σ := by
  obtain ⟨p1, p2, p3, p4⟩ := fo.bp r
  rcases i with c | p
  · rcases σ with _ | τ
    · obtain ⟨h1, h2, h3⟩ := fo.bc r c
      show Y.st (F.pk _ 0) = _
      rw [Lay.st_pk (by omega), Lay.sa_none h2, h3]
    · have h1 := ok.flt (c, τ)
      show Y.st (F.pk (pu r) (po r + K.fl (c, τ))) = _
      rw [Lay.st_pk (by omega), Lay.sa_none p1, p4 ⟨_, h1⟩, ok.loc_fl rfl]
  · obtain rfl : σ = none := by_contra fun h1 => absurd (h h1) (by show ¬ (Sum.inr p : K.J).isLeft = true; simp)
    show Y.st (F.pk (pu r) (po r + p.1)) = _
    have h1 := p.1.2
    rw [Lay.st_pk (by omega), Lay.sa_none p1, p4 p.1, Fk.loc_or p.2]

/-- Packets with the status of a bundle. -/
theorem of_b {x : X} {k : ℕ} (hk : k < F.len x) {r i σ} (h : Y.st (F.pk x k) = .b r i σ) : (∃ c, x = cu r c ∧ k = 0 ∧ i = .inl c ∧ σ = none) ∨ ∃ p : Fin K.n, x = pu r ∧ k = po r + p ∧ i = (K.loc p).1 ∧ σ = (K.loc p).2 := by
  obtain ⟨p1, p2, p3, p4⟩ := fo.bp r
  rw [Lay.st_pk hk] at h
  have hb := sa_b h
  rw [Lay.sa_none hb] at h
  rcases fo.bo _ _ _ _ _ hb hk h with ⟨c, rfl⟩ | ⟨rfl, h2, h3⟩
  · obtain ⟨h4, -, h5⟩ := fo.bc r c
    obtain rfl : k = 0 := by omega
    rw [h5] at h; cases h
    exact .inl ⟨c, rfl, rfl, rfl, rfl⟩
  · obtain ⟨p, rfl⟩ : ∃ p, k = po r + p := ⟨k - po r, by omega⟩
    have h4 := (p4 ⟨p, by omega⟩).symm.trans h
    injection h4 with _ a1 a2
    exact .inr ⟨⟨p, by omega⟩, rfl, rfl, a1.symm, a2.symm⟩
theorem st_iff (ok : K.Ok A) (v : F.P) (r i σ) : Y.st v = .b r i σ ↔ boV F K cu pu po r i σ = v ∧ (σ ≠ none → K.bun.ce i) := by
  constructor
  · intro h
    obtain ⟨x, k, hk, rfl⟩ := UF.pk_ex v
    rcases fo.of_b hk h with ⟨c, rfl, rfl, rfl, rfl⟩ | ⟨p, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, fun h => absurd rfl h⟩
    · refine ⟨loV ok r p, fun h1 => ?_⟩
      by_cases h : ∃ x, K.fl x = p
      · obtain ⟨⟨c, σ⟩, h⟩ := h; rw [ok.loc_fl h]; rfl
      · rw [Fk.loc_or h] at h1; exact absurd rfl h1
  · rintro ⟨rfl, h⟩; exact fo.st_bv ok h

omit fo in
/-- Link of an edge. -/
def _root_.LargeTrees.LongChains.boL (F : UF X) (K : Fk C E) [Nonempty F.Lk] (cu : 𝔹 → C → X) (pu : 𝔹 → X) (po : 𝔹 → ℕ) (r : 𝔹) (e : E ⊕ Fin (K.n-1)) : F.Lk :=
  Classical.epsilon fun l => (F.la l = .inr (boV F K cu pu po r (K.bun.l e) (K.bun.σ e)) ∧ F.lb l = boV F K cu pu po r (K.bun.r e) (K.bun.τ e)) ∨ (F.la l = .inr (boV F K cu pu po r (K.bun.r e) (K.bun.τ e)) ∧ F.lb l = boV F K cu pu po r (K.bun.l e) (K.bun.σ e))

/-- **The bundles.** -/
theorem pk [Fintype X] [Nonempty F.Lk] (ok : K.Ok A) (con : ∀ y c, F.up y = some (.inl c) → Y.st (F.pk y 0) = .g ∨ Y.st (F.pk y 0) = .z ∨ ∃ r, Y.st (F.pk y 0) = .m r) : BunPk F.la F.lb K.bun (boV F K cu pu po) (boL F K cu pu po) := by
  have hl : ∀ r e, (F.la (boL F K cu pu po r e) = .inr (boV F K cu pu po r (K.bun.l e) (K.bun.σ e)) ∧ F.lb (boL F K cu pu po r e) = boV F K cu pu po r (K.bun.r e) (K.bun.τ e)) ∨ (F.la (boL F K cu pu po r e) = .inr (boV F K cu pu po r (K.bun.r e) (K.bun.τ e)) ∧ F.lb (boL F K cu pu po r e) = boV F K cu pu po r (K.bun.l e) (K.bun.σ e)) := fun r e => by
    refine Classical.epsilon_spec (p := fun l : F.Lk => (F.la l = .inr (boV F K cu pu po r (K.bun.l e) (K.bun.σ e)) ∧ F.lb l = boV F K cu pu po r (K.bun.r e) (K.bun.τ e)) ∨ (F.la l = .inr (boV F K cu pu po r (K.bun.r e) (K.bun.τ e)) ∧ F.lb l = boV F K cu pu po r (K.bun.l e) (K.bun.σ e))) ?_
    rcases e with e | p
    · have one : ∀ c, F.lst (cu r c) = F.pk (cu r c) 0 := fun c => by unfold UF.lst; rw [(fo.bc r c).1]
      rcases fo.be r e with h | h
      · obtain ⟨l, h1, h2⟩ := UF.lk_of (.inr ⟨_, _, h, rfl, rfl⟩)
        exact ⟨l, .inr ⟨by rw [h1, one]; rfl, h2⟩⟩
      · obtain ⟨l, h1, h2⟩ := UF.lk_of (.inr ⟨_, _, h, rfl, rfl⟩)
        exact ⟨l, .inl ⟨by rw [h1, one]; rfl, h2⟩⟩
    · obtain ⟨-, -, p3, -⟩ := fo.bp r
      obtain ⟨l, h1, h2⟩ := UF.lk_of (F := F) (.inl ⟨pu r, po r + p.1, by omega, rfl, rfl⟩)
      exact ⟨l, .inl ⟨h1.trans (congrArg Sum.inr (loV ok r ⟨p.1, by omega⟩).symm), h2.trans (loV ok r ⟨p.1+1, by omega⟩).symm⟩⟩
  refine ⟨fun r r' i i' σ σ' h h' e => ?_, fun l c r i σ hc h e => ?_, fun e => ?_, hl, fun l r i σ r' j τ h h' h1 h2 => ?_⟩
  · have h1 := (fo.st_bv ok h).symm.trans ((congrArg Y.st e).trans (fo.st_bv ok h'))
    injection h1 with a1 a2 a3
    exact ⟨a1, a2, a3⟩
  · obtain ⟨y, h1, h2⟩ := UF.la_inl hc
    have h3 := fo.st_bv ok (r := r) h
    rw [← e, h2] at h3
    rcases con y c h1 with h4 | h4 | ⟨_, h4⟩ <;> rw [h4] at h3 <;> cases h3
  · have key : ∀ p : Fin K.n, (K.loc p).2 ≠ none → K.bun.ce (K.loc p).1 := fun p h1 => by
      by_cases h : ∃ x, K.fl x = p
      · obtain ⟨⟨c, σ⟩, h⟩ := h; rw [ok.loc_fl h]; rfl
      · rw [Fk.loc_or h] at h1; exact absurd rfl h1
    rcases e with e | p
    · exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨key _, key _⟩
  · have par := UF.la_inr.1 h1
    have s1 := fo.st_bv ok (r := r) h
    have s2 := fo.st_bv ok (r := r') h'
    rw [h2] at par
    -- the ends of an edge of the bundle determine the link
    have fin : ∀ r e, (boV F K cu pu po r' j τ = boV F K cu pu po r (K.bun.r e) (K.bun.τ e) ∧ F.la l = .inr (boV F K cu pu po r (K.bun.l e) (K.bun.σ e))) ∨ (boV F K cu pu po r' j τ = boV F K cu pu po r (K.bun.l e) (K.bun.σ e) ∧ F.la l = .inr (boV F K cu pu po r (K.bun.r e) (K.bun.τ e))) → l = boL F K cu pu po r e := fun r e h3 =>
      UF.jn_uq (u := boV F K cu pu po r (K.bun.l e) (K.bun.σ e)) (v := boV F K cu pu po r (K.bun.r e) (K.bun.τ e)) (h3.elim (fun h3 => .inl ⟨h3.2, h2.trans h3.1⟩) fun h3 => .inr ⟨h3.2, h2.trans h3.1⟩) (hl r e)
    rcases par with ⟨x, k, hk, e1, e2⟩ | ⟨x, y, hy, e1, e2⟩
    · rw [e1] at s1 h1; rw [e2] at s2 fin
      rcases fo.of_b (by omega) s1 with ⟨c, rfl, -⟩ | ⟨p, rfl, rfl, -⟩
      · have := (fo.bc r c).1; omega
      rcases fo.of_b hk s2 with ⟨c, h3, -⟩ | ⟨p', h3, h4, -⟩
      · have h5 := (fo.bc r' c).1; have h6 := (fo.bp r).2.2.1; rw [h3] at h6; omega
      have h5 : r = r' := by
        rcases fo.pj _ _ h3 with h5 | h5 | h5
        · exact h5
        · have := p.2; omega
        · have := p'.2; omega
      subst h5
      have h6 := p'.2
      refine ⟨r, .inr ⟨p.1, by omega⟩, fin _ _ (.inl ⟨?_, ?_⟩)⟩
      · exact (loV ok r ⟨p.1+1, by omega⟩).symm
      · rw [h1]; exact congrArg Sum.inr (loV ok r ⟨p.1, by omega⟩).symm
    · rw [e1] at s1 h1; rw [e2] at s2 fin
      rcases fo.of_b (UF.lst_lt x) s1 with ⟨c, rfl, -⟩ | ⟨p, rfl, h3, -⟩
      swap; · have h4 := (fo.bp r).2.2.1; have := p.2; omega
      rcases fo.of_b (F.pos y) s2 with ⟨c', rfl, -⟩ | ⟨p', rfl, h3, -⟩
      swap; · have h4 := (fo.bp r').2.1; omega
      obtain rfl := fo.br _ _ _ _ hy
      have one : F.lst (cu r' c) = F.pk (cu r' c) 0 := by unfold UF.lst; rw [(fo.bc r' c).1]
      rw [one] at h1
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := fo.bu _ _ _ hy
      · exact ⟨r', .inl e, fin _ _ (.inr ⟨rfl, h1⟩)⟩
      · exact ⟨r', .inl e, fin _ _ (.inl ⟨rfl, h1⟩)⟩
end Lay.Fo
end LargeTrees.LongChains
