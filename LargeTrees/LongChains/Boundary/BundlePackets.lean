import LargeTrees.LongChains.Boundary.Families
import LargeTrees.LongChains.Rows.AllPlaced

/-!
# Classes 3/4: packets and links of the bundles

`Bun.pk`: rows of one bundle type as `RowPk`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {V 𝓛 𝓡 J E : Type} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {B : Bun J E} {q : ℕ}

/-- Packets of a bundle: `bv ρ i none` main packet, `bv ρ i (some σ)` its side if `B.ce i`. -/
structure BunPk (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (B : Bun J E) (bv : 𝓡 → J → Option Bool → V) (bl : 𝓡 → E → 𝓛) : Prop where
  inj : ∀ ρ ρ' i i' σ σ', (σ ≠ none → B.ce i) → (σ' ≠ none → B.ce i') → bv ρ i σ = bv ρ' i' σ' → ρ = ρ' ∧ i = i' ∧ σ = σ'
  ct : ∀ l c ρ i σ, a l = .inl c → (σ ≠ none → B.ce i) → b l ≠ bv ρ i σ
  ce : ∀ e, (B.σ e ≠ none → B.ce (B.l e)) ∧ (B.τ e ≠ none → B.ce (B.r e))
  lk : ∀ ρ e, (a (bl ρ e) = .inr (bv ρ (B.l e) (B.σ e)) ∧ b (bl ρ e) = bv ρ (B.r e) (B.τ e)) ∨ (a (bl ρ e) = .inr (bv ρ (B.r e) (B.τ e)) ∧ b (bl ρ e) = bv ρ (B.l e) (B.σ e))
  all : ∀ l ρ i σ ρ' j τ, (σ ≠ none → B.ce i) → (τ ≠ none → B.ce j) → a l = .inr (bv ρ i σ) → b l = bv ρ' j τ → ∃ ρ₀ e, l = bl ρ₀ e

/-- Packets of the variables. -/
def bnV (bv : 𝓡 → J → Option Bool → V) (ρ : 𝓡) : J ⊕ (Empty × SV q 1) → Option Bool → V
  | .inl i => bv ρ i
  | .inr s => s.1.elim

/-- Links of the requests. -/
def bnL [Nonempty 𝓛] (bl : 𝓡 → E → 𝓛) (ρ : 𝓡) : RowQ E J Empty q 1 → 𝓛
  | .inl _ => Classical.epsilon fun _ => True
  | .inr (.inl e) => bl ρ e
  | .inr (.inr s) => s.1.elim

theorem Bun.act {i : J} {σ : Option Bool} : Act (B.toRow.f (q := q) one_pos) (.inl i) σ ↔ (σ ≠ none → B.ce i) := by
  have key : ∀ x c, B.toRow.f (q := q) one_pos x = .lab c (.inl i) → c = if B.ce i then 1 else 0 := fun x c h => by
    rcases x with j | e | s
    · have h : Rq.lab (if B.ce j then 1 else 0) (Sum.inl j) = Rq.lab c (Sum.inl i) := h
      obtain ⟨h1, h2⟩ := Rq.lab.inj h; rw [← h1, Sum.inl.inj h2]
    · exact absurd (show Rq.len _ _ _ _ = Rq.lab c _ from h) (by simp)
    · exact s.1.elim
  cases σ with
  | none => exact ⟨fun _ h => absurd rfl h, fun _ => ⟨.inl i, _, rfl⟩⟩
  | some τ =>
    refine ⟨fun ⟨x, h⟩ _ => ?_, fun h => ⟨.inl i, ?_⟩⟩
    · by_contra h1; have := key x 1 h; rw [if_neg h1] at this; exact absurd this (by decide)
    · show Rq.lab (if B.ce i then 1 else 0) (Sum.inl i) = _; rw [if_pos (h (by simp))]

/-- **Rows of a bundle type.** -/
theorem BunPk.pk [Nonempty 𝓛] {bv : 𝓡 → J → Option Bool → V} {bl : 𝓡 → E → 𝓛} (h : BunPk a b B bv bl) : RowPk a b (fun _ : 𝓡 => B.toRow.f (q := q) one_pos) (bnV bv) (bnL bl) where
  inj ρ ρ' i i' σ σ' h1 h2 e := by
    rcases i with i | s; swap; · exact s.1.elim
    rcases i' with i' | s; swap; · exact s.1.elim
    obtain ⟨rfl, rfl, rfl⟩ := h.inj ρ ρ' i i' σ σ' (Bun.act.1 h1) (Bun.act.1 h2) e
    rfl
  ct l c ρ i σ hl h1 h2 := by
    rcases i with i | s; swap; · exact s.1.elim
    exact absurd h2 (h.ct l c ρ i σ hl (Bun.act.1 h1))
  fix _ x i σ c hx := absurd hx (B.toRow.f_fix one_pos x i σ c)
  real ρ x i j σ τ hx := by
    rcases x with x | e | s
    · exact absurd (show Rq.lab _ _ = Rq.len i j σ τ from hx) (by simp)
    · have hx : Rq.len (Sum.inl (B.l e)) (Sum.inl (B.r e)) (B.σ e) (B.τ e) = Rq.len i j σ τ := hx
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Rq.len.inj hx
      exact ⟨Bun.act.2 (h.ce e).1, Bun.act.2 (h.ce e).2, h.lk ρ e⟩
    · exact s.1.elim
  all l ρ i σ ρ' j τ h1 h2 h3 h4 := by
    rcases i with i | s; swap; · exact s.1.elim
    rcases j with j | s; swap; · exact s.1.elim
    obtain ⟨ρ₀, e, rfl⟩ := h.all l ρ i σ ρ' j τ (Bun.act.1 h1) (Bun.act.1 h2) h3 h4
    exact ⟨ρ₀, .inr (.inl e), _, _, _, _, rfl, rfl⟩

end LargeTrees.LongChains
