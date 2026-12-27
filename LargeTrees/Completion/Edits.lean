import LargeTrees.Completion.Survey

/-! D.3 §1. A support-preserving edit has a representative on at most
three times the single-pool site budget. Colours outside the supports
need not satisfy any additional condition. Compare the arbitrary
post-draw quantifiers of Dumas Graceful/Transfer.after_edits. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Colour Filter

def Secure (q : ℝ) (F : Event) :=
  ∃ ρ : ℝ, 0 < ρ ∧ HighProb q (fun n ω => ∀ σ, Near ρ ω σ → F n σ)

def altered (S T : Finset (Fin n)) := (S \ T) ∪ (T \ S)
def changes (ω : Colouring n) (E P D : Finset (Fin n)) : Finset (Draw n) :=
  ((altered (initE ω) E ∪ altered (initP ω) P).image (Prod.mk false)) ∪
    (altered (initD ω) D).image (Prod.mk true)

def repaint (ω : Colouring n) (E P D : Finset (Fin n)) : Colouring n :=
  fun i => if i ∈ changes ω E P D then
    if i.1 then (if i.2 ∈ D then 1 else 2)
    else if i.2 ∈ P then 1 else if i.2 ∈ E then 0 else 2
    else ω i

variable {ω : Colouring n} {E P D S T : Finset (Fin n)} {q ρ B C δ : ℝ} {F G : Event}

theorem Secure.mono (h : Secure q F) (hi : ∀ᶠ n : ℕ in atTop, ∀ ω, F n ω → G n ω) : Secure q G := by
  obtain ⟨ρ,hρ,h⟩ := h
  refine ⟨ρ,hρ,h.mono ?_⟩
  filter_upwards [hi] with n hn
  exact fun _ hw σ hs => hn σ (hw σ hs)

theorem Secure.and (h : Secure q F) (h' : Secure q G) : Secure q (fun n ω => F n ω ∧ G n ω) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,h'⟩ := h'
  refine ⟨min a b,lt_min ha hb,(h.and h').mono ?_⟩
  filter_upwards with n
  exact fun _ hw σ hs => ⟨hw.1 σ (hs.mono (min_le_left _ _)),
    hw.2 σ (hs.mono (min_le_right _ _))⟩

theorem secure_surveys {Y I : ℕ → Type} [∀ n, Fintype (Y n)] [∀ n, Fintype (I n)]
    (q : ℝ) (S : ∀ n, I n → Survey n (Y n)) (d : ℕ)
    (hb : 0 < B) (hd : 0 < δ)
    (hs : ∀ᶠ n : ℕ in atTop, (Fintype.card (I n):ℝ) ≤ C*(n:ℝ)^d)
    (h : ∀ᶠ n : ℕ in atTop, ∀ j, WeakInfluence (S n j) B) :
    Secure q (fun n σ => ∀ j,
      |score (S n j) σ - forecast (poolLaw q) (S n j)| ≤ δ) := by
  refine ⟨_,radius_pos hd hb,(highProb_surveys q S d hb hd hs h).mono ?_⟩
  filter_upwards with n
  exact fun _ hw σ hs j => hw j σ hs

theorem unaltered {x : Fin n} (hx : x ∉ altered S T) : x ∈ S ↔ x ∈ T := by
  simp only [altered,mem_union,mem_sdiff] at hx
  tauto

theorem Permitted.near (h : Permitted ω ρ E P D) : Near (3*ρ) ω (repaint ω E P D) := by
  refine ⟨changes ω E P D,?_,fun i hi => by simp [repaint,hi]⟩
  have hh : (changes ω E P D).card ≤ editCost (initE ω) E +
      editCost (initP ω) P + editCost (initD ω) D :=
    (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (card_union_le _ _)) card_image_le)
  apply (Nat.cast_le.mpr hh).trans
  push_cast
  linarith only [h.editE,h.editP,h.editD]

theorem Permitted.initE_eq (h : Permitted ω ρ E P D) : initE (repaint ω E P D) = E := by
  ext x
  by_cases hx : (false,x) ∈ changes ω E P D
  · by_cases he : x ∈ E
    · have hh := disjoint_left.mp h.apart he
      simp [initE,repaint,hx,hh,he,h.endpoint he]
    by_cases hh : x ∈ P <;> simp [initE,repaint,hx,he,hh]
  have hh : x ∉ altered (initE ω) E := fun hm => hx (mem_union_left _
    (mem_image_of_mem (Prod.mk false) (mem_union_left _ hm)))
  simpa [initE,repaint,hx] using unaltered hh

theorem initP_eq (ω : Colouring n) (E P D : Finset (Fin n)) : initP (repaint ω E P D) = P := by
  ext x
  by_cases hx : (false,x) ∈ changes ω E P D
  · by_cases hp : x ∈ P <;> by_cases he : x ∈ E <;> simp [initP,repaint,hx,he,hp]
  have hh : x ∉ altered (initP ω) P := fun hm => hx (mem_union_left _
    (mem_image_of_mem (Prod.mk false) (mem_union_right _ hm)))
  simpa [initP,repaint,hx] using unaltered hh

theorem Permitted.initD_eq (h : Permitted ω ρ E P D) : initD (repaint ω E P D) = D := by
  ext x
  by_cases hx : (true,x) ∈ changes ω E P D
  · by_cases hd : x ∈ D
    · simp [initD,repaint,hx,hd,h.lengths hd]
    simp [initD,repaint,hx,hd]
  have hh : x ∉ altered (initD ω) D := fun hm => hx (mem_union_right _
    (mem_image_of_mem (Prod.mk true) hm))
  simpa [initD,repaint,hx] using unaltered hh

theorem Secure.permitted (h : Secure q F) :
    ∃ ρ : ℝ, 0 < ρ ∧ HighProb q (fun n ω =>
      ∀ E P D, Permitted ω ρ E P D →
        ∃ σ, initE σ = E ∧ initP σ = P ∧ initD σ = D ∧ F n σ) := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a/3,by positivity,h.mono ?_⟩
  filter_upwards with n
  intro ω hw E P D hp
  exact ⟨_,hp.initE_eq,initP_eq _ _ _ _,hp.initD_eq,
    hw _ (hp.near.mono (by linarith))⟩

end LargeTrees.Completion
