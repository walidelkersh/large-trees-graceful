import LargeTrees.LongChains.Contacts.PathLoads

/-!
# Class 4: labelling from families and supply

Counting deficits in windows. The labelling itself is `side_of4h` in `LongChains/Hubs/Labelling.lean`.
`U = 2 U₁`: a contact of the scale `2^j U` may pay deficits down to half the scale.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- Two filters with any decidability instances. -/
theorem card_fm {α : Type} [Fintype α] {p q : α → Prop} {i : DecidablePred p} {j : DecidablePred q} (h : ∀ a, p a → q a) : (@filter α p i univ).card ≤ (@filter α q j univ).card :=
  card_le_card fun a ha => (@mem_filter _ _ j _ _).2 ⟨mem_univ _, h a ((@mem_filter _ _ i _ _).1 ha).2⟩

section sup
variable {J E A : Type} [Fintype J] [DecidableEq J] [Fintype E] [Fintype A] {B : SBun J E} {H n r I σ U Aa : ℕ} {c p₀ b₁ : ℝ} {P : Tr2 H → Law A} {Qf : ℕ → ℕ} {η : ℕ → ℝ}

omit [DecidableEq J] in
theorem sb_sub (hη : ∀ j, 0 ≤ η j) {j : ℕ} {X : Finset (Fin 4 × Fin H)} (hX : X = univ.filter fun z => 0 < B.load U Qf η I σ j z) : X ⊆ univ.filter fun z => 0 < B.bun.loadS U Qf η I σ j z := fun z hz => by
  rw [hX] at hz; exact mem_filter.2 ⟨mem_univ _, sb_pos hη (mem_filter.1 hz).2⟩

end sup

variable {V 𝓛 Γ Ix : Type} [Fintype V] [Fintype 𝓛] [Fintype Γ] [Fintype Ix] {H N : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {t : V} {rk : V → ℕ} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}
  {u b' T σ U U₁ I n r Nb sb mJ j₀ j₁ qB qZ X yc U₀ T₁ Te T₀ m nW W nF G₀ nT nS kB : ℕ} {Nw sw Qf : ℕ → ℕ} {η η' : ℕ → ℝ} {X₂ y₂ Wb : ℕ} {εB : ℝ} {c p₀ εe εD δe δl ηe ηl κe κl Ee E₀ r₀ r₁ ρ c₁ qh ε e₀ : ℝ}

end LargeTrees.LongChains
