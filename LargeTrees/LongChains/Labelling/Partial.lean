import LargeTrees.LongChains.Greedy.PacketsAndGadgets

/-!
# Classes 3/4: partial labellings and their extensions

`Part H a b S q`: the packets of `S` have different labels, the links inside `S` have different lengths in `1, …, H-1`. Steps: `Part.repair` (a pair of packets per missing long length), `Part.greedy` (`greedy_pack`).
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {V 𝓛 : Type} {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V}

structure Part (H : ℕ) (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q : V → ℕ) : Prop where
  lt : ∀ v, q v < H
  inj : Set.InjOn q S
  len : ∀ l, Ins a b S l → 0 < llen a b q l ∧ llen a b q l < H
  linj : Set.InjOn (llen a b q) {l | Ins a b S l}

theorem Ins.mono {S S' : Finset V} (h : S ⊆ S') {l : 𝓛} (hl : Ins a b S l) : Ins a b S' l := ⟨fun v hv => h (hl.1 v hv), h hl.2⟩

/-- Lengths inside `S` depend on the labels of `S` only. -/
theorem llen_congr {S : Finset V} {q q' : V → ℕ} (h : ∀ v ∈ S, q v = q' v) {l : 𝓛} (hl : Ins a b S l) : llen a b q l = llen a b q' l := by
  unfold llen
  rw [h _ hl.2]
  congr 2
  rcases e : a l with c | v
  · rfl
  · show ((q v : ℕ) : ℤ) = (q' v : ℕ); rw [h v (hl.1 v e)]

/-- **Extension.** New labels and new lengths are different from the old ones and among themselves. -/
theorem Part.ext {S S' : Finset V} {q q' : V → ℕ} (h : Part H a b S q) (hq : ∀ v ∈ S, q' v = q v) (lt : ∀ v, q' v < H)
    (l1 : ∀ v ∈ S', v ∉ S → ∀ u ∈ S, q u ≠ q' v) (l2 : ∀ v ∈ S', v ∉ S → ∀ v' ∈ S', v' ∉ S → q' v = q' v' → v = v')
    (d0 : ∀ l, Ins a b S' l → ¬ Ins a b S l → 0 < llen a b q' l ∧ llen a b q' l < H) (d1 : ∀ l, Ins a b S' l → ¬ Ins a b S l → ∀ k, Ins a b S k → llen a b q k ≠ llen a b q' l)
    (d2 : ∀ l, Ins a b S' l → ¬ Ins a b S l → ∀ l', Ins a b S' l' → ¬ Ins a b S l' → llen a b q' l = llen a b q' l' → l = l') : Part H a b S' q' where
  lt := lt
  inj v hv v' hv' e := by
    by_cases h1 : v ∈ S <;> by_cases h2 : v' ∈ S
    · rw [hq v h1, hq v' h2] at e; exact h.inj h1 h2 e
    · rw [hq v h1] at e; exact absurd e (l1 v' hv' h2 v h1)
    · rw [hq v' h2] at e; exact absurd e.symm (l1 v hv h1 v' h2)
    · exact l2 v hv h1 v' hv' h2 e
  len l hl := by
    by_cases h1 : Ins a b S l
    · rw [llen_congr hq h1]; exact h.len l h1
    · exact d0 l hl h1
  linj l hl l' hl' e := by
    by_cases h1 : Ins a b S l <;> by_cases h2 : Ins a b S l'
    · rw [llen_congr hq h1, llen_congr hq h2] at e; exact h.linj h1 h2 e
    · rw [llen_congr hq h1] at e; exact absurd e (d1 l' hl' h2 l h1)
    · rw [llen_congr hq h2] at e; exact absurd e.symm (d1 l hl h1 l' h2)
    · exact d2 l hl h1 l' hl' h2 e

/-- **Greedy step.** -/
theorem Part.greedy [Fintype 𝓛] {S : Finset V} {q₀ : V → ℕ} (h : Part H a b S q₀) {r N : ℕ} (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ)
    (hP : ∀ x ∈ P, x < H ∧ ∀ v ∈ S, q₀ v ≠ x) (hD : ∀ d ∈ D, 0 < d ∧ d < H ∧ ∀ l, Ins a b S l → llen a b q₀ l ≠ d)
    (hS : ∀ i < N, Disjoint (it i) S) (hd : ∀ i < N, ∀ j < i, Disjoint (it i) (it j)) (hinj : ∀ i < N, ∀ v ∈ it i, ∀ x < H, ∀ x' < H, tm i x v = tm i x' v → x = x')
    (hin : ∀ i < N, ∀ l, b l ∈ it i → ∀ v ∈ it i, a l ≠ .inr v) (hr : ∀ i < N, 2*(fresh a b S it i).card + (it i).card ≤ r)
    (he : ∀ i < N, ∀ q : V → ℕ, Fine H S it i q → r*(r*N) < ((range H).filter fun x => Okay a b S it tm P D i q x).card) :
    ∃ q, Part H a b (upto S it N) q ∧ (∀ v, v ∉ upto S it N \ S → q v = q₀ v) ∧ (∀ v ∈ upto S it N \ S, q v ∈ P) ∧ (∀ l, Ins a b (upto S it N) l → ¬ Ins a b S l → llen a b q l ∈ D) ∧ ∀ i < N, ∃ x < H, ∀ v ∈ it i, q v = tm i x v := by
  obtain ⟨q, h1, h2, h3, h4, h5, h6, h7⟩ := greedy_pack a b S q₀ it tm P D h.lt h.inj (fun x hx => (hP x hx).1) (fun x hx => (hP x hx).2) hS hd hinj hin hr he
  refine ⟨q, h.ext (fun v hv => h2 v fun hv' => (mem_sdiff.1 hv').2 hv) h1 (fun v hv hv' u hu => (hP _ (h3 v (mem_sdiff.2 ⟨hv, hv'⟩))).2 u hu)
    (fun v hv hv' u hu hu' e => h4 (mem_coe.2 (mem_sdiff.2 ⟨hv, hv'⟩)) (mem_coe.2 (mem_sdiff.2 ⟨hu, hu'⟩)) e) (fun l hl hl' => ⟨(hD _ (h5 l hl hl')).1, (hD _ (h5 l hl hl')).2.1⟩)
    (fun l hl hl' k hk => (hD _ (h5 l hl hl')).2.2 k hk) fun l hl hl' k hk hk' => h6 l k hl hl' hk hk', h2, h3, h5, h7⟩

/-- **Repairs.** The length `d ∈ X` is given to the link `e d` between the packets `v d false` and `v d true` with the labels `x d false < x d true`. -/
theorem Part.repair {S : Finset V} {q₀ : V → ℕ} (h : Part H a b S q₀) (X : Finset ℕ) (v : ℕ → Bool → V) (e : ℕ → 𝓛) (x : ℕ → Bool → ℕ)
    (hX : ∀ d ∈ X, 0 < d ∧ d < H ∧ ∀ l, Ins a b S l → llen a b q₀ l ≠ d) (hv : ∀ d ∈ X, ∀ d' ∈ X, ∀ σ σ', v d σ = v d' σ' → d = d' ∧ σ = σ') (hvS : ∀ d ∈ X, ∀ σ, v d σ ∉ S)
    (hx : ∀ d ∈ X, ∀ d' ∈ X, ∀ σ σ', x d σ = x d' σ' → d = d' ∧ σ = σ') (hxS : ∀ d ∈ X, ∀ σ, x d σ < H ∧ ∀ u ∈ S, q₀ u ≠ x d σ) (hd : ∀ d ∈ X, x d true = x d false + d)
    (he : ∀ d ∈ X, ∃ σ, a (e d) = .inr (v d σ) ∧ b (e d) = v d !σ) (hl : ∀ l, Ins a b (S ∪ (X ×ˢ univ).image fun z => v z.1 z.2) l → Ins a b S l ∨ ∃ d ∈ X, l = e d) :
    ∃ q, Part H a b (S ∪ (X ×ˢ univ).image fun z => v z.1 z.2) q ∧ (∀ u, u ∉ (X ×ˢ univ).image (fun z => v z.1 z.2) → q u = q₀ u) ∧ (∀ d ∈ X, ∀ σ, q (v d σ) = x d σ) ∧ ∀ d ∈ X, llen a b q (e d) = d := by
  obtain ⟨q, hq⟩ : ∃ q : V → ℕ, q = fun u => if h : ∃ z : ℕ × Bool, z.1 ∈ X ∧ v z.1 z.2 = u then x h.choose.1 h.choose.2 else q₀ u := ⟨_, rfl⟩
  have im {u} : u ∈ (X ×ˢ univ).image (fun z : ℕ × Bool => v z.1 z.2) ↔ ∃ z : ℕ × Bool, z.1 ∈ X ∧ v z.1 z.2 = u := by
    rw [mem_image]; exact exists_congr fun z => and_congr_left fun _ => by rw [mem_product]; exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  have q1 (d) (hd : d ∈ X) (σ) : q (v d σ) = x d σ := by
    have h1 : ∃ z : ℕ × Bool, z.1 ∈ X ∧ v z.1 z.2 = v d σ := ⟨(d, σ), hd, rfl⟩
    rw [hq]; dsimp only; rw [dif_pos h1]
    obtain ⟨h2, h3⟩ := hv _ h1.choose_spec.1 d hd _ _ h1.choose_spec.2
    rw [h2, h3]
  have q2 (u) (hu : u ∉ (X ×ˢ univ).image (fun z : ℕ × Bool => v z.1 z.2)) : q u = q₀ u := by
    rw [hq]; dsimp only; rw [dif_neg fun h => hu (im.2 h)]
  have q3 (d) (hd' : d ∈ X) : llen a b q (e d) = d := by
    obtain ⟨σ, h1, h2⟩ := he d hd'
    have h3 := hd d hd'
    unfold llen; rw [h1, h2, q1 d hd']
    show ((q (v d σ) : ℕ) - ((x d !σ : ℕ) : ℤ)).natAbs = d
    rw [q1 d hd']; cases σ <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have new {w} (hw : w ∈ S ∪ (X ×ˢ univ).image fun z : ℕ × Bool => v z.1 z.2) (hw' : w ∉ S) : ∃ z : ℕ × Bool, z.1 ∈ X ∧ v z.1 z.2 = w := im.1 ((mem_union.1 hw).resolve_left hw')
  refine ⟨q, h.ext (fun u hu => q2 u fun hu' => by obtain ⟨z, d1, rfl⟩ := im.1 hu'; exact hvS _ d1 _ hu) (fun u => ?_) (fun w hw hw' u hu => ?_) (fun w hw hw' w' h1 h1' e' => ?_)
    (fun l h1 h2 => ?_) (fun l h1 h2 k hk => ?_) fun l h1 h2 l' h1' h2' e' => ?_, q2, q1, q3⟩
  · by_cases hu : u ∈ (X ×ˢ univ).image fun z : ℕ × Bool => v z.1 z.2
    · obtain ⟨z, d1, rfl⟩ := im.1 hu; rw [q1 _ d1]; exact (hxS _ d1 _).1
    · rw [q2 u hu]; exact h.lt u
  · obtain ⟨z, d1, rfl⟩ := new hw hw'; rw [q1 _ d1]; exact (hxS _ d1 _).2 u hu
  · obtain ⟨z, d1, rfl⟩ := new hw hw'; obtain ⟨z', d1', rfl⟩ := new h1 h1'
    rw [q1 _ d1, q1 _ d1'] at e'; obtain ⟨h3, h4⟩ := hx _ d1 _ d1' _ _ e'; rw [h3, h4]
  · obtain ⟨d, d1, rfl⟩ := (hl l h1).resolve_left h2; rw [q3 d d1]; exact ⟨(hX d d1).1, (hX d d1).2.1⟩
  · obtain ⟨d, d1, rfl⟩ := (hl l h1).resolve_left h2; rw [q3 d d1]; exact (hX d d1).2.2 k hk
  · obtain ⟨d, d1, rfl⟩ := (hl l h1).resolve_left h2; obtain ⟨d', d1', rfl⟩ := (hl l' h1').resolve_left h2'
    rw [q3 d d1, q3 d' d1'] at e'; rw [e']

end LargeTrees.LongChains
