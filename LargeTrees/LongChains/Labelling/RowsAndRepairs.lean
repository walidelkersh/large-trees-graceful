import LargeTrees.LongChains.Finish.LongLengthRepairs
import LargeTrees.LongChains.Finish.MissingDeficits
import LargeTrees.LongChains.Finish.ParityEnd
import LargeTrees.LongChains.Rows.AllPlaced

/-!
# Classes 3/4: the state after the rows and after the repairs

`cutA`, `cutB`: links between the forced part `S₀` and the rest, seen from the rest: the label of the forced end is a constant. **`Part.joinCut`**: a partial labelling of `S` for the cut links joins the one of `S₀`.
`rows_state`: the forced part `S₀` and all placed rows together. `rep_state`: the missing long lengths are paid by reserved edges. After both, the only labels of the pools that are used belong to `S₀`, and no length of the pools is used.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset LargeTrees.Completion RandomTree.Colour
open scoped Classical

variable {V 𝓛 K Kc A : Type} [Fintype V] [Fintype A] {H n r cut : ℕ} {c p₀ qp : ℝ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option Kc}
  {al : Fin 4 × Fin H → Kc → ℝ} {B : K → ℝ} {ι : K → Kc}

section cut
omit [Fintype V]
variable {S₀ S : Finset V} {q₀ : V → ℕ}

/-- First end of a link after cutting at `S₀`. -/
def cutA (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S₀ : Finset V) (q₀ : V → ℕ) (l : 𝓛) : ℤ ⊕ V := match a l with
  | .inl c => .inl c
  | .inr u => if u ∈ S₀ then (if b l ∈ S₀ then .inr u else .inl (q₀ u)) else if b l ∈ S₀ then .inl (q₀ (b l)) else .inr u
/-- Second end of a link after cutting at `S₀`. -/
def cutB (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S₀ : Finset V) (l : 𝓛) : V := match a l with
  | .inl _ => b l
  | .inr u => if u ∉ S₀ ∧ b l ∈ S₀ then u else b l

theorem cut_in {l : 𝓛} (h : Ins a b (S₀ ∪ S) l) (h' : ¬ Ins a b S₀ l) : Ins (cutA a b S₀ q₀) (cutB a b S₀) S l := by
  obtain ⟨h1, h2⟩ := h
  unfold Ins cutA cutB
  rcases ha : a l with c | u
  · exact ⟨fun v hv => (by cases hv), (mem_union.1 h2).resolve_left fun h3 => h' ⟨fun v hv => (by rw [ha] at hv; cases hv), h3⟩⟩
  · have hu := mem_union.1 (h1 u ha)
    dsimp only
    by_cases g1 : u ∈ S₀ <;> by_cases g2 : b l ∈ S₀
    · exact absurd ⟨fun v hv => by rw [ha] at hv; exact Sum.inr.inj hv ▸ g1, g2⟩ h'
    · simp only [g1, g2, if_true, if_false, not_true, false_and]
      exact ⟨fun v hv => (by cases hv), (mem_union.1 h2).resolve_left g2⟩
    · simp only [g1, g2, if_true, if_false, not_false_eq_true, true_and]
      exact ⟨fun v hv => (by cases hv), hu.resolve_left g1⟩
    · simp only [g1, g2, if_false, and_false]
      exact ⟨fun v hv => Sum.inr.inj hv ▸ hu.resolve_left g1, (mem_union.1 h2).resolve_left g2⟩

theorem cut_out (dS : Disjoint S₀ S) {l : 𝓛} (h : Ins (cutA a b S₀ q₀) (cutB a b S₀) S l) : Ins a b (S₀ ∪ S) l ∧ ¬ Ins a b S₀ l := by
  have no {v} (h1 : v ∈ S) : v ∉ S₀ := fun h2 => disjoint_left.1 dS h2 h1
  unfold Ins cutA cutB at h
  rcases ha : a l with c | u
  · rw [ha] at h
    exact ⟨⟨fun v hv => (by rw [ha] at hv; cases hv), mem_union_right _ h.2⟩, fun h3 => no h.2 h3.2⟩
  · rw [ha] at h; dsimp only at h
    have key (h1 : u ∈ S₀ ∪ S) (h2 : b l ∈ S₀ ∪ S) (h3 : ¬ (u ∈ S₀ ∧ b l ∈ S₀)) : Ins a b (S₀ ∪ S) l ∧ ¬ Ins a b S₀ l :=
      ⟨⟨fun v hv => by rw [ha] at hv; exact Sum.inr.inj hv ▸ h1, h2⟩, fun h4 => h3 ⟨h4.1 u ha, h4.2⟩⟩
    by_cases g1 : u ∈ S₀ <;> by_cases g2 : b l ∈ S₀
    · simp only [g1, g2, if_true] at h; exact absurd g1 (no (h.1 u rfl))
    · simp only [g1, g2, not_true, false_and, if_false] at h; exact key (mem_union_left _ g1) (mem_union_right _ h.2) fun h3 => g2 h3.2
    · simp only [g1, g2, not_false_eq_true, true_and, if_true] at h; exact key (mem_union_right _ h.2) (mem_union_left _ g2) fun h3 => g1 h3.1
    · simp only [g1, g2, and_false, if_false] at h; exact key (mem_union_right _ (h.1 u rfl)) (mem_union_right _ h.2) fun h3 => g1 h3.1

theorem cut_len {q q₁ : V → ℕ} (e0 : ∀ v ∈ S₀, q v = q₀ v) (e1 : ∀ v ∈ S, q v = q₁ v) (dS : Disjoint S₀ S) {l : 𝓛} (h : Ins (cutA a b S₀ q₀) (cutB a b S₀) S l) :
    llen (cutA a b S₀ q₀) (cutB a b S₀) q₁ l = llen a b q l := by
  have no {v} (h1 : v ∈ S) : v ∉ S₀ := fun h2 => disjoint_left.1 dS h2 h1
  unfold Ins cutA cutB at h
  unfold llen cutA cutB
  rcases ha : a l with c | u
  · rw [ha] at h; dsimp only at h ⊢; rw [e1 _ h.2]; rfl
  · rw [ha] at h; dsimp only at h ⊢
    by_cases g1 : u ∈ S₀ <;> by_cases g2 : b l ∈ S₀
    · simp only [g1, g2, if_true] at h; exact absurd g1 (no (h.1 u rfl))
    · simp only [g1, g2, not_true, false_and, if_false, if_true] at h ⊢
      show ((q₀ u : ℤ) - q₁ (b l)).natAbs = ((q u : ℤ) - q (b l)).natAbs
      rw [e0 u g1, e1 _ h.2]
    · simp only [g1, g2, not_false_eq_true, true_and, if_true, if_false] at h ⊢
      show ((q₀ (b l) : ℤ) - q₁ u).natAbs = ((q u : ℤ) - q (b l)).natAbs
      rw [e0 _ g2, e1 _ h.2, ← Int.natAbs_neg, neg_sub]
    · simp only [g1, g2, and_false, if_false] at h ⊢
      show ((q₁ u : ℤ) - q₁ (b l)).natAbs = ((q u : ℤ) - q (b l)).natAbs
      rw [e1 u (h.1 u rfl), e1 _ h.2]

/-- **Joining at cut links.** -/
theorem Part.joinCut {q₁ : V → ℕ} (h : Part H a b S₀ q₀) (h' : Part H (cutA a b S₀ q₀) (cutB a b S₀) S q₁) (dS : Disjoint S₀ S) (hL : ∀ v ∈ S₀, ∀ v' ∈ S, q₀ v ≠ q₁ v')
    (hD : ∀ l l', Ins a b S₀ l → Ins (cutA a b S₀ q₀) (cutB a b S₀) S l' → llen a b q₀ l ≠ llen (cutA a b S₀ q₀) (cutB a b S₀) q₁ l') :
    ∃ q, Part H a b (S₀ ∪ S) q ∧ (∀ v ∈ S₀, q v = q₀ v) ∧ ∀ v ∈ S, q v = q₁ v := by
  obtain ⟨q, hq⟩ : ∃ q : V → ℕ, q = fun v => if v ∈ S then q₁ v else q₀ v := ⟨_, rfl⟩
  have e1 : ∀ v ∈ S, q v = q₁ v := fun v hv => by rw [hq]; exact if_pos hv
  have e0 : ∀ v ∈ S₀, q v = q₀ v := fun v hv => by rw [hq]; exact if_neg fun hv' => disjoint_left.1 dS hv hv'
  have new {v} (hv : v ∈ S₀ ∪ S) (h1 : v ∉ S₀) : v ∈ S := (mem_union.1 hv).resolve_left h1
  have L {l} (h1 : Ins a b (S₀ ∪ S) l) (h2 : ¬ Ins a b S₀ l) : Ins (cutA a b S₀ q₀) (cutB a b S₀) S l ∧ llen a b q l = llen (cutA a b S₀ q₀) (cutB a b S₀) q₁ l :=
    ⟨cut_in h1 h2, (cut_len e0 e1 dS (cut_in h1 h2)).symm⟩
  refine ⟨q, h.ext e0 (fun v => ?_) (fun v hv hv' u hu => ?_) (fun v hv hv' u hu hu' e => ?_) (fun l h1 h2 => ?_) (fun l h1 h2 k hk => ?_) fun l h1 h2 l' h1' h2' e => ?_, e0, e1⟩
  · by_cases hv : v ∈ S
    · rw [e1 v hv]; exact h'.lt v
    · have : q v = q₀ v := by rw [hq]; exact if_neg hv
      rw [this]; exact h.lt v
  · rw [e1 v (new hv hv')]; exact hL u hu v (new hv hv')
  · rw [e1 v (new hv hv'), e1 u (new hu hu')] at e; exact h'.inj (new hv hv') (new hu hu') e
  · rw [(L h1 h2).2]; exact h'.len l (L h1 h2).1
  · rw [(L h1 h2).2]; exact hD k l hk (L h1 h2).1
  · rw [(L h1 h2).2, (L h1' h2').2] at e; exact h'.linj (L h1 h2).1 (L h1' h2').1 e

/-- Rows without links to `S₀`. -/
theorem RowPk.cutS {𝓡 : Type} {J Req : 𝓡 → Type} {f : ∀ ρ, Req ρ → Rq (J ρ)} {pv : ∀ ρ, J ρ → Option Bool → V} {lk : ∀ ρ, Req ρ → 𝓛} (pk : RowPk a b f pv lk) (dj : ∀ ρ i σ, Act (f ρ) i σ → pv ρ i σ ∉ S₀)
    (sep : ∀ l ρ i σ, Act (f ρ) i σ → (a l = .inr (pv ρ i σ) → b l ∉ S₀) ∧ (b l = pv ρ i σ → ∀ v ∈ S₀, a l ≠ .inr v)) : RowPk (cutA a b S₀ q₀) (cutB a b S₀) f pv lk := by
  -- links of the rows do not change
  have k1 {l ρ i σ} (h : Act (f ρ) i σ) (h1 : b l = pv ρ i σ) : cutA a b S₀ q₀ l = a l ∧ cutB a b S₀ l = b l := by
    have h2 : b l ∉ S₀ := h1 ▸ dj ρ i σ h
    unfold cutA cutB
    rcases ha : a l with c | u
    · exact ⟨rfl, rfl⟩
    · have h3 : u ∉ S₀ := fun h3 => (sep l ρ i σ h).2 h1 u h3 ha
      simp [h2, h3]
  have k2 {l ρ i σ} (h : Act (f ρ) i σ) (h1 : cutB a b S₀ l = pv ρ i σ) : b l = pv ρ i σ := by
    unfold cutB at h1
    rcases ha : a l with c | u
    · rw [ha] at h1; exact h1
    · rw [ha] at h1; dsimp only at h1
      by_cases h3 : u ∉ S₀ ∧ b l ∈ S₀
      · rw [if_pos h3] at h1; exact absurd h3.2 ((sep l ρ i σ h).1 (by rw [ha, h1]))
      · rw [if_neg h3] at h1; exact h1
  refine ⟨pk.inj, fun l c ρ i σ h1 h2 h3 => ?_, fun ρ q i σ c h => ?_, fun ρ q i j σ τ h => ?_, fun l ρ i σ ρ' j τ h1 h2 h3 h4 => ?_⟩
  · have h4 := k2 h2 h3
    exact pk.ct l c ρ i σ ((k1 h2 h4).1 ▸ h1) h2 h4
  · obtain ⟨h1, h2, h3⟩ := pk.fix ρ q i σ c h
    rw [(k1 h1 h3).1, (k1 h1 h3).2]; exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := pk.real ρ q i j σ τ h
    have h4 : cutA a b S₀ q₀ (lk ρ q) = a (lk ρ q) ∧ cutB a b S₀ (lk ρ q) = b (lk ρ q) := h3.elim (fun h3 => k1 h2 h3.2) fun h3 => k1 h1 h3.2
    rw [h4.1, h4.2]; exact ⟨h1, h2, h3⟩
  · have h5 := k2 h2 h4
    exact pk.all l ρ i σ ρ' j τ h1 h2 ((k1 h2 h5).1 ▸ h3) h5
end cut

/-- Lengths inside the forced part. -/
def lenS (H : ℕ) (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S₀ : Finset V) (q₀ : V → ℕ) : Finset ℕ := (range H).filter fun d => ∃ l, Ins a b S₀ l ∧ llen a b q₀ l = d

omit [Fintype V] in
theorem mem_lenS {S₀ : Finset V} {q₀ : V → ℕ} (h : Part H a b S₀ q₀) {l : 𝓛} (hl : Ins a b S₀ l) : llen a b q₀ l ∈ lenS H a b S₀ q₀ := mem_filter.2 ⟨mem_range.2 (h.len l hl).2, l, hl, rfl⟩

omit [Fintype V] in
theorem of_lenS {S₀ : Finset V} {q₀ : V → ℕ} {d : ℕ} (h : d ∈ lenS H a b S₀ q₀) : ∃ l, Ins a b S₀ l ∧ llen a b q₀ l = d := by
  unfold lenS at h; exact (mem_filter.1 h).2

/-- **State after the rows.** `S₀, q₀`: forced part; `M`: placed rows. -/
structure RowsUp (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (base : (Tr2 H → A) → Completion.Draw H → Hue) (col : Fin 4 × Fin H → (Tr2 H → A) → Option Kc) (ι : K → Kc) (D : ∀ k, Fam P H n r c p₀ (B k)) (pv : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Option Bool → V)
    (y : Tr2 H → A) (e : K → ℝ) (S₀ : Finset V) (q₀ : V → ℕ) (M : Finset ((k : K) × (D k).R)) (g : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Fin H) (q : V → ℕ) : Prop where
  part : Part H a b (S₀ ∪ rowS (famF D) pv M) q
  old : ∀ v ∈ S₀, q v = q₀ v
  val : ∀ ρ ∈ M, ∀ i σ, Act (famF D ρ) i σ → (q (pv ρ i σ) : ℤ) = vl H σ (g ρ i)
  lab : ∀ v ∈ rowS (famF D) pv M, ∃ k z, z.1 ≠ 3 ∧ col z y = some (ι k) ∧ q v ∈ cell H z
  lenU : ∀ l, Ins a b (S₀ ∪ rowS (famF D) pv M) l → ¬ Ins a b S₀ l → ∃ k x, (3, x) ∈ (D k).X₀ ∧ col (3, x) y = some (ι k) ∧ llen a b q l = x.1
  lenE : ∀ ρ ∈ M, ∀ s x, (famF D ρ s).slot (g ρ) = some (3, x) → ∃ l, Ins a b (S₀ ∪ rowS (famF D) pv M) l ∧ llen a b q l = x.1
  hol : ∀ ρ ∈ M, ∀ s i, famF D ρ s = .lab 2 i → ∀ x : Fin H, q (pv ρ i none) = x.1 → (2, x) ∈ (D ρ.1).X₀ ∧ base y (false, x) = 0
  slt : ∀ ρ ∈ M, ∀ s z, (famF D ρ s).slot (g ρ) = some z → col z y = some (ι ρ.1)
  few : ∀ k i, ((univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card : ℝ) ≤ e k + (hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card
  use : ∀ k i, ∑ z ∈ univ.filter ((D k).W i), (D k).load z - (e k + (Fintype.card (D k).Req)*(hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤ (univ.filter fun z => (D k).W i z ∧ ∃ ρ : (D k).R, (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M ∧ ∃ s, ((D k).f ρ s).slot (g ⟨k, ρ⟩) = some z).card

theorem rows_state [Fintype K] (hH : 0 < H) (pal : Pal cut qp P base col al) (D : ∀ k, Fam P H n r c p₀ (B k)) (hι : Function.Injective ι) (hav : ∀ k x y, (D k).av x y → col x y = some (ι k))
    {pv : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Option Bool → V} {lk : ∀ ρ : (k : K) × (D k).R, (D ρ.1).Req → 𝓛} {S₀ : Finset V} {q₀ : V → ℕ} (pk : RowPk (cutA a b S₀ q₀) (cutB a b S₀) (famF D) pv lk) {y : Tr2 H → A} {e : K → ℝ} (hD : ∀ k, (D k).Done y (e k))
    (h0 : Part H a b S₀ q₀) (dj : ∀ ρ i σ, Act (famF D ρ) i σ → pv ρ i σ ∉ S₀) : ∃ M g q, RowsUp a b base col ι D pv y e S₀ q₀ M g q := by
  obtain ⟨M, g, q₁, p1, v1, s1, l1, d1, d2, f1, u1⟩ := rows_all hH pal D hι hav pk (S₀.image q₀) (lenS H a b S₀ q₀) hD
  have mr {v : V} (hv : v ∈ rowS (famF D) pv M) : ∃ ρ i σ, Act (famF D ρ) i σ ∧ pv ρ i σ = v := by
    obtain ⟨ρ, -, i, σ, h1, h2⟩ := mem_rowS.1 hv; exact ⟨ρ, i, σ, h1, h2⟩
  have dS : Disjoint S₀ (rowS (famF D) pv M) := disjoint_right.2 fun v hv => by obtain ⟨ρ, i, σ, h1, rfl⟩ := mr hv; exact dj ρ i σ h1
  have lU : ∀ l, Ins (cutA a b S₀ q₀) (cutB a b S₀) (rowS (famF D) pv M) l → ∃ k x, (3, x) ∈ (D k).X₀ ∧ col (3, x) y = some (ι k) ∧ llen (cutA a b S₀ q₀) (cutB a b S₀) q₁ l = x.1 ∧ x.1 ∉ lenS H a b S₀ q₀ := fun l hl => by
    obtain ⟨ρ, hρ, s, x, h1, h2, h3⟩ := d1 l hl
    exact ⟨ρ.1, x, (s1 ρ hρ s _ h1).1, (s1 ρ hρ s _ h1).2, h2, h3⟩
  obtain ⟨q, p2, o1, o2⟩ := h0.joinCut p1 dS (fun v hv v' hv' h => (l1 v' hv').1 (h ▸ mem_image_of_mem _ hv)) (fun l l' hl hl' h => by
    obtain ⟨k, x, -, -, h2, h3⟩ := lU l' hl'; exact h3 ((h.trans h2) ▸ mem_lenS h0 hl))
  have eL : ∀ l, Ins (cutA a b S₀ q₀) (cutB a b S₀) (rowS (famF D) pv M) l → llen a b q l = llen (cutA a b S₀ q₀) (cutB a b S₀) q₁ l := fun l hl => (cut_len o1 o2 dS hl).symm
  have mS {ρ} (hρ : ρ ∈ M) {i σ} (h : Act (famF D ρ) i σ) : pv ρ i σ ∈ rowS (famF D) pv M := mem_rowS.2 ⟨ρ, hρ, i, σ, h, rfl⟩
  refine ⟨M, g, q, p2, o1, fun ρ hρ i σ h => ?_, fun v hv => ?_, fun l hl hl' => ?_, fun ρ hρ s x h => ?_, fun ρ hρ s i h x hx => ?_, fun ρ hρ s z h => (s1 ρ hρ s z h).2, f1, u1⟩
  · rw [o2 _ (mS hρ h)]; exact v1 ρ hρ i σ h
  · obtain ⟨-, ρ, hρ, s, z, h1, h2, h3⟩ := l1 v hv
    exact ⟨ρ.1, z, h2, (s1 ρ hρ s _ h1).2, by rw [o2 v hv]; exact h3⟩
  · have h1 := cut_in (q₀ := q₀) hl hl'
    obtain ⟨k, x, h2, h3, h4, -⟩ := lU l h1
    exact ⟨k, x, h2, h3, (eL l h1).trans h4⟩
  · obtain ⟨l, h1, h2⟩ := d2 ρ hρ s x h
    exact ⟨l, (cut_out dS h1).1, (eL l h1).trans h2⟩
  · have ac : Act (famF D ρ) i none := ⟨s, 2, h⟩
    have h1 := v1 ρ hρ i none ac
    rw [← o2 _ (mS hρ ac), hx] at h1
    have h2 : x = g ρ i := Fin.ext (Int.ofNat_inj.1 h1)
    have h3 := s1 ρ hρ s (2, g ρ i) (by rw [h]; rfl)
    rw [← h2] at h3
    exact ⟨h3.1, pal.c2 x _ y h3.2⟩

omit [Fintype V] in
/-- **State after the repairs.** `X`: missing deficits; `F`: labels of the forced part. The reserved edges `v k false, v k true` with `k < |X|` are used. -/
theorem rep_state {S₀ S : Finset V} {q₀ q : V → ℕ} {k₀ : Kc} {y : Tr2 H → A} (pal : Pal cut qp P base col al) (hk : ∀ k, ι k ≠ k₀) (hc : H ≤ 2*cut) (hp : Part H a b S q) (hS : S₀ ⊆ S) (old : ∀ v ∈ S₀, q v = q₀ v)
    (lab : ∀ v ∈ S, v ∉ S₀ → ∃ k z, z.1 ≠ 3 ∧ col z y = some (ι k) ∧ q v ∈ cell H z)
    (lenU : ∀ l, Ins a b S l → ¬ Ins a b S₀ l → ∃ k x, col (3, x) y = some (ι k) ∧ llen a b q l = x.1) (len₀ : ∀ l, Ins a b S₀ l → cut < llen a b q₀ l)
    {X : Finset ℕ} (hX : ∀ h, h ∈ X ↔ 0 < h ∧ h + cut < H ∧ ∀ l, Ins a b S l → llen a b q l + h ≠ H) {ν : ℕ → ℝ} (lists : ∀ h ∈ X, ν h*h ≤ ((RS h).filter fun x => RepOk col k₀ h x y).card)
    {νc E₁ : ℕ → ℝ} (cnt : ∀ h ∈ X, ((X.filter fun k => 2*h/3 - 1 < k ∧ k < h).card : ℝ) ≤ νc h*h + E₁ h) (num : ∀ h ∈ X, 2*(νc h*h + E₁ h) + ((RS h).filter fun x => x ∈ S₀.image q₀ ∨ H + x - h ∈ S₀.image q₀).card < ν h*h)
    (v : ℕ → Bool → V) (e : ℕ → 𝓛) {m : ℕ} (hm : X.card ≤ m) (vi : ∀ k < m, ∀ k' < m, ∀ σ σ', v k σ = v k' σ' → k = k' ∧ σ = σ')
    (vS : ∀ k < m, ∀ σ, v k σ ∉ S) (he : ∀ k < m, ∃ σ, a (e k) = .inr (v k σ) ∧ b (e k) = v k !σ) (hl : ∀ l, Ins a b (S ∪ resS v m) l → Ins a b S l ∨ ∃ k < m, l = e k) :
    ∃ q', Part H a b (S ∪ resS v X.card) q' ∧ (∀ u ∈ S, q' u = q u) ∧ Used a b (S ∪ resS v X.card) q' (Pl (base y)) (Dl cut (base y)) (S₀.image q₀) ∅ ∧ ∀ d, cut < d → d < H → ∃ l, Ins a b (S ∪ resS v X.card) l ∧ llen a b q' l = d := by
  obtain ⟨F, hF⟩ : ∃ F, F = S₀.image q₀ := ⟨_, rfl⟩
  obtain ⟨Rv, hRv⟩ : ∃ Rv : Finset ℕ, Rv = (range H).filter fun x => x ∉ F ∧ ∃ z : Fin H, z.1 = x ∧ col (0, z) y = some k₀ := ⟨_, rfl⟩
  obtain ⟨Ls, hLs⟩ : ∃ Ls : ℕ → Finset ℕ, Ls = fun h => (RS h).filter fun x => RepOk col k₀ h x y ∧ x ∉ F ∧ H + x - h ∉ F := ⟨_, rfl⟩
  have X1 : ∀ h ∈ X, 0 < h ∧ 2*h ≤ H ∧ ∀ l, Ins a b S l → llen a b q l + h ≠ H := fun h hh => by obtain ⟨h1, h2, h3⟩ := (hX h).1 hh; exact ⟨h1, by omega, h3⟩
  have cL : ∀ h ∈ X, ((RS h).filter fun x => RepOk col k₀ h x y).card ≤ (Ls h).card + ((RS h).filter fun x => x ∈ S₀.image q₀ ∨ H + x - h ∈ S₀.image q₀).card := fun h hh => by
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    obtain ⟨h2, h3⟩ := mem_filter.1 hx
    by_cases h4 : x ∈ F ∨ H + x - h ∈ F
    · exact mem_union_right _ (mem_filter.2 ⟨h2, hF ▸ h4⟩)
    · rw [hLs]; exact mem_union_left _ (mem_filter.2 ⟨h2, h3, fun h => h4 (.inl h), fun h => h4 (.inr h)⟩)
  have ne : ∀ {z z' : Fin 4 × Fin H} {k}, z.1 ≠ 3 → z'.1 ≠ 3 → col z y = some (ι k) → col z' y = some k₀ → Disjoint (cell H z) (cell H z') := fun h1 h2 h3 h4 =>
    pal.dis _ _ _ _ y h1 h2 (fun h => hk _ (Option.some.inj (h3.symm.trans (h ▸ h4)))) h3 h4
  obtain ⟨q', p1, o1, o2, o3, o4⟩ := repair_fin hp X Rv Ls X1 (fun h hh x hx => by
      rw [hLs] at hx
      obtain ⟨h1, ⟨z, z', h2, h3, h4, h5⟩, h6, h7⟩ := mem_filter.1 hx
      have h8 := (mem_filter.1 h1).2.1; have h9 := (X1 h hh).2.1
      rw [hRv]
      exact ⟨h8, mem_filter.2 ⟨mem_range.2 (h2 ▸ z.2), h6, z, h2, h4⟩, mem_filter.2 ⟨mem_range.2 (by have := z'.2; omega), h7, z', by omega, h5⟩⟩)
    (fun h hh => miss_small (cnt h hh) (c := (Ls h).card/h) (by
        have h0 : (0:ℝ) < h := by exact_mod_cast (X1 h hh).1
        have h1 := lists h hh; have h2 : (((RS h).filter fun x => RepOk col k₀ h x y).card : ℝ) ≤ (Ls h).card + ((RS h).filter fun x => x ∈ S₀.image q₀ ∨ H + x - h ∈ S₀.image q₀).card := by exact_mod_cast cL h hh
        have h3 := num h hh
        rw [div_mul_cancel₀ _ h0.ne']; linarith) (by
        have h0 : (0:ℝ) < h := by exact_mod_cast (X1 h hh).1
        rw [div_mul_cancel₀ _ h0.ne']))
    (fun x hx => by
      rw [hRv] at hx
      obtain ⟨h1, h2, z, rfl, h4⟩ := mem_filter.1 hx
      refine ⟨mem_range.1 h1, fun u hu e => ?_⟩
      by_cases h5 : u ∈ S₀
      · exact h2 (hF ▸ mem_image.2 ⟨u, h5, by rw [← old u h5, e]⟩)
      · obtain ⟨k, z', h6, h7, h8⟩ := lab u hu h5
        exact Set.disjoint_left.1 (ne h6 (show (0 : Fin 4) ≠ 3 by decide) h7 h4) h8 (.inl e))
    v e hm vi vS he hl
  have o1' : ∀ u ∈ S, q' u = q u := fun u hu => o1 u fun h => by obtain ⟨k, hk, σ, rfl⟩ := mem_resS.1 h; exact vS k (hk.trans_le hm) σ hu
  have eL : ∀ l, Ins a b S l → llen a b q' l = llen a b q l := fun l hl => llen_congr o1' hl
  refine ⟨q', p1, o1', ⟨fun u hu hP => ?_, fun l hl hD => ?_⟩, fun d hd hd' => ?_⟩
  · obtain ⟨-, w, hP⟩ := mem_filter.1 hP
    by_cases h5 : u ∈ S₀
    · exact mem_image.2 ⟨u, h5, by rw [o1' u (hS h5), old u h5]⟩
    exfalso
    rcases mem_union.1 hu with h6 | h6
    · obtain ⟨k, z, h7, h8, h9⟩ := lab u h6 h5
      rw [← o1' u h6] at h9
      obtain ⟨i, x⟩ := z
      have h10 : i = 0 ∨ i = 1 ∨ i = 2 := by revert h7; fin_cases i <;> simp
      rcases h10 with rfl | rfl | rfl
      · have h11 : (⟨q' u, w⟩ : Fin H) = x := Fin.ext (h9.resolve_right fun h => absurd (show (0 : Fin 4) = 1 from h.1) (by decide))
        have := pal.c0 x _ y h8; rw [← h11, hP] at this; exact absurd this (by decide)
      · have := (pal.c1 x _ y h8).2 ⟨q' u, w⟩ h9; rw [hP] at this; exact absurd this (by decide)
      · have h11 : (⟨q' u, w⟩ : Fin H) = x := Fin.ext (h9.resolve_right fun h => absurd (show (2 : Fin 4) = 1 from h.1) (by decide))
        have := pal.c2 x _ y h8; rw [← h11, hP] at this; exact absurd this (by decide)
    · have h7 := o2 u h6
      rw [hRv] at h7
      obtain ⟨-, -, z, h8, h9⟩ := mem_filter.1 h7
      have h11 : (⟨q' u, w⟩ : Fin H) = z := Fin.ext h8.symm
      have := pal.c0 z _ y h9; rw [← h11, hP] at this; exact absurd this (by decide)
  · exfalso
    obtain ⟨-, ⟨-, -, h1⟩, w, h2⟩ := mem_filter.1 hD
    by_cases h3 : Ins a b S l
    · by_cases h4 : Ins a b S₀ l
      · rw [eL l h3, llen_congr old h4] at h1
        have := len₀ l h4; omega
      · obtain ⟨k, x, h5, h6⟩ := lenU l h3 h4
        rw [← eL l h3] at h6
        have h7 : (⟨llen a b q' l, w⟩ : Fin H) = x := Fin.ext h6
        exact pal.c3 x _ y h5 (by omega) (h7 ▸ h2)
    · obtain ⟨h, hh, h4⟩ := o4 l hl h3
      have := ((hX h).1 hh).2.1; omega
  · by_cases h1 : H - d ∈ X
    · obtain ⟨l, h2, h3⟩ := o3 _ h1; exact ⟨l, h2, by omega⟩
    · rw [hX] at h1; push_neg at h1
      obtain ⟨l, h2, h3⟩ := h1 (by omega) (by omega)
      exact ⟨l, h2.mono subset_union_left, by rw [eL l h2]; omega⟩

end LargeTrees.LongChains
