import LargeTrees.LongChains.Greedy.FromLists

/-!
# Classes 3/4: the greedy items in a good order

The packets form a rooted forest: the link `l` joins the packet `b l` to its previous packet or to the start. **`Frs.items`**: the items in an order in which every packet comes after its previous one.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {V 𝓛 : Type} [Fintype V] [Fintype 𝓛] {H N : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V}

/-- Rooted forest of packets; `t` is the only packet without a link upwards. -/
structure Frs (H N : ℕ) (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (t : V) (rk : V → ℕ) : Prop where
  inj : Function.Injective b
  up : ∀ v, v ≠ t ↔ ∃ l, b l = v
  rk : ∀ l p, a l = .inr p → rk p < rk (b l)
  con : ∀ l c, a l = .inl c → (c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N

variable {t : V} {rk : V → ℕ}

theorem Frs.card (h : Frs H N a b t rk) : Fintype.card 𝓛 + 1 = Fintype.card V := by
  have h1 : (univ.image b : Finset V) = univ.erase t := by
    ext v; rw [mem_image, mem_erase, h.up]; simp
  have h2 := card_image_of_injective (univ : Finset 𝓛) h.inj
  rw [h1, card_erase_of_mem (mem_univ _), card_univ, card_univ] at h2
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨t⟩
  omega

omit [Fintype V] [Fintype 𝓛] in
theorem Frs.uq (h : Frs H N a b t rk) (l l' : 𝓛) (v : V) : (a l = .inr v ∧ b l = b l' ∧ a l' = .inr v ∨ a l = a l' ∧ b l = b l' ∨ a l = .inr (b l') ∧ a l' = .inr (b l)) → l = l' := by
  rintro (⟨-, h1, -⟩ | ⟨-, h1⟩ | ⟨h1, h2⟩)
  · exact h.inj h1
  · exact h.inj h1
  · have := h.rk _ _ h1; have := h.rk _ _ h2; omega

/-- Enumeration of a finite set, sorted by a key. -/
theorem sorted_enum {α : Type} (F : Finset α) (key : α → ℕ) (d : α) : ∃ f : ℕ → α, (∀ i < F.card, f i ∈ F) ∧ (∀ x ∈ F, ∃ i < F.card, f i = x) ∧ (∀ i < F.card, ∀ j < F.card, f i = f j → i = j) ∧ ∀ i < F.card, ∀ j ≤ i, key (f j) ≤ key (f i) := by
  let g : Fin F.card → α := fun i => (F.equivFin.symm (Tuple.sort (fun i => key (F.equivFin.symm i)) i) : α)
  have gi : Function.Injective g := fun i j e => (Tuple.sort _).injective (F.equivFin.symm.injective (Subtype.ext e))
  refine ⟨fun i => if h : i < F.card then g ⟨i, h⟩ else d, fun i hi => ?_, fun x hx => ?_, fun i hi j hj e => ?_, fun i hi j hj => ?_⟩
  · dsimp only; rw [dif_pos hi]; exact (F.equivFin.symm _).2
  · obtain ⟨i, hi⟩ := (Tuple.sort (fun i => key (F.equivFin.symm i))).surjective (F.equivFin ⟨x, hx⟩)
    refine ⟨i.1, i.2, ?_⟩
    dsimp only; rw [dif_pos i.2]
    show ((F.equivFin.symm (Tuple.sort (fun i => key (F.equivFin.symm i)) i) : F) : α) = x
    rw [hi, Equiv.symm_apply_apply]
  · dsimp only at e; rw [dif_pos hi, dif_pos hj] at e; exact congrArg Fin.val (gi e)
  · have hj' : j < F.card := by omega
    dsimp only; rw [dif_pos hi, dif_pos hj']
    exact Tuple.monotone_sort (fun i => key (F.equivFin.symm i)) (show (⟨j, hj'⟩ : Fin F.card) ≤ ⟨i, hi⟩ from hj)

omit [Fintype V] in
/-- **Items in a good order.** `F`: the items; every link with an end at a packet of an item that is not its centre leads to a packet outside `S` and all items. Every centre has at most `B` children in `S`. -/
theorem Frs.items (h : Frs H N a b t rk) {S : Finset V} (F : Finset (V ⊕ (V × V × V))) {B : ℕ} (dj : ∀ k ∈ F, Disjoint (itS k) S) (dd : ∀ k ∈ F, ∀ k' ∈ F, k ≠ k' → Disjoint (itS k) (itS k'))
    (gd : ∀ c s s', .inr (c, s, s') ∈ F → c ≠ s ∧ c ≠ s' ∧ s ≠ s') (sd : ∀ k ∈ F, ∀ v ∈ itS k, v ≠ itC k → ∀ l, (b l = v → ∃ p, a l = .inr p ∧ p ∉ S ∧ ∀ k' ∈ F, p ∉ itS k') ∧ (a l = .inr v → b l ∉ S ∧ ∀ k' ∈ F, b l ∉ itS k'))
    (kid : ∀ k ∈ F, (univ.filter fun l => a l = .inr (itC k) ∧ b l ∈ S).card ≤ B) :
    ∃ kd : ℕ → V ⊕ (V × V × V), Items H a b S kd F.card (B+1) N ∧ upto S (fun i => itS (kd i)) F.card = S ∪ F.biUnion itS ∧ ∀ k, k ∈ F ↔ ∃ i < F.card, kd i = k := by
  obtain ⟨f, f1, f2, f3, f4⟩ := sorted_enum F (fun k => rk (itC k)) (.inl t)
  have um {i : ℕ} (hi : i ≤ F.card) {v : V} (hv : v ∈ upto S (fun i => itS (f i)) i) : v ∈ S ∨ ∃ j < i, v ∈ itS (f j) := by
    rcases mem_union.1 hv with hv | hv
    · exact .inl hv
    · obtain ⟨j, hj, hv⟩ := mem_biUnion.1 hv; exact .inr ⟨j, mem_range.1 hj, hv⟩
  have inn : ∀ i < F.card, ∀ l, b l ∈ itS (f i) → ∀ v ∈ itS (f i), a l ≠ .inr v := fun i hi l hl v hv e => by
    by_cases h1 : b l = itC (f i)
    · by_cases h2 : v = itC (f i)
      · have := h.rk _ _ e; rw [h1, h2] at this; exact lt_irrefl _ this
      · exact ((sd _ (f1 i hi) v hv h2 l).2 e).2 _ (f1 i hi) hl
    · obtain ⟨p, e1, -, e2⟩ := (sd _ (f1 i hi) _ hl h1 l).1 rfl
      have := Sum.inr.inj (e.symm.trans e1); subst this
      exact e2 _ (f1 i hi) hv
  -- ends of a new link
  have new {i : ℕ} (hi : i < F.card) {l : 𝓛} (hl : l ∈ fresh a b S (fun i => itS (f i)) i) : b l = itC (f i) ∨ (a l = .inr (itC (f i)) ∧ b l ∈ S) := by
    obtain ⟨-, ⟨g1, g2⟩, g3⟩ := mem_filter.1 hl
    have old {v : V} (hv : v ∈ upto S (fun i => itS (f i)) (i+1)) : v ∈ upto S (fun i => itS (f i)) i ∨ v ∈ itS (f i) := by
      rcases um hi hv with h1 | ⟨j, hj, h1⟩
      · exact .inl (mem_union_left _ h1)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | rfl
        · exact .inl (mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 h2, h1⟩))
        · exact .inr h1
    have out {p : V} (h1 : p ∉ S) (h2 : ∀ k' ∈ F, p ∉ itS k') : p ∉ upto S (fun i => itS (f i)) (i+1) := fun h3 => by
      rcases um hi h3 with h4 | ⟨j, hj, h4⟩
      · exact h1 h4
      · exact h2 _ (f1 j (by omega)) h4
    by_cases c1 : b l ∈ itS (f i)
    · by_cases c2 : b l = itC (f i)
      · exact .inl c2
      · obtain ⟨p, e1, e2, e3⟩ := (sd _ (f1 i hi) _ c1 c2 l).1 rfl
        exact absurd (g1 p e1) (out e2 e3)
    · have c2 := (old g2).resolve_right c1
      have c3 : ∃ v ∈ itS (f i), a l = .inr v := by
        by_contra h1; push_neg at h1
        exact g3 ⟨fun v hv => (old (g1 v hv)).resolve_right fun h2 => h1 v h2 hv, c2⟩
      obtain ⟨v, hv, e⟩ := c3
      by_cases c4 : v = itC (f i)
      · subst c4
        refine .inr ⟨e, ?_⟩
        rcases um hi.le c2 with h1 | ⟨j, hj, h1⟩
        · exact h1
        · exfalso
          by_cases c5 : b l = itC (f j)
          · have h2 := h.rk _ _ e; have h3 := f4 i hi j hj.le
            rw [c5] at h2; omega
          · obtain ⟨p, e1, -, e3⟩ := (sd _ (f1 j (by omega)) _ h1 c5 l).1 rfl
            have := Sum.inr.inj (e.symm.trans e1); subst this
            exact e3 _ (f1 i hi) hv
      · exact absurd g2 (out ((sd _ (f1 i hi) v hv c4 l).2 e).1 ((sd _ (f1 i hi) v hv c4 l).2 e).2)
  refine ⟨f, ⟨fun i hi => dj _ (f1 i hi), fun i hi j hj => dd _ (f1 i hi) _ (f1 j (by omega)) fun e => ?_, fun i hi c s s' e => gd c s s' (e ▸ f1 i hi), inn, fun i hi => ?_, fun i hi l hl => ?_, h.uq, h.con⟩, ?_, fun k => ⟨fun hk => f2 k hk, fun ⟨i, hi, e⟩ => e ▸ f1 i hi⟩⟩
  · have := f3 i hi j (by omega) e; omega
  · have h1 : fresh a b S (fun i => itS (f i)) i ⊆ (univ.filter fun l => a l = .inr (itC (f i)) ∧ b l ∈ S) ∪ univ.filter fun l => b l = itC (f i) := fun l hl => by
      rcases new hi hl with h1 | h1
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add (kid _ (f1 i hi)) (card_le_one.2 fun l hl l' hl' => h.inj ?_)))
    exact (mem_filter.1 hl).2.trans (mem_filter.1 hl').2.symm
  · rcases new hi hl with h1 | h1
    · exact .inl h1
    · exact .inr h1.1
  · ext v
    show v ∈ S ∪ (range F.card).biUnion (fun i => itS (f i)) ↔ _
    rw [mem_union, mem_union, mem_biUnion, mem_biUnion]
    refine or_congr Iff.rfl ⟨fun ⟨i, hi, hv⟩ => ⟨f i, f1 i (mem_range.1 hi), hv⟩, fun ⟨k, hk, hv⟩ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := f2 k hk
    exact ⟨i, mem_range.2 hi, hv⟩

end LargeTrees.LongChains
