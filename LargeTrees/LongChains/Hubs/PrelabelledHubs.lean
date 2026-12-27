import LargeTrees.LongChains.Labelling.ForcedPartBounds

/-!
# Classes 3/4: hubs labelled in advance

**`frz_depths`**: depths for the hubs, chosen one after the other from the root on: at least 2 apart, outside a small bad set, and all links between them get different deficits.
**`Fst.add`**: the hubs `W (i, none)` with their gadget sides `W (i, some σ)` join the forced part. Hubs next to each other lie at opposite ends, so all links between them are long.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {Θ : Type}

/-- The deficit of the upper link of `i` is its depth plus this number: the depth of the upper hub, or minus the excess of the contact. -/
def upD (up : Θ → ℤ ⊕ Θ) (p : Θ → ℕ) (i : Θ) : ℤ := Sum.elim (fun c => -c) (fun j => (p j : ℤ)) (up i)

theorem frz_depths [Fintype Θ] (rk : Θ → ℕ) (up : Θ → ℤ ⊕ Θ) (hr : ∀ i j, up i = .inr j → rk j < rk i) {L M : ℕ} (Bad : Finset ℕ) (hM : Bad.card + 4*Fintype.card Θ < M) :
    ∃ p : Θ → ℕ, (∀ i, (L ≤ p i ∧ p i < L+M) ∧ p i ∉ Bad) ∧ (∀ i j, i ≠ j → p i + 2 ≤ p j ∨ p j + 2 ≤ p i) ∧ ∀ i j, (p i : ℤ) + upD up p i = p j + upD up p j → i = j := by
  suffices h : ∀ s : Finset Θ, ∃ p : Θ → ℕ, (∀ i ∈ s, (L ≤ p i ∧ p i < L+M) ∧ p i ∉ Bad) ∧ (∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i + 2 ≤ p j ∨ p j + 2 ≤ p i) ∧ ∀ i ∈ s, ∀ j ∈ s, (p i : ℤ) + upD up p i = p j + upD up p j → i = j by
    obtain ⟨p, h1, h2, h3⟩ := h univ
    exact ⟨p, fun i => h1 i (mem_univ _), fun i j => h2 i (mem_univ _) j (mem_univ _), fun i j => h3 i (mem_univ _) j (mem_univ _)⟩
  intro s
  refine induction_on_max_value rk s ⟨fun _ => 0, by simp, by simp, by simp⟩ fun i s his hmax ⟨p, h1, h2, h3⟩ => ?_
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Finset ℕ, Bd = Bad ∪ s.biUnion fun j => {p j - 1, p j, p j + 1, ((p j : ℤ) + upD up p j - upD up p i).toNat} := ⟨_, rfl⟩
  have c1 : Bd.card < (Ico L (L+M)).card := by
    have h4 : (s.biUnion fun j => ({p j - 1, p j, p j + 1, ((p j : ℤ) + upD up p j - upD up p i).toNat} : Finset ℕ)).card ≤ s.card*4 := card_biUnion_le_card_mul _ _ _ fun j _ => card_le_four
    have h5 : s.card ≤ Fintype.card Θ := card_le_univ s
    rw [hBd, Nat.card_Ico]
    exact ((card_union_le _ _).trans (Nat.add_le_add_left h4 _)).trans_lt (by omega)
  obtain ⟨v, hv, hv'⟩ := exists_mem_not_mem_of_card_lt_card c1
  rw [mem_Ico] at hv
  rw [hBd, mem_union, not_or] at hv'
  have hv2 : ∀ j ∈ s, v ≠ p j - 1 ∧ v ≠ p j ∧ v ≠ p j + 1 ∧ v ≠ ((p j : ℤ) + upD up p j - upD up p i).toNat := fun j hj => by
    have h4 : v ∉ ({p j - 1, p j, p j + 1, ((p j : ℤ) + upD up p j - upD up p i).toNat} : Finset ℕ) := fun h => hv'.2 (mem_biUnion.2 ⟨j, hj, h⟩)
    simpa only [mem_insert, mem_singleton, not_or] using h4
  have pi : Function.update p i v i = v := Function.update_self ..
  have pj : ∀ j ∈ s, Function.update p i v j = p j := fun j hj => Function.update_of_ne (by rintro rfl; exact his hj) ..
  have o : ∀ j, rk j ≤ rk i → upD up (Function.update p i v) j = upD up p j := fun j hj => by
    unfold upD
    rcases h : up j with c | k
    · rfl
    · have h4 := hr j k h
      show ((Function.update p i v k : ℕ) : ℤ) = p k
      rw [Function.update_of_ne fun h5 => by subst h5; omega]
  have new : ∀ j ∈ s, (v + 2 ≤ p j ∨ p j + 2 ≤ v) ∧ (v : ℤ) + upD up p i ≠ p j + upD up p j := fun j hj => by
    obtain ⟨h4, h5, h6, h7⟩ := hv2 j hj
    exact ⟨by omega, fun h => h7 (by omega)⟩
  refine ⟨Function.update p i v, fun j hj => ?_, fun j hj k hk hne => ?_, fun j hj k hk h => ?_⟩
  · rcases mem_insert.1 hj with rfl | hj'
    · rw [pi]; exact ⟨hv, hv'.1⟩
    · rw [pj j hj']; exact h1 j hj'
  · rcases mem_insert.1 hj with rfl | hj' <;> rcases mem_insert.1 hk with rfl | hk'
    · exact absurd rfl hne
    · rw [pi, pj k hk']; exact (new k hk').1
    · rw [pi, pj j hj']; exact (new j hj').1.symm
    · rw [pj j hj', pj k hk']; exact h2 j hj' k hk' hne
  · rcases mem_insert.1 hj with rfl | hj' <;> rcases mem_insert.1 hk with rfl | hk'
    · rfl
    · rw [pi, pj k hk', o _ le_rfl, o k (hmax k hk')] at h; exact absurd h (new k hk').2
    · rw [pi, pj j hj', o _ le_rfl, o j (hmax j hj')] at h; exact absurd h.symm (new j hj').2
    · rw [pj j hj', pj k hk', o j (hmax j hj'), o k (hmax k hk')] at h; exact h3 j hj' k hk' h

/-- Labels of a hub and its sides at depth `p`; `w`: the hub lies at the low end. -/
def frzL (H : ℕ) (w : Bool) (p : ℕ) : Option Bool → ℕ
  | none => if w then p else H - p
  | some true => if w then H - p else p
  | some false => if w then H - 1 - p else p - 1

variable {V 𝓛 : Type} [Fintype V] {H s X y o : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S₁ : Finset V} {q₁ : V → ℕ} {X₂ : ℕ} {Y : Finset ℕ}

omit [Fintype V] in
/-- **Hubs join the forced part.** `up i`: the hub above `i`, or the excess of the contact or of the label of a forced packet above `i` (`0` if the upper link does not lie inside the forced part). -/
theorem Fst.add (f : Fst H s X X₂ y o Y ∅ ∅ a b S₁ q₁) [Fintype Θ] {W : Θ × Option Bool → V} (wi : Function.Injective W) (wS : ∀ x, W x ∉ S₁) (rk : Θ → ℕ) (up : Θ → ℤ ⊕ Θ) (lw : Θ → Bool)
    (hr : ∀ i j, up i = .inr j → rk j < rk i ∧ lw i = !lw j) {N : ℕ} (hN : ∀ i c, up i = .inl c → -(N:ℤ) ≤ c ∧ c ≤ N) (hb : ∀ l l', b l = b l' → l = l')
    (hl : ∀ l, Ins a b (S₁ ∪ univ.image W) l → Ins a b S₁ l ∨ ∃ i, b l = W (i, none) ∧ ((∃ j, a l = .inr (W (j, none)) ∧ up i = .inr j) ∨ ∃ c : ℤ, (a l = .inl c ∨ ∃ u ∈ S₁, a l = .inr u ∧ c = q₁ u) ∧ up i = .inl (if lw i then c - H else -c)))
    {L M : ℕ} (hM : 4*S₁.card + 4*Fintype.card Θ < M) (hL : X₂ + N + 2*s + 1 ≤ L) (hLM : 10*(L+M) < H) (hL3 : L + M ≤ 3*X₂) :
    ∃ q₀, ∃ Y₂ Z₂ : Finset ℕ, Fst H s X X₂ y o Y Y₂ Z₂ a b (S₁ ∪ univ.image W) q₀ ∧ Y₂.card + 2*Z₂.card ≤ 5*Fintype.card Θ ∧ (∀ v ∈ S₁, q₀ v = q₁ v) ∧
      (∀ i, q₀ (W (i, some true)) + q₀ (W (i, none)) = H ∧ q₀ (W (i, some false)) + q₀ (W (i, none)) + 1 = H) ∧
      ∀ i, (L ≤ q₀ (W (i, none)) ∧ q₀ (W (i, none)) < L+M) ∨ (H < q₀ (W (i, none)) + (L+M) ∧ q₀ (W (i, none)) + L ≤ H) := by
  obtain ⟨p, h1, h2, h3⟩ := frz_depths rk up (fun i j h => (hr i j h).1) (L := L) (M := M) ((S₁.image q₁).biUnion fun w => {w, w+1, H-w, H-1-w}) (by
    refine lt_of_le_of_lt (Nat.add_le_add_right ((card_biUnion_le_card_mul _ _ 4 fun w _ => card_le_four).trans (Nat.mul_le_mul_right 4 card_image_le)) _) ?_
    omega)
  have h1' : ∀ i, L ≤ p i ∧ p i < L+M := fun i => (h1 i).1
  have bad : ∀ i, ∀ v ∈ S₁, p i ≠ q₁ v ∧ p i ≠ q₁ v + 1 ∧ p i ≠ H - q₁ v ∧ p i ≠ H - 1 - q₁ v := fun i v hv => by
    have h4 : p i ∉ ({q₁ v, q₁ v + 1, H - q₁ v, H - 1 - q₁ v} : Finset ℕ) := fun h => (h1 i).2 (mem_biUnion.2 ⟨q₁ v, mem_image_of_mem _ hv, h⟩)
    simpa only [mem_insert, mem_singleton, not_or] using h4
  obtain ⟨B, hB⟩ : ∃ B : Θ × Option Bool → ℕ, B = fun x => frzL H (lw x.1) (p x.1) x.2 := ⟨_, rfl⟩
  obtain ⟨q₀, hq⟩ : ∃ q₀ : V → ℕ, q₀ = fun v => if h : ∃ x, W x = v then B h.choose else q₁ v := ⟨_, rfl⟩
  have qW : ∀ x, q₀ (W x) = B x := fun x => by
    have h : ∃ x', W x' = W x := ⟨x, rfl⟩
    rw [hq]; dsimp only; rw [dif_pos h, wi h.choose_spec]
  have qS : ∀ v ∈ S₁, q₀ v = q₁ v := fun v hv => by rw [hq]; exact dif_neg fun ⟨x, h⟩ => wS x (h ▸ hv)
  -- places of the labels
  have Bc : ∀ i o, (B (i, o) = p i ∨ B (i, o) + 1 = p i ∨ B (i, o) + p i = H ∨ B (i, o) + p i + 1 = H) := fun i o => by
    have h4 := h1' i
    rw [hB]; rcases o with _ | _ | _ <;> unfold frzL <;> dsimp only <;> split_ifs <;> omega
  have Bi : ∀ x x', B x = B x' → x = x' := fun ⟨i, o⟩ ⟨i', o'⟩ h => by
    have h4 := h1' i; have h4' := h1' i'
    by_cases e : i = i'
    · subst e
      refine Prod.ext rfl ?_
      rw [hB] at h
      rcases o with _ | _ | _ <;> rcases o' with _ | _ | _ <;> first | rfl | (unfold frzL at h; dsimp only at h; split_ifs at h <;> omega)
    · have h5 := h2 i i' e; have h6 := Bc i o; have h6' := Bc i' o'; omega
  have Bh : ∀ i, B (i, none) = if lw i then p i else H - p i := fun i => by rw [hB]; rfl
  -- deficits
  have dl : ∀ i, (X₂ : ℤ) + 2*s + 1 ≤ p i + upD up p i ∧ (p i : ℤ) + upD up p i < 2*(L+M) := fun i => by
    have h4 := h1' i
    unfold upD
    rcases h : up i with c | j
    · have := hN i c h; show _ ≤ (p i : ℤ) + -c ∧ (p i : ℤ) + -c < _; constructor <;> omega
    · have := h1' j; show _ ≤ (p i : ℤ) + p j ∧ (p i : ℤ) + p j < _; constructor <;> omega
  have hubL : ∀ l i, b l = W (i, none) → ((∃ j, a l = .inr (W (j, none)) ∧ up i = .inr j) ∨ ∃ c : ℤ, (a l = .inl c ∨ ∃ u ∈ S₁, a l = .inr u ∧ c = q₁ u) ∧ up i = .inl (if lw i then c - H else -c)) → (llen a b q₀ l : ℤ) = H - (p i + upD up p i) := fun l i h h' => by
    have h4 := h1' i; have h5 := dl i
    unfold upD at h5 ⊢; unfold llen
    rcases h' with ⟨j, h6, h7⟩ | ⟨c, h6, h7⟩
    · have h8 := (hr i j h7).2; have h9 := h1' j
      rw [h7] at h5 ⊢
      rw [h6, h]; show (((q₀ (W (j, none)) : ℤ) - q₀ (W (i, none))).natAbs : ℤ) = H - ((p i : ℤ) + p j)
      rw [qW, qW, Bh, Bh, h8]
      cases lw j <;> simp only [Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true] <;> omega
    · rw [h7] at h5 ⊢
      have key : ((c - (q₀ (W (i, none)) : ℤ)).natAbs : ℤ) = H - ((p i : ℤ) + -(if lw i then c - H else -c)) := by
        have h5 : (X₂ : ℤ) + 2*s + 1 ≤ (p i : ℤ) + -(if lw i then c - H else -c) := h5.1
        have h8 := hN i _ h7
        rw [qW, Bh]
        cases h9 : lw i <;> rw [h9] at h5 h8 <;> simp only [if_true, if_false, Bool.false_eq_true] at h5 h8 ⊢ <;> omega
      rcases h6 with h6 | ⟨u, hu, h6, rfl⟩
      · rw [h6, h]; exact key
      · rw [h6, h]; rw [← qS u hu] at key ⊢; exact key
  have oldL : ∀ l, Ins a b S₁ l → llen a b q₀ l = llen a b q₁ l ∧ H ≤ llen a b q₁ l + 2*s := fun l h => ⟨llen_congr qS h, (f.len l h).resolve_right (not_mem_empty _)⟩
  have memS : ∀ v ∈ S₁ ∪ univ.image W, v ∈ S₁ ∨ ∃ x, W x = v := fun v hv => (mem_union.1 hv).imp id fun h => by obtain ⟨x, -, h⟩ := mem_image.1 h; exact ⟨x, h⟩
  have lenB : ∀ l, Ins a b (S₁ ∪ univ.image W) l → (Ins a b S₁ l) ∨ ∃ i, b l = W (i, none) ∧ (llen a b q₀ l : ℤ) = H - (p i + upD up p i) := fun l h => (hl l h).imp id fun ⟨i, h4, h5⟩ => ⟨i, h4, hubL l i h4 h5⟩
  refine ⟨q₀, univ.image B, univ.image fun i => (H - (p i + upD up p i) : ℤ).toNat, ⟨⟨fun v => ?_, fun v hv v' hv' h => ?_, fun l h => ?_, fun l h l' h' e => ?_⟩, fun h h4 h5 => ?_, fun l h => ?_, fun z hz => ?_, fun w hw => ?_⟩, ?_, qS, fun i => ?_, fun i => ?_⟩
  · -- labels are below `H`
    by_cases h : ∃ x, W x = v
    · obtain ⟨⟨i, o⟩, rfl⟩ := h
      rw [qW]; have := Bc i o; have := h1' i; omega
    · rw [hq]; dsimp only; rw [dif_neg h]; exact f.part.lt v
  · -- different labels
    have key : ∀ v ∈ S₁, ∀ x, q₀ v ≠ q₀ (W x) := fun v hv ⟨i, o⟩ h => by
      rw [qS v hv, qW] at h
      have h4 := bad i v hv; have h5 := Bc i o; have h6 := f.part.lt v; omega
    rcases memS v hv with h4 | ⟨x, rfl⟩ <;> rcases memS v' hv' with h5 | ⟨x', rfl⟩
    · rw [qS v h4, qS v' h5] at h; exact f.part.inj h4 h5 h
    · exact absurd h (key v h4 x')
    · exact absurd h.symm (key v' h5 x)
    · rw [qW, qW] at h; rw [Bi _ _ h]
  · rcases lenB l h with h4 | ⟨i, -, h4⟩
    · rw [(oldL l h4).1]; exact f.part.len l h4
    · have := dl i; constructor <;> omega
  · -- different lengths
    rcases lenB l h with h4 | ⟨i, h4, h5⟩ <;> rcases lenB l' h' with h6 | ⟨i', h6, h7⟩
    · rw [(oldL l h4).1, (oldL l' h6).1] at e; exact f.part.linj h4 h6 e
    · have h8 := oldL l h4; have := dl i'; rw [h8.1] at e; omega
    · have h8 := oldL l' h6; have := dl i; rw [h8.1] at e; omega
    · have h8 := h3 i i' (by rw [e] at h5; omega)
      subst h8; exact hb _ _ (h4.trans h6.symm)
  · obtain ⟨l, h6, h7⟩ := f.low h h4 h5
    exact ⟨l, h6.mono subset_union_left, by rw [(oldL l h6).1]; exact h7⟩
  · rcases lenB l h with h4 | ⟨i, -, h4⟩
    · exact .inl (by rw [(oldL l h4).1]; exact (oldL l h4).2)
    · exact .inr (mem_image.2 ⟨i, mem_univ _, by rw [← h4]; exact Int.toNat_natCast _⟩)
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hz
    have := dl i; constructor <;> omega
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
    rcases memS v hv with h4 | ⟨⟨i, o⟩, rfl⟩
    · rw [qS v h4]
      exact (f.lab _ (mem_image_of_mem _ h4)).imp_right fun h => h.imp_right fun h => h.imp_right fun h => .inl (h.resolve_right fun h => not_mem_empty _ h.1)
    · rw [qW]
      have h5 := Bc i o; have h6 := h1' i
      exact .inr (.inr (.inr (.inr ⟨mem_image_of_mem _ (mem_univ _), by omega, by omega, by omega⟩)))
  · have h4 : (univ.image B).card ≤ Fintype.card Θ * 3 := card_image_le.trans (by rw [card_univ, Fintype.card_prod]; rfl)
    have h5 : (univ.image fun i => (H - (p i + upD up p i) : ℤ).toNat).card ≤ Fintype.card Θ := card_image_le.trans (card_univ).le
    omega
  · have h4 := h1' i
    rw [qW, qW, qW, hB]; unfold frzL; dsimp only
    cases lw i <;> simp only [if_true, if_false, Bool.false_eq_true] <;> constructor <;> omega
  · have h4 := h1' i
    rw [qW, Bh]
    split_ifs
    · exact .inl h4
    · exact .inr ⟨by omega, by omega⟩

end LargeTrees.LongChains
