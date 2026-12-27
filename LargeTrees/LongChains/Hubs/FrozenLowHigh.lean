import LargeTrees.LongChains.Hubs.FrozenDensity
import LargeTrees.LongChains.Hubs.FrozenNumbers
import LargeTrees.LongChains.Hubs.PrelabelledHubs

/-!
# Class 4: the frozen part with low and high units

**`fst_low`**: units with labels `cenF H lw p` (depth `p i`, low or high) and their two sides join the forced part of the start; the result is `FstD`. **`low_dns`**: the density of the further labels and lengths from the numbers of `frz_num4`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {V 𝓛 Θ : Type} [Fintype V] [Fintype Θ] {H s X X₂ X₃ o N : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S₁ S : Finset V} {q₁ : V → ℕ} {Y₀ Y : Finset ℕ}

/-- Labels of the further packets. -/
def lowY (H : ℕ) (lw : Θ → Prop) (p : Θ → ℕ) (T : Θ → Prop) : Finset ℕ := (univ.filter fun x : Θ × Option Bool => T x.1).image fun x => frzL H (decide (lw x.1)) (p x.1) x.2

/-- Lengths of the further links. -/
def lowZ (up : Θ → Option (ℤ ⊕ Θ)) (p : Θ → ℤ) : Finset ℕ := (univ.filter fun i => ∃ e, Upv up p i e).image fun i => if h : ∃ e, Upv up p i e then (h.choose - p i).natAbs else 0

omit [Fintype Θ] in
theorem upv_uniq {up : Θ → Option (ℤ ⊕ Θ)} {p : Θ → ℤ} {i : Θ} {e e' : ℤ} (h : Upv up p i e) (h' : Upv up p i e') : e = e' := by
  rcases h with h | ⟨j, h, h1⟩ <;> rcases h' with h' | ⟨j', h', h1'⟩ <;> rw [h] at h' <;> cases h' <;> simp_all

theorem mem_lowZ {up : Θ → Option (ℤ ⊕ Θ)} {p : Θ → ℤ} {z : ℕ} : z ∈ lowZ up p ↔ ∃ i e, Upv up p i e ∧ (e - p i).natAbs = z := by
  unfold lowZ
  rw [mem_image]
  constructor
  · rintro ⟨i, hi, h⟩
    have ex := (mem_filter.1 hi).2
    rw [dif_pos ex] at h; exact ⟨i, _, ex.choose_spec, h⟩
  · rintro ⟨i, e, h, h1⟩
    have ex : ∃ e, Upv up p i e := ⟨e, h⟩
    exact ⟨i, mem_filter.2 ⟨mem_univ _, ex⟩, by rw [dif_pos ex, upv_uniq ex.choose_spec h]; exact h1⟩

/-- The four numbers that occur as labels of a frozen unit. -/
theorem frzL_cases (H : ℕ) (w : Bool) (p : ℕ) (x : Option Bool) : frzL H w p x = p ∨ frzL H w p x = H - p ∨ (w = true ∧ frzL H w p x = H - 1 - p) ∨ (w = false ∧ frzL H w p x = p - 1) := by
  rcases x with _ | _ | _ <;> cases w <;> simp [frzL]

theorem mem_lowY {lw : Θ → Prop} {p : Θ → ℕ} {T : Θ → Prop} {w : ℕ} : w ∈ lowY H lw p T ↔ ∃ i, T i ∧ ∃ x, w = frzL H (decide (lw i)) (p i) x := by
  unfold lowY
  rw [mem_image]
  constructor
  · rintro ⟨⟨i, x⟩, h, rfl⟩; exact ⟨i, (mem_filter.1 h).2, x, rfl⟩
  · rintro ⟨i, h, x, rfl⟩; exact ⟨(i, x), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

omit [Fintype V] in
/-- **Frozen units join the forced part.** `T`: units whose labels count for the density, the others have labels in `Y₀`. -/
theorem fst_low (fp : Part H a b S₁ q₁) (fl : ∀ h, 0 < h → h ≤ 2*s → ∃ l, Ins a b S₁ l ∧ llen a b q₁ l + h = H) (fn : ∀ l, Ins a b S₁ l → H ≤ llen a b q₁ l + 2*s)
    (fa : ∀ w ∈ S₁.image q₁, (w ≤ s ∧ (w % 2 = 1 → w = o)) ∨ H ≤ w + s ∨ w ∈ Y₀ ∨ (w ∈ Y ∧ X ≤ w ∧ w + X ≤ H)) (y3 : Y₀.card ≤ 3)
    {W : Θ × Option Bool → V} (hS : ∀ v, v ∈ S ↔ v ∈ S₁ ∨ ∃ x, W x = v) (wi : Function.Injective W) (wS : ∀ x, W x ∉ S₁) (up : Θ → Option (ℤ ⊕ Θ)) (hb : ∀ l l', b l = b l' → l = l')
    (hl : ∀ l, Ins a b S l → Ins a b S₁ l ∨ ∃ i, b l = W (i, none) ∧ ((∃ j, a l = .inr (W (j, none)) ∧ up i = some (.inr j)) ∨ ∃ c : ℤ, (a l = .inl c ∨ ∃ u ∈ S₁, a l = .inr u ∧ c = q₁ u) ∧ up i = some (.inl c)))
    {lw : Θ → Prop} {p : Θ → ℕ} (h0 : ∀ i, ∀ w ∈ S₁, ∀ x, frzL H (decide (lw i)) (p i) x ≠ q₁ w) (h1 : ∀ i, 2 ≤ p i ∧ 4*p i + 4 ≤ H) (gap : ∀ i j, i ≠ j → p i + 2 ≤ p j ∨ p j + 2 ≤ p i)
    (dl : ∀ i i' e e', Upv up (cenF H lw p) i e → Upv up (cenF H lw p) i' e' → (e - cenF H lw p i).natAbs = (e' - cenF H lw p i').natAbs → i = i') (lz : ∀ i e, Upv up (cenF H lw p) i e → 1 ≤ (e - cenF H lw p i).natAbs ∧ (e - cenF H lw p i).natAbs + X₂ ≤ H) (hs : 2*s < X₂)
    (T : Θ → Prop) (hT : ∀ i, T i → X₂ + 1 ≤ p i ∧ p i + 1 ≤ X₃) (hT' : ∀ i, ¬ T i → ∀ x, frzL H (decide (lw i)) (p i) x ∈ Y₀) :
    ∃ q₀, FstD H s X X₂ X₃ Y₀ o (fun h => (dpY H (lowY H lw p T) h).card + 2*(dpZ H (lowZ up (cenF H lw p)) h).card) Y (lowY H lw p T) (lowZ up (cenF H lw p)) a b S q₀ ∧ (∀ v ∈ S₁, q₀ v = q₁ v) ∧
      ∀ i, (q₀ (W (i, none)) : ℤ) = cenF H lw p i ∧ q₀ (W (i, some true)) + q₀ (W (i, none)) = H ∧ q₀ (W (i, some false)) + q₀ (W (i, none)) + 1 = H := by
  obtain ⟨B, hB⟩ : ∃ B : Θ × Option Bool → ℕ, B = fun x => frzL H (decide (lw x.1)) (p x.1) x.2 := ⟨_, rfl⟩
  have Bc : ∀ i o, (lw i ∧ (B (i, o) = p i ∨ B (i, o) = H - p i ∨ B (i, o) = H - 1 - p i)) ∨ (¬ lw i ∧ (B (i, o) = p i ∨ B (i, o) = H - p i ∨ B (i, o) = p i - 1)) := fun i o => by
    rw [hB]; dsimp only
    by_cases h : lw i
    · refine .inl ⟨h, ?_⟩
      rcases o with _ | _ | _ <;> simp [frzL, h]
    · refine .inr ⟨h, ?_⟩
      rcases o with _ | _ | _ <;> simp [frzL, h]
  have Bz : ∀ i, (B (i, none) : ℤ) = cenF H lw p i := fun i => by
    have := h1 i
    rw [hB]; unfold cenF frzL; dsimp only
    by_cases h : lw i <;> simp only [h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]; omega
  obtain ⟨q₀, hq⟩ : ∃ q₀ : V → ℕ, q₀ = fun v => if h : ∃ x, W x = v then B h.choose else q₁ v := ⟨_, rfl⟩
  have qW : ∀ x, q₀ (W x) = B x := fun x => by
    have h : ∃ x', W x' = W x := ⟨x, rfl⟩
    rw [hq]; dsimp only; rw [dif_pos h, wi h.choose_spec]
  have qS : ∀ v ∈ S₁, q₀ v = q₁ v := fun v hv => by rw [hq]; exact dif_neg fun ⟨x, h⟩ => wS x (h ▸ hv)
  have Bi : ∀ x x', B x = B x' → x = x' := fun ⟨i, o⟩ ⟨i', o'⟩ h => by
    have h4 := h1 i; have h4' := h1 i'
    by_cases e : i = i'
    · subst e
      refine Prod.ext rfl ?_
      rw [hB] at h; dsimp only at h
      by_cases g : lw i <;> rcases o with _ | _ | _ <;> rcases o' with _ | _ | _ <;> first | rfl | (simp only [frzL, g, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] at h; omega)
    · have h5 := gap i i' e; have h6 := Bc i o; have h6' := Bc i' o'; omega
  have memS : ∀ {v}, v ∈ S → v ∈ S₁ ∨ ∃ x, W x = v := fun {v} hv => (hS v).1 hv
  have sub : S₁ ⊆ S := fun v hv => (hS v).2 (.inl hv)
  have oldL : ∀ l, Ins a b S₁ l → llen a b q₀ l = llen a b q₁ l ∧ H ≤ llen a b q₁ l + 2*s := fun l h => ⟨llen_congr qS h, fn l h⟩
  have lenB : ∀ l, Ins a b S l → Ins a b S₁ l ∨ ∃ i e, b l = W (i, none) ∧ Upv up (cenF H lw p) i e ∧ llen a b q₀ l = (e - cenF H lw p i).natAbs := fun l h => (hl l h).imp id fun ⟨i, h4, h5⟩ => by
    rcases h5 with ⟨j, h6, h7⟩ | ⟨c, h6 | ⟨u, hu, h6, rfl⟩, h7⟩
    · refine ⟨i, _, h4, .inr ⟨j, h7, rfl⟩, ?_⟩
      unfold llen; rw [h6, h4]; show ((q₀ (W (j, none)) : ℤ) - q₀ (W (i, none))).natAbs = _; rw [qW, qW, Bz, Bz]
    · refine ⟨i, c, h4, .inl h7, ?_⟩
      unfold llen; rw [h6, h4]; show (c - (q₀ (W (i, none)) : ℤ)).natAbs = _; rw [qW, Bz]
    · refine ⟨i, q₁ u, h4, .inl h7, ?_⟩
      unfold llen; rw [h6, h4]; show ((q₀ u : ℤ) - q₀ (W (i, none))).natAbs = _; rw [qW, Bz, qS u hu]
  refine ⟨q₀, ⟨⟨fun v => ?_, fun v hv v' hv' h => ?_, fun l h => ?_, fun l h l' h' e => ?_⟩, fun h h4 h5 => ?_, fun l h => ?_, fun z hz => ?_, fun w hw => ?_, fun h _ => le_rfl, y3⟩, qS, fun i => ?_⟩
  · by_cases h : ∃ x, W x = v
    · obtain ⟨⟨i, o⟩, rfl⟩ := h
      rw [qW]; have := Bc i o; have := h1 i; omega
    · rw [hq]; dsimp only; rw [dif_neg h]; exact fp.lt v
  · have key : ∀ v ∈ S₁, ∀ x, q₀ v ≠ q₀ (W x) := fun v hv ⟨i, o⟩ h => by
      rw [qS v hv, qW, hB] at h; exact h0 i v hv o h.symm
    rcases memS hv with h4 | ⟨x, rfl⟩ <;> rcases memS hv' with h5 | ⟨x', rfl⟩
    · rw [qS v h4, qS v' h5] at h; exact fp.inj h4 h5 h
    · exact absurd h (key v h4 x')
    · exact absurd h.symm (key v' h5 x)
    · rw [qW, qW] at h; rw [Bi _ _ h]
  · rcases lenB l h with h4 | ⟨i, e, -, h4, h5⟩
    · rw [(oldL l h4).1]; exact fp.len l h4
    · have := lz i e h4; rw [h5]; omega
  · rcases lenB l h with h4 | ⟨i, d, h4, h5, h5'⟩ <;> rcases lenB l' h' with h6 | ⟨i', d', h6, h7, h7'⟩
    · rw [(oldL l h4).1, (oldL l' h6).1] at e; exact fp.linj h4 h6 e
    · have h8 := oldL l h4; have := lz i' d' h7; rw [h8.1] at e; omega
    · have h8 := oldL l' h6; have := lz i d h5; rw [h8.1] at e; omega
    · have h8 := dl i i' d d' h5 h7 (by rw [← h5', ← h7']; exact e)
      subst h8; exact hb _ _ (h4.trans h6.symm)
  · obtain ⟨l, h6, h7⟩ := fl h h4 h5
    exact ⟨l, h6.mono sub, by rw [(oldL l h6).1]; exact h7⟩
  · rcases lenB l h with h4 | ⟨i, e, -, h4, h5⟩
    · exact .inl (by rw [(oldL l h4).1]; exact (oldL l h4).2)
    · exact .inr (mem_lowZ.2 ⟨i, e, h4, h5.symm⟩)
  · obtain ⟨i, e, h4, rfl⟩ := mem_lowZ.1 hz
    exact (lz i e h4).2
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
    rcases memS hv with h4 | ⟨⟨i, o⟩, rfl⟩
    · rw [qS v h4]
      exact (fa _ (mem_image_of_mem _ h4)).imp_right fun h => h.imp_right fun h => h.imp_right .inl
    · rw [qW]
      have h5 := Bc i o; have h6 := h1 i
      by_cases ht : T i
      · have h7 := hT i ht
        exact .inr (.inr (.inr (.inr ⟨mem_lowY.2 ⟨i, ht, o, by rw [hB]⟩, by omega, by omega, by omega⟩)))
      · exact .inr (.inr (.inl (by rw [hB]; exact hT' i ht o)))
  · have := h1 i
    refine ⟨by rw [qW, Bz], ?_⟩
    rw [qW, qW, qW, hB]; dsimp only
    by_cases g : lw i <;> simp only [frzL, g, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> constructor <;> omega

/-- **Density.** `K`: number of units with given labels; the others have depths at least `C * k`, `k ≥ 1`, with different `k` on each side. -/
theorem low_dns {up : Θ → Option (ℤ ⊕ Θ)} {p k : Θ → ℕ} {T hub lw : Θ → Prop} {C K : ℕ} {η : ℝ} (h1 : ∀ i, 4*p i + 4*N + 4 ≤ H) (hc : ∀ i c, up i = some (.inl c) → -(N:ℤ) ≤ c ∧ c ≤ H + N)
    (hK : (univ.filter hub).card ≤ K) (hk : ∀ i, ¬ hub i → 1 ≤ k i ∧ C*k i ≤ p i) (ki : ∀ i j, (lw i ↔ lw j) → k i = k j → i = j) (C0 : 0 < C) (e1 : (5*K : ℝ) ≤ η/2*X₂) (e2 : 20*((X₂:ℝ) + N) ≤ η/2*(C*X₂)) (hX : 0 < X₂) (hη : 0 ≤ η) :
    ∀ h, X₂ ≤ h → (((dpY H (lowY H lw p T) h).card + 2*(dpZ H (lowZ up (cenF H lw p)) h).card : ℕ) : ℝ) ≤ η*h := by
  intro h hh
  obtain ⟨A, hA⟩ : ∃ A : Finset Θ, A = univ.filter fun i => p i ≤ h + N + 1 := ⟨_, rfl⟩
  have a1 : (dpY H (lowY H lw p T) h).card ≤ 3*A.card := by
    have : dpY H (lowY H lw p T) h ⊆ (A ×ˢ (univ : Finset (Option Bool))).image fun x => frzL H (decide (lw x.1)) (p x.1) x.2 := fun w hw => by
      obtain ⟨h2, h3⟩ := mem_filter.1 hw
      obtain ⟨i, -, x, h4⟩ := mem_lowY.1 h2
      have := h1 i
      have h5 := frzL_cases H (decide (lw i)) (p i) x
      rw [← h4] at h5
      have hi : i ∈ A := by rw [hA]; exact mem_filter.2 ⟨mem_univ _, by omega⟩
      exact mem_image.2 ⟨(i, x), mem_product.2 ⟨hi, mem_univ _⟩, h4.symm⟩
    refine (card_le_card this).trans (card_image_le.trans ?_)
    rw [card_product, mul_comm]; rfl
  have ce : ∀ j, 0 ≤ cenF H lw p j ∧ cenF H lw p j ≤ H := fun j => by have := h1 j; unfold cenF; split_ifs <;> omega
  have a2 : (dpZ H (lowZ up (cenF H lw p)) h).card ≤ A.card := by
    have : dpZ H (lowZ up (cenF H lw p)) h ⊆ A.image fun i => if h : ∃ e, Upv up (cenF H lw p) i e then (h.choose - cenF H lw p i).natAbs else 0 := fun z hz => by
      obtain ⟨h2, h3⟩ := mem_filter.1 hz
      obtain ⟨i, e, h4, rfl⟩ := mem_lowZ.1 h2
      have g1 := h1 i
      have g2 : -(N:ℤ) ≤ e ∧ e ≤ H + N := by
        rcases h4 with h4 | ⟨j, -, rfl⟩
        · exact hc i e h4
        · have := ce j; omega
      have ex : ∃ e, Upv up (cenF H lw p) i e := ⟨e, h4⟩
      refine mem_image.2 ⟨i, by rw [hA]; exact mem_filter.2 ⟨mem_univ _, by unfold cenF at h3; split_ifs at h3 <;> omega⟩, ?_⟩
      rw [dif_pos ex, upv_uniq ex.choose_spec h4]
    exact (card_le_card this).trans card_image_le
  have a3 : A.card ≤ K + 2*((h+N+1)/C) := by
    have h2 : A ⊆ univ.filter hub ∪ ((A.filter fun i => ¬ hub i ∧ lw i) ∪ A.filter fun i => ¬ hub i ∧ ¬ lw i) := fun i hi => by
      by_cases g : hub i
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, g⟩)
      · by_cases g' : lw i
        · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hi, g, g'⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hi, g, g'⟩))
    have h3 : ∀ Q : Θ → Prop, (∀ i j, Q i → Q j → (lw i ↔ lw j)) → (A.filter fun i => ¬ hub i ∧ Q i).card ≤ (h+N+1)/C := fun Q hQ => by
      have h3 : (A.filter fun i => ¬ hub i ∧ Q i).card ≤ (Icc 1 ((h+N+1)/C)).card := card_le_card_of_injOn k (fun i hi => by
        obtain ⟨g1, g2⟩ := mem_filter.1 (mem_coe.1 hi)
        rw [hA] at g1; have g3 := (mem_filter.1 g1).2; have g4 := hk i g2.1
        exact mem_coe.2 (mem_Icc.2 ⟨g4.1, (Nat.le_div_iff_mul_le C0).2 (by rw [mul_comm]; exact g4.2.trans g3)⟩)) fun i hi j hj e => ki i j (hQ i j (mem_filter.1 (mem_coe.1 hi)).2.2 (mem_filter.1 (mem_coe.1 hj)).2.2) e
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at h3
    have h4 : (A.filter fun i => ¬ hub i ∧ lw i).card ≤ (h+N+1)/C := by convert h3 lw fun i j hi hj => ⟨fun _ => hj, fun _ => hi⟩
    have h5 : (A.filter fun i => ¬ hub i ∧ ¬ lw i).card ≤ (h+N+1)/C := by convert h3 (fun i => ¬ lw i) fun i j hi hj => ⟨fun h => absurd h hi, fun h => absurd h hj⟩
    have h6 := card_union_le (univ.filter hub) ((A.filter fun i => ¬ hub i ∧ lw i) ∪ A.filter fun i => ¬ hub i ∧ ¬ lw i)
    have h7 := card_union_le (A.filter fun i => ¬ hub i ∧ lw i) (A.filter fun i => ¬ hub i ∧ ¬ lw i)
    have h8 := card_le_card h2
    generalize (h+N+1)/C = w at h4 h5 ⊢
    omega
  have a4 : (dpY H (lowY H lw p T) h).card + 2*(dpZ H (lowZ up (cenF H lw p)) h).card ≤ 5*K + 10*((h+N+1)/C) := by
    generalize (h+N+1)/C = w at a3 ⊢; omega
  have C0R : (0:ℝ) < C := by exact_mod_cast C0
  have XR : (1:ℝ) ≤ X₂ := by exact_mod_cast hX
  have hR : (X₂:ℝ) ≤ h := by exact_mod_cast hh
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have a5 : ((((h+N+1)/C : ℕ)) : ℝ) ≤ (h+N+1)/C := by
    have := Nat.cast_div_le (α := ℝ) (m := h+N+1) (n := C); push_cast at this; exact this
  have a6 : (((dpY H (lowY H lw p T) h).card + 2*(dpZ H (lowZ up (cenF H lw p)) h).card : ℕ) : ℝ) ≤ 5*K + 10*(((h+N+1)/C : ℕ) : ℝ) := by exact_mod_cast a4
  have a7 : 10*(((h:ℝ)+N+1)/C) ≤ η/2*h := by
    rw [← mul_div_assoc, div_le_iff₀ C0R]
    -- from the case `h = X₂`
    have g1 : 20*((X₂:ℝ) + N)*h ≤ η/2*(C*X₂)*h := mul_le_mul_of_nonneg_right e2 (by linarith)
    have g2 : (N:ℝ)*X₂ ≤ N*h := mul_le_mul_of_nonneg_left hR N0
    have g4 : (X₂:ℝ)*1 ≤ X₂*h := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have g3 : X₂*(10*((h:ℝ)+N+1)) ≤ X₂*(η/2*h*C) := by nlinarith only [g1, g2, g4, N0, hR, XR]
    exact le_of_mul_le_mul_left g3 (by linarith)
  have a8 : η/2*X₂ ≤ η/2*h := mul_le_mul_of_nonneg_left hR (by positivity)
  linarith only [a5, a6, a7, a8, e1]

/-- **Few short links.** All links that do not join two low units or a unit to the near end of a constant are long. -/
theorem low_short {up : Θ → Option (ℤ ⊕ Θ)} {p : Θ → ℕ} {lw : Θ → Prop} {D : ℕ} (hX : 2*D + N ≤ X₃)
    (hz : ∀ i e, Upv up (cenF H lw p) i e → H ≤ (e - cenF H lw p i).natAbs + (2*D + N) ∨ (lw i ∧ ∃ j, up i = some (.inr j) ∧ lw j) ∨ ∃ c, up i = some (.inl c) ∧ (lw i ↔ c ≤ N)) :
    ((lowZ up (cenF H lw p)).filter fun z => z + X₃ < H).card ≤ (univ.filter fun i => (lw i ∧ ∃ j, up i = some (.inr j) ∧ lw j) ∨ ∃ c, up i = some (.inl c) ∧ (lw i ↔ c ≤ N)).card := by
  refine (card_le_card (t := (univ.filter fun i => (lw i ∧ ∃ j, up i = some (.inr j) ∧ lw j) ∨ ∃ c, up i = some (.inl c) ∧ (lw i ↔ c ≤ N)).image fun i => if h : ∃ e, Upv up (cenF H lw p) i e then (h.choose - cenF H lw p i).natAbs else 0) fun z hz' => ?_).trans card_image_le
  obtain ⟨h1, h2⟩ := mem_filter.1 hz'
  obtain ⟨i, e, h3, rfl⟩ := mem_lowZ.1 h1
  have ex : ∃ e, Upv up (cenF H lw p) i e := ⟨e, h3⟩
  exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, (hz i e h3).resolve_left (by omega)⟩, by rw [dif_pos ex, upv_uniq ex.choose_spec h3]⟩

end LargeTrees.LongChains
