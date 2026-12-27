import LargeTrees.LongChains.Labelling.Partial
import LargeTrees.LongChains.Rows.EarlyScales

/-!
# Classes 3/4: the missing long lengths

**`repair_fin`**: the missing lengths `H-h`, `h ∈ X`, are given to `X.card` reserved edges, whose ends have reserved labels `x` and `H-h+x`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Position of a number in a finite set. -/
def idx (X : Finset ℕ) (h : ℕ) : ℕ := (X.filter (· < h)).card
theorem idx_lt {X : Finset ℕ} {h : ℕ} (hh : h ∈ X) : idx X h < X.card := card_lt_card (filter_ssubset.2 ⟨h, hh, lt_irrefl _⟩)
theorem idx_mono {X : Finset ℕ} {h h' : ℕ} (hh : h ∈ X) (hl : h < h') : idx X h < idx X h' :=
  card_lt_card ⟨fun _ hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans hl⟩, fun hs => lt_irrefl _ (mem_filter.1 (hs (mem_filter.2 ⟨hh, hl⟩))).2⟩
theorem idx_inj {X : Finset ℕ} : Set.InjOn (idx X) X := fun h hh h' hh' e => by
  rcases lt_trichotomy h h' with hl | hl | hl
  · exact absurd e (idx_mono hh hl).ne
  · exact hl
  · exact absurd e (idx_mono hh' hl).ne'
theorem idx_image (X : Finset ℕ) : X.image (idx X) = range X.card :=
  eq_of_subset_of_card_le (fun k hk => by obtain ⟨h, hh, rfl⟩ := mem_image.1 hk; exact mem_range.2 (idx_lt hh)) (by rw [card_range, card_image_of_injOn idx_inj])

variable {V 𝓛 : Type} {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S : Finset V}

/-- Packets of the first `m` reserved edges. -/
def resS (v : ℕ → Bool → V) (m : ℕ) : Finset V := (range m ×ˢ univ).image fun z => v z.1 z.2

theorem mem_resS {v : ℕ → Bool → V} {m : ℕ} {u : V} : u ∈ resS v m ↔ ∃ k < m, ∃ σ, v k σ = u := by
  unfold resS; rw [mem_image]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨z.1, mem_range.1 (mem_product.1 hz).1, z.2, e⟩, fun ⟨k, hk, σ, e⟩ => ⟨(k, σ), mem_product.2 ⟨mem_range.2 hk, mem_univ _⟩, e⟩⟩

/-- **Missing long lengths.** -/
theorem repair_fin {q₀ : V → ℕ} (hp : Part H a b S q₀) (X Rv : Finset ℕ) (L : ℕ → Finset ℕ) (hX : ∀ h ∈ X, 0 < h ∧ 2*h ≤ H ∧ ∀ l, Ins a b S l → llen a b q₀ l + h ≠ H)
    (hL : ∀ h ∈ X, ∀ x ∈ L h, (2*h ≤ 5*x ∧ 5*x ≤ 3*h) ∧ x ∈ Rv ∧ H + x - h ∈ Rv) (h1 : ∀ h ∈ X, 2*(X.filter fun h' => h' < h ∧ 2*h ≤ 3*h').card < (L h).card)
    (hR : ∀ x ∈ Rv, x < H ∧ ∀ u ∈ S, q₀ u ≠ x) (v : ℕ → Bool → V) (e : ℕ → 𝓛) {m : ℕ} (hm : X.card ≤ m) (vi : ∀ k < m, ∀ k' < m, ∀ σ σ', v k σ = v k' σ' → k = k' ∧ σ = σ')
    (vS : ∀ k < m, ∀ σ, v k σ ∉ S) (he : ∀ k < m, ∃ σ, a (e k) = .inr (v k σ) ∧ b (e k) = v k !σ) (hl : ∀ l, Ins a b (S ∪ resS v m) l → Ins a b S l ∨ ∃ k < m, l = e k) :
    ∃ q, Part H a b (S ∪ resS v X.card) q ∧ (∀ u, u ∉ resS v X.card → q u = q₀ u) ∧ (∀ u ∈ resS v X.card, q u ∈ Rv) ∧
      (∀ h ∈ X, ∃ l, Ins a b (S ∪ resS v X.card) l ∧ llen a b q l + h = H) ∧ ∀ l, Ins a b (S ∪ resS v X.card) l → ¬ Ins a b S l → ∃ h ∈ X, llen a b q l + h = H := by
  obtain ⟨f, f1, f2⟩ := repair_greedy X L (fun h hh x hx => (hL h hh x hx).1) h1
  have f3 {h} (hh : h ∈ X) := hL h hh _ (f1 h hh)
  let Y := X.image fun h => H - h
  have mY {d} (hd : d ∈ Y) : H - d ∈ X ∧ 0 < H - d ∧ 2*(H-d) ≤ H ∧ d + (H-d) = H := by
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hd
    have := hX h hh
    have e1 : H - (H - h) = h := by omega
    rw [e1]; exact ⟨hh, this.1, this.2.1, by omega⟩
  let vv : ℕ → Bool → V := fun d => v (idx X (H-d))
  let ee : ℕ → 𝓛 := fun d => e (idx X (H-d))
  let xx : ℕ → Bool → ℕ := fun d σ => if σ then H + f (H-d) - (H-d) else f (H-d)
  have im : ((Y ×ˢ univ).image fun z : ℕ × Bool => vv z.1 z.2) = resS v X.card := by
    ext u
    rw [mem_resS, mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, idx_lt (mY (mem_product.1 hz).1).1, z.2, rfl⟩
    · rintro ⟨k, hk, σ, rfl⟩
      have hk' : k ∈ X.image (idx X) := by rw [idx_image]; exact mem_range.2 hk
      obtain ⟨h, hh, rfl⟩ := mem_image.1 hk'
      refine ⟨(H-h, σ), mem_product.2 ⟨mem_image_of_mem _ hh, mem_univ _⟩, ?_⟩
      show v (idx X (H-(H-h))) σ = _
      rw [show H-(H-h) = h by have := (hX h hh).2.1; omega]
  have lt {d} (hd : d ∈ Y) : idx X (H-d) < m := (idx_lt (mY hd).1).trans_le hm
  have Fe {d d'} (hd : d ∈ Y) (hd' : d' ∈ Y) (h : H - d = H - d') : d = d' := by have := (mY hd).2.2.2; have := (mY hd').2.2.2; omega
  obtain ⟨q, q1, q2, q3, q4⟩ := hp.repair Y vv ee xx
    (fun d hd => by
      obtain ⟨g1, g2, g3, g4⟩ := mY hd
      exact ⟨by omega, by omega, fun l hl' h' => (hX _ g1).2.2 l hl' (by omega)⟩)
    (fun d hd d' hd' σ σ' h => by
      obtain ⟨g1, g2⟩ := vi _ (lt hd) _ (lt hd') _ _ h
      exact ⟨Fe hd hd' (idx_inj (mY hd).1 (mY hd').1 g1), g2⟩)
    (fun d hd σ => vS _ (lt hd) σ)
    (fun d hd d' hd' σ σ' h => by
      obtain ⟨g1, g2, g3, g4⟩ := mY hd; obtain ⟨g1', g2', g3', g4'⟩ := mY hd'
      have k1 := (f3 g1).1; have k1' := (f3 g1').1
      have k2 : H - d ≠ H - d' → _ := f2 _ g1 _ g1'
      by_cases hdd : H - d = H - d'
      · obtain rfl := Fe hd hd' hdd
        refine ⟨rfl, ?_⟩
        cases σ <;> cases σ' <;> first | rfl | (exfalso; simp only [xx, if_true, Bool.false_eq_true, if_false] at h; omega)
      · exfalso
        have k2 := k2 hdd
        cases σ <;> cases σ' <;> simp only [xx, if_true, Bool.false_eq_true, if_false] at h <;> omega)
    (fun d hd σ => by
      obtain ⟨g1, -⟩ := mY hd
      cases σ
      · exact hR _ (f3 g1).2.1
      · exact hR _ (f3 g1).2.2)
    (fun d hd => by
      obtain ⟨g1, g2, g3, g4⟩ := mY hd
      show H + f (H-d) - (H-d) = f (H-d) + d; omega)
    (fun d hd => he _ (lt hd))
    (fun l h => by
      rw [im] at h
      rcases hl l (h.mono (union_subset_union_right fun u hu => by obtain ⟨k, hk, σ, h⟩ := mem_resS.1 hu; exact mem_resS.2 ⟨k, hk.trans_le hm, σ, h⟩)) with h2 | ⟨k, hk, rfl⟩
      · exact .inl h2
      · right
        have hk' : k ∈ X.image (idx X) := by
          rw [idx_image, mem_range]
          obtain ⟨σ, -, h4⟩ := he k hk
          rcases mem_union.1 h.2 with h5 | h5
          · exact absurd (h4 ▸ h5) (vS k hk _)
          · obtain ⟨k', hk', σ', h6⟩ := mem_resS.1 h5
            rw [h4] at h6
            exact (vi _ (hk'.trans_le hm) _ hk _ _ h6).1 ▸ hk'
        obtain ⟨g, hh, rfl⟩ := mem_image.1 hk'
        refine ⟨H-g, mem_image_of_mem _ hh, ?_⟩
        show _ = e (idx X (H-(H-g)))
        rw [show H-(H-g) = g by have := (hX g hh).2.1; omega])
  rw [im] at q1 q2
  have hx {h} (hh : h ∈ X) : H - (H-h) = h := by have := (hX h hh).2.1; omega
  have insE {h} (hh : h ∈ X) : Ins a b (S ∪ resS v X.card) (ee (H-h)) := by
    obtain ⟨σ, h3, h4⟩ := he _ (lt (mem_image_of_mem _ hh : H-h ∈ Y))
    have h5 (τ) : v (idx X (H-(H-h))) τ ∈ S ∪ resS v X.card := mem_union_right _ (mem_resS.2 ⟨_, by rw [hx hh]; exact idx_lt hh, τ, rfl⟩)
    refine ⟨fun u hu => ?_, ?_⟩
    · have : (.inr (v (idx X (H-(H-h))) σ) : ℤ ⊕ V) = .inr u := h3.symm.trans hu
      exact Sum.inr.inj this ▸ h5 _
    · show b (e _) ∈ _; rw [h4]; exact h5 _
  refine ⟨q, q1, q2, fun u hu => ?_, fun h hh => ⟨ee (H-h), insE hh, ?_⟩, fun l h2 h3 => ?_⟩
  · rw [← im] at hu
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
    have hd := (mem_product.1 hz).1
    show q (vv z.1 z.2) ∈ Rv
    rw [q3 _ hd]
    cases z.2
    · exact (f3 (mY hd).1).2.1
    · exact (f3 (mY hd).1).2.2
  · rw [q4 _ (mem_image_of_mem _ hh)]; have := (hX h hh).2.1; omega
  · rcases hl l (h2.mono (union_subset_union_right fun u hu => by obtain ⟨k, hk, σ, h⟩ := mem_resS.1 hu; exact mem_resS.2 ⟨k, hk.trans_le hm, σ, h⟩)) with h4 | ⟨k, hk, rfl⟩
    · exact absurd h4 h3
    · have hk' : k ∈ X.image (idx X) := by
        rw [idx_image, mem_range]
        obtain ⟨σ, -, h4⟩ := he k hk
        rcases mem_union.1 h2.2 with h5 | h5
        · exact absurd (h4 ▸ h5) (vS k hk _)
        · obtain ⟨k', hk', σ', h6⟩ := mem_resS.1 h5
          rw [h4] at h6
          exact (vi _ (hk'.trans_le hm) _ hk _ _ h6).1 ▸ hk'
      obtain ⟨h, hh, rfl⟩ := mem_image.1 hk'
      refine ⟨h, hh, ?_⟩
      have h5 : llen a b q (ee (H-h)) = H - h := q4 _ (mem_image_of_mem (fun h => H - h) hh)
      have h6 : ee (H-h) = e (idx X h) := by show e (idx X (H-(H-h))) = _; rw [hx hh]
      rw [h6] at h5; rw [h5]; have := (hX h hh).2.1; omega
end LargeTrees.LongChains
