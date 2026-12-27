import LargeTrees.ManyLeaves.ExpandSections
import LargeTrees.ManyLeaves.SectionLabels

/-!
# Few leaves outside the largest pile (`degree.tex`, "Few leaves elsewhere"), deterministic form

`T` roots the tree at `z`. `C₀` is a parent-closed core, `P` a set of further leaves, an even number at
each parent; all other vertices are leaves at `z`. The core contains `r` bare sections of `2w + 50`
vertices. Under explicit size conditions the tree is graceful:

compress each section to `43` vertices, take the anchor labelling with holes, add `P` in pairs, multiply
by `2L`, put a labelled path of `2w + 12` new vertices in every hole, fill at zero.
-/

open Finset

namespace LargeTrees.ManyLeaves

open Anchor RandomTree

theorem Anchor.HoleAt.congr {F A : ℤ} {x x' : ℕ → ℤ} (h : HoleAt F A x) (e : ∀ j < 20, x' j = x j) :
    HoleAt F A x' := by
  simpa only [HoleAt, e 9 (by omega), e 10 (by omega), e 11 (by omega), e 12 (by omega),
    e 13 (by omega), e 14 (by omega), e 15 (by omega)] using h

set_option maxHeartbeats 1000000 in
theorem graceful_few_leaves {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n} (T : Prune.Rooted G z)
    (C₀ P : Finset (Fin n)) (hzC : z ∈ C₀) (hCP : Disjoint C₀ P) (hin : ∀ v ∈ C₀, T.p v ∈ C₀)
    (hP : ∀ v ∈ P, T.p v ∈ C₀ ∧ T.p v ≠ z) (hout : ∀ v, v ∉ C₀ → v ∉ P → T.p v = z)
    (hev : ∀ c, Even (P.filter fun v => T.p v = c).card)
    -- moduli and residues
    {L M w r : ℕ} (hL : 0 < L) (hLM : L ∣ M) (hM : Odd M) (hw : Even w) (hw5 : 5 ≤ w) (hr : 1 ≤ r)
    (R Z : Finset (ZMod L))
    (hR : ∀ V S : ZMod L, ∃ Y : ZMod L,
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R)
    (hRZ : Disjoint R Z) (hZ2 : ∀ x ∈ Z, 2 * x ∈ Z) (hZn : ∀ x ∈ Z, -x ∈ Z) (h0R : 0 ∉ R) (h0Z : 0 ∉ Z)
    (a : ℕ → ℕ) (ha : ∀ i < r, 0 < a i ∧ 2 * a i < M ∧ (a i : ZMod L) ∈ Z)
    (hinj : ∀ i < r, ∀ i' < r, a i = a i' → i = i')
    (hcls : ∑ i ∈ range r, cls w M (a i) = ∑ i ∈ range r, cls w M (2 * (a i : ℤ)))
    -- sections
    (y : ℕ → ℕ → Fin n) (hyC : ∀ i < r, ∀ k < 2 * w + 50, y i k ∈ C₀ ∧ y i k ≠ z)
    (hyinj : ∀ i < r, ∀ k < 2 * w + 50, ∀ i' < r, ∀ k' < 2 * w + 50, y i k = y i' k' → i = i' ∧ k = k')
    (hch : ∀ i < r, ∀ k, k + 1 < 2 * w + 50 → T.p (y i (k + 1)) = y i k)
    (hbare : ∀ i < r, ∀ k, k + 1 < 2 * w + 50 → ∀ v, v ≠ z → T.p v = y i k → v = y i (k + 1))
    (hyP : ∀ i < r, ∀ v ∈ P, T.p v ≠ y i (2 * w + 49))
    -- sizes
    (F A B g : ℤ) (s : ℕ) (hs : C₀.card ≤ s + r * (2 * w + 7)) (hF : kap * (3 * (s : ℤ) + 1) ≤ F)
    (hA : 4097 * F ≤ A) (hB : 3 ^ 21 * B + s ≤ F) (hBP : 4 * ((s : ℤ) + P.card) + 8 ≤ B)
    (hQ : 2 * (P.image T.p).card ≤ r) (hg : (L : ℤ) * (400 * (r + 1)) ≤ g)
    (hU : ((w : ℤ) + 9) * M + g ≤ 2 * L * (A - 901 * F))
    (hc : 2 * L * (61 * F) + g ≤ ((w : ℤ) + 1) * M) (hN : 2 * L * A < n) : Graceful G := by
  have hL' : (0 : ℤ) < 2 * L := by positivity
  -- the compressed tree
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : Finset (Fin n), ∀ v, v ∈ C₁ ↔
      v ∈ C₀ ∧ ∀ i < r, ∀ k, 43 ≤ k → k < 2 * w + 50 → v ≠ y i k := by
    classical exact ⟨C₀.filter _, fun v => mem_filter⟩
  let p' : Fin n → Fin n := fun v =>
    @dite _ (∃ i, i < r ∧ T.p v = y i (2 * w + 49)) (Classical.propDecidable _)
      (fun h => y h.choose 42) fun _ => T.p v
  have hp1 : ∀ v, ∀ i < r, T.p v = y i (2 * w + 49) → p' v = y i 42 := fun v i hi e => by
    have h : ∃ i, i < r ∧ T.p v = y i (2 * w + 49) := ⟨i, hi, e⟩
    have h1 := h.choose_spec
    have h2 := (hyinj _ h1.1 _ (by omega) i hi _ (by omega) (h1.2.symm.trans e)).1
    have h3 : p' v = y h.choose 42 := dif_pos h
    rw [h3, h2]
  have hp2 : ∀ v, (∀ i < r, T.p v ≠ y i (2 * w + 49)) → p' v = T.p v := fun v h =>
    dif_neg fun ⟨i, hi, e⟩ => h i hi e
  have hyC₁ : ∀ i < r, ∀ k < 43, y i k ∈ C₁ := fun i hi k hk =>
    (hC₁ _).2 ⟨(hyC i hi k (by omega)).1, fun i' hi' k' h1 h2 e => by
      have := (hyinj i hi k (by omega) i' hi' k' h2 e).2; omega⟩
  have hzC₁ : z ∈ C₁ := (hC₁ z).2 ⟨hzC, fun i hi k _ hk e => (hyC i hi k hk).2 e.symm⟩
  have hsub : C₁ ⊆ C₀ := fun v hv => ((hC₁ v).1 hv).1
  -- parents stay in the compressed tree
  have hpar : ∀ v, v ≠ z → T.p v ∈ C₀ → (∀ i < r, ∀ k, 43 ≤ k → k < 2 * w + 50 → v ≠ y i k) →
      p' v ∈ C₁ := by
    intro v hvz hv hne
    by_cases h : ∃ i, i < r ∧ T.p v = y i (2 * w + 49)
    · obtain ⟨i, hi, e⟩ := h
      rw [hp1 v i hi e]; exact hyC₁ i hi 42 (by omega)
    · push_neg at h
      rw [hp2 v h]
      refine (hC₁ _).2 ⟨hv, fun i hi k h1 h2 e => ?_⟩
      by_cases hk : k + 1 < 2 * w + 50
      · exact hne i hi (k + 1) (by omega) hk (hbare i hi k hk v hvz e)
      · obtain rfl : k = 2 * w + 49 := by omega
        exact h i hi e
  have hin₁ : ∀ v ∈ C₁, v ≠ z → p' v ∈ C₁ := fun v hv hvz =>
    hpar v hvz (hin v (hsub hv)) ((hC₁ v).1 hv).2
  have hPy : ∀ v ∈ P, ∀ i < r, ∀ k < 2 * w + 50, v ≠ y i k := fun v hv i hi k hk e =>
    disjoint_left.1 hCP (hyC i hi k hk).1 (e ▸ hv)
  have hPz : ∀ v ∈ P, v ≠ z := fun v hv e => disjoint_left.1 hCP hzC (e ▸ hv)
  have hpP : ∀ v ∈ P, p' v = T.p v := fun v hv => hp2 v fun i hi => hyP i hi v hv
  have hPC₁ : ∀ v ∈ P, p' v ∈ C₁ := fun v hv =>
    hpar v (hPz v hv) (hP v hv).1 fun i hi k _ hk => hPy v hv i hi k hk
  have hcard : C₁.card ≤ s := by
    set D := (range r ×ˢ Ico 43 (2 * w + 50)).image fun q => y q.1 q.2 with hD
    have hDC : D ⊆ C₀ := fun v hv => by
      obtain ⟨⟨i, k⟩, hq, rfl⟩ := mem_image.1 hv
      obtain ⟨hi, hk⟩ := mem_product.1 hq
      exact (hyC i (mem_range.1 hi) k (mem_Ico.1 hk).2).1
    have h1 : C₁ ⊆ C₀ \ D := fun v hv => by
      refine mem_sdiff.2 ⟨hsub hv, fun h => ?_⟩
      obtain ⟨⟨i, k⟩, hq, e⟩ := mem_image.1 h
      obtain ⟨hi, hk⟩ := mem_product.1 hq
      exact ((hC₁ v).1 hv).2 i (mem_range.1 hi) k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2 e.symm
    have h2 : D.card = r * (2 * w + 7) := by
      rw [hD, card_image_of_injOn, card_product, card_range, Nat.card_Ico]
      · congr 1
      · rintro ⟨i, k⟩ h1 ⟨i', k'⟩ h2 e
        have a1 := mem_product.1 h1
        have a2 := mem_product.1 h2
        simp only [mem_range, mem_Ico] at a1 a2
        obtain ⟨e1, e2⟩ := hyinj i a1.1 k a1.2.2 i' a2.1 k' a2.2.2 e
        exact Prod.ext e1 e2
    have h3 := card_le_card h1
    rw [card_sdiff hDC, h2] at h3
    omega
  have hcard' : (C₁.card : ℤ) ≤ s := by exact_mod_cast hcard
  -- the anchor
  have hrk : ∀ i < r, ∀ d k, k + d < 2 * w + 50 → Prune.rank G z (y i k) ≤ Prune.rank G z (y i (k + d)) := by
    intro i hi d
    induction d with
    | zero => intro k _; exact le_rfl
    | succ d ih =>
      intro k hk
      have h1 := T.decrease (y i (k + d + 1)) (hyC i hi _ (by omega)).2
      rw [hch i hi (k + d) (by omega)] at h1
      exact (ih k (by omega)).trans h1.le
  have hdec : ∀ v, v ≠ z → Prune.rank G z (p' v) < Prune.rank G z v := by
    intro v hvz
    have h1 := T.decrease v hvz
    by_cases h : ∃ i, i < r ∧ T.p v = y i (2 * w + 49)
    · obtain ⟨i, hi, e⟩ := h
      rw [hp1 v i hi e]
      rw [e] at h1
      have := hrk i hi (2 * w + 7) 42 (by omega)
      rw [show 42 + (2 * w + 7) = 2 * w + 49 by omega] at this
      omega
    · push_neg at h
      rwa [hp2 v h]
  have hkp := kap_pos
  obtain ⟨f₁, h₁, hf₁A, hf₁B, hhole⟩ := anchor_holes_on (p := p') hzC₁ hin₁
    (fun v => n * Prune.rank G z v + v.val)
    (fun v _ w _ h => by
      have h' := congrArg (· % n) h
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt w.isLt] at h'
      exact Fin.ext h')
    (fun v _ hvz => by
      have h1 := hdec v hvz
      have h2 := (p' v).isLt
      show n * _ + _ < n * _ + _
      nlinarith)
    hr y (fun i hi t ht => ⟨hyC₁ i hi t ht, (hyC i hi t (by omega)).2⟩)
    (fun i hi t ht => by
      have e := hch i hi t (by omega)
      rw [hp2 _ fun i' hi' e' => by
        have := (hyinj i hi t (by omega) i' hi' _ (by omega) (e.symm.trans e')).2; omega, e])
    (fun i hi t ht v _ hvz e => by
      by_cases h : ∃ i, i < r ∧ T.p v = y i (2 * w + 49)
      · obtain ⟨i', hi', e'⟩ := h
        rw [hp1 v i' hi' e'] at e
        have := (hyinj i' hi' 42 (by omega) i hi t (by omega) e).2
        omega
      · push_neg at h
        rw [hp2 v h] at e
        exact hbare i hi t (by omega) v hvz e)
    (fun i hi i' hi' t ht t' ht' e => (hyinj i hi t (by omega) i' hi' t' (by omega) e).1)
    (P.image T.p) hQ F A B
    (le_trans (mul_le_mul_of_nonneg_left (by linarith) hkp.le) hF) hA (by linarith)
  -- the pairs
  obtain ⟨f₂, h₂, old₂, low₂⟩ := h₁.pairs P hin₁
    (disjoint_left.2 fun v hv hv' => disjoint_left.1 hCP (hsub hv) hv') hPC₁
    (fun c => by
      have : (P.filter fun v => p' v = c) = P.filter fun v => T.p v = c :=
        filter_congr fun v hv => by rw [hpP v hv]
      rw [this]; exact hev c)
    (fun v hv => by
      have h1 := hf₁B (p' v) (by rw [hpP v hv]; exact mem_image_of_mem _ hv) (hPC₁ v hv)
        (by rw [hpP v hv]; exact (hP v hv).2)
      linarith)
  have hf₂A : ∀ v ∈ C₁ ∪ P, f₂ v ≤ A := fun v hv => by
    rcases mem_union.1 hv with hv | hv
    · rw [old₂ v hv]; exact hf₁A v hv
    · exact (low₂ v hv).le.trans (hf₁A _ (hPC₁ v hv))
  have h₃ := h₂.scale hL'
  set f₃ : Fin n → ℤ := fun v => 2 * L * f₂ v with hf₃
  choose! t ht hole using hhole
  have hole₃ : ∀ i < r, HoleAt (2 * L * F) (2 * L * (A - F)) fun j => f₃ (y i (t i + j)) :=
    fun i hi => ((hole i hi).scale hL').congr fun j hj => by
      have := ht i hi
      show 2 * (L : ℤ) * f₂ _ = 2 * L * f₁ _
      rw [old₂ _ (hyC₁ i hi _ (by omega))]
  -- the section labels
  obtain ⟨x, hx0, hxpos, hxinj, hxres, hxbal, -⟩ := section_labels hL hLM hM hw hw5 R Z hR hRZ hZ2 hZn a ha
    hinj (fun i => f₃ (y i (t i + 9))) (fun i => f₃ (y i (t i + 15)))
    (fun i _ => ⟨L * f₂ (y i (t i + 9)), by simp only [hf₃]; ring⟩)
    (fun i _ => ⟨L * f₂ (y i (t i + 15)), by simp only [hf₃]; ring⟩)
    (fun i hi => (hole₃ i hi).1) g hg
    (fun i hi => by have := (hole₃ i hi).2.2.1; linarith)
    (fun i hi => by have := (hole₃ i hi).2.1; linarith)
  obtain ⟨f, hf, hsrc⟩ := ConsOn.expand (C := C₀ ∪ P) (C' := C₁ ∪ P) (p := T.p) (p' := p')
    (K := 2 * w + 13) (r := r) (by omega) y
    (fun i hi k hk => ⟨mem_union_left _ (hyC i hi k (by omega)).1, (hyC i hi k (by omega)).2⟩)
    (fun i hi k hk i' hi' k' hk' => hyinj i hi k (by omega) i' hi' k' (by omega))
    (fun i hi k hk => hch i hi k (by omega))
    (fun i hi k hk v _ => hbare i hi k (by omega) v)
    (fun v hv _ => mem_union_left _ ((mem_union.1 hv).elim (hin v) fun h => (hP v h).1))
    (fun v => by
      simp only [mem_union, hC₁]
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · exact ⟨Or.inl h1, fun i hi k hk1 hk2 => h2 i hi k hk1 (by omega)⟩
        · exact ⟨Or.inr h1, fun i hi k _ hk2 => hPy v h1 i hi k (by omega)⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1, fun i hi k hk1 hk2 => h2 i hi k hk1 (by omega)⟩
        · exact Or.inr h1)
    (fun v _ _ i hi e => hp1 v i hi (by rw [e]; congr 1; omega))
    (fun v _ _ h => hp2 v fun i hi e => h i hi (by rw [e]; congr 1; omega))
    h₃ t (fun i hi => by have := ht i hi; omega)
    (fun i hi => by
      have := (hole₃ i hi).bal
      simpa only [← add_assoc] using this)
    x (fun i hi => (hx0 i hi).1) (fun i hi => (hx0 i hi).2)
    (fun i hi j h1 h2 => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact (hxpos i hi j (by omega)).1)
    (fun i hi j h1 h2 i' hi' j' h1' h2' e => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' h1'
      obtain ⟨e1, e2⟩ := hxinj i hi j (by omega) i' hi' j' (by omega) e
      exact ⟨e1, by omega⟩)
    (fun i hi j h1 h2 v _ e => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      have h3 := hxres i hi j (by omega)
      rw [← e] at h3
      have h4 : ((f₃ v : ℤ) : ZMod L) = 0 := by simp [hf₃]
      rw [h4] at h3
      split_ifs at h3
      · exact h0Z h3
      · exact h0R h3)
    (fun i => cls w M (a i)) (fun i => cls w M (2 * (a i : ℤ)))
    (fun i hi => by
      have h1 := hxbal i hi
      rw [← val_map_eq_sum, ← val_map_eq_sum, (hx0 i hi).2]
      exact h1)
    hcls
  refine hf.graceful T (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
  · rw [mem_union, not_or] at hv; exact hout v hv.1 hv.2
  · rcases mem_union.1 hv with hv | hv
    · exact mem_union_left _ (hin v hv)
    · exact mem_union_left _ (hP v hv).1
  · have hub : ∀ u ∈ C₁ ∪ P, f₃ u < n := fun u hu =>
      (mul_le_mul_of_nonneg_left (hf₂A u hu) hL'.le).trans_lt hN
    rcases hsrc v hv with ⟨u, hu, e⟩ | ⟨i, hi, j, h1, h2, e⟩
    · rw [e]; exact hub u hu
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [e]
      have := ht i hi
      exact (hxpos i hi j (by omega)).2.trans
        (hub _ (mem_union_left _ (hyC₁ i hi _ (by omega))))

end LargeTrees.ManyLeaves
