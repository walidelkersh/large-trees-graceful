import LargeTrees.Completion.Pools
import LargeTrees.LongChains.Greedy.PacketsAndGadgets

/-!
# Classes 3/4: filling the holes

After the rows, the repairs and the greedy step only *holes* are left: bare paths of seven links whose ends lie in `S` and whose six inner packets are unlabelled.
The unused labels and the unused lengths are what the completion theorem D.3 (`Completion`, `Covers7`) needs, so all holes are filled at once.
-/

namespace LargeTrees.LongChains
open Finset LargeTrees.Completion
open scoped Classical

variable {V 𝓛 I : Type} [Fintype V] [Fintype 𝓛] [Fintype I] {H : ℕ}

/-- Different labels below `H` and different lengths in `1, …, H-1`. -/
structure Full (H : ℕ) (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (q : V → ℕ) : Prop where
  lt : ∀ v, q v < H
  inj : Function.Injective q
  pos : ∀ l, 0 < llen a b q l
  llt : ∀ l, llen a b q l < H
  linj : Function.Injective (llen a b q)

/-- Holes: path `u h 0, …, u h 7` with links `ed h 0, …, ed h 6`; ends in `S`, inner packets are exactly the packets outside `S`, links are exactly those not inside `S`. -/
structure Holes (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (u : I → Fin 8 → V) (ed : I → Fin 7 → 𝓛) : Prop where
  ends : ∀ h j, (a (ed h j) = .inr (u h j.castSucc) ∧ b (ed h j) = u h j.succ) ∨ (a (ed h j) = .inr (u h j.succ) ∧ b (ed h j) = u h j.castSucc)
  first : ∀ h, u h 0 ∈ S
  last : ∀ h, u h 7 ∈ S
  einj : Function.Injective fun z : I × Bool => cond z.2 (u z.1 0) (u z.1 7)
  inner : Set.BijOn (fun z : I × Fin 6 => u z.1 z.2.succ.castSucc) Set.univ {v | v ∉ S}
  links : Set.BijOn (fun z : I × Fin 7 => ed z.1 z.2) Set.univ {l | ¬ Ins a b S l}

/-- Labels of the ends of the holes. -/
noncomputable def endL (H : ℕ) (u : I → Fin 8 → V) (q : V → ℕ) : Finset (Fin H) := univ.filter fun x => ∃ h, q (u h 0) = x.val ∨ q (u h 7) = x.val
/-- Unused labels. -/
noncomputable def freeL (H : ℕ) (S : Finset V) (q : V → ℕ) : Finset (Fin H) := univ.filter fun x => ∀ v ∈ S, q v ≠ x.val
/-- Unused lengths. -/
noncomputable def freeD (H : ℕ) (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q : V → ℕ) : Finset (Fin H) := univ.filter fun d => 0 < d.val ∧ ∀ l, Ins a b S l → llen a b q l ≠ d.val

theorem freeL_card (S : Finset V) {q : V → ℕ} (hV : Fintype.card V = H) (lt : ∀ v ∈ S, q v < H) (inj : Set.InjOn q S) : (freeL H S q).card = (univ.filter fun v : V => v ∉ S).card := by
  obtain ⟨usedL, husedL⟩ : ∃ usedL : Finset (Fin H),
      usedL = univ.filter fun x : Fin H => ∃ v ∈ S, q v = x.val := ⟨_, rfl⟩
  have h1 : S.card = usedL.card := by
    rw [husedL]
    refine card_bij (fun v hv => ⟨q v, lt v hv⟩)
      (fun v hv => mem_filter.2 ⟨mem_univ _, v, hv, rfl⟩)
      (fun v₁ hv₁ v₂ hv₂ he => inj hv₁ hv₂ (congrArg Fin.val he))
      (fun x hx => ?_)
    obtain ⟨_, v, hv, hvx⟩ := mem_filter.1 hx
    exact ⟨v, hv, Fin.ext hvx⟩
  have hfree : freeL H S q = univ \ usedL := by
    ext x
    simp only [freeL, husedL, mem_filter, mem_sdiff, mem_univ, true_and, not_exists, not_and, ne_eq]
  have hsdiff : (univ.filter fun v : V => v ∉ S) = univ \ S := by
    ext v
    simp only [mem_filter, mem_sdiff, mem_univ, true_and]
  have h2 := card_sdiff_add_card_eq_card (subset_univ usedL)
  have h3 := card_sdiff_add_card_eq_card (subset_univ S)
  rw [← hfree, card_univ, Fintype.card_fin] at h2
  rw [← hsdiff, card_univ, hV] at h3
  omega

omit [Fintype V] in
theorem freeD_card {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S : Finset V} {q : V → ℕ} (hL : Fintype.card 𝓛 + 1 = H) (len : ∀ l, Ins a b S l → 0 < llen a b q l ∧ llen a b q l < H)
    (linj : Set.InjOn (llen a b q) {l | Ins a b S l}) : (freeD H a b S q).card = (univ.filter fun l : 𝓛 => ¬ Ins a b S l).card := by
  have h0H : 0 < H := by omega
  obtain ⟨posD, hposD⟩ : ∃ posD : Finset (Fin H), posD = univ.filter fun d : Fin H => 0 < d.val :=
    ⟨_, rfl⟩
  obtain ⟨usedD, husedD⟩ : ∃ usedD : Finset (Fin H),
      usedD = posD.filter fun d : Fin H => ∃ l, Ins a b S l ∧ llen a b q l = d.val := ⟨_, rfl⟩
  obtain ⟨insL, hinsL⟩ : ∃ insL : Finset 𝓛, insL = univ.filter fun l : 𝓛 => Ins a b S l :=
    ⟨_, rfl⟩
  have hpos : posD = univ \ ({⟨0, h0H⟩} : Finset (Fin H)) := by
    ext d
    simp only [hposD, mem_filter, mem_sdiff, mem_univ, mem_singleton,
      Fin.ext_iff, Fin.val_mk, true_and]
    omega
  have hpos_card : posD.card + 1 = H := by
    have h0 := card_sdiff_add_card_eq_card (subset_univ ({⟨0, h0H⟩} : Finset (Fin H)))
    rw [← hpos, card_singleton, card_univ, Fintype.card_fin] at h0
    exact h0
  have h1 : insL.card = usedD.card := by
    rw [hinsL, husedD]
    refine card_bij (fun l hl => ⟨llen a b q l, (len l (mem_filter.1 hl).2).2⟩)
      (fun l hl => ?_)
      (fun l₁ hl₁ l₂ hl₂ he =>
        linj (mem_filter.1 hl₁).2 (mem_filter.1 hl₂).2 (congrArg Fin.val he))
      (fun d hd => ?_)
    · have hl' : Ins a b S l := (mem_filter.1 hl).2
      rw [hposD]
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (len l hl').1⟩, l, hl', rfl⟩
    · rw [mem_filter] at hd
      obtain ⟨_, l, hl, hld⟩ := hd
      exact ⟨l, mem_filter.2 ⟨mem_univ _, hl⟩, Fin.ext hld⟩
  have hfree : freeD H a b S q = posD \ usedD := by
    ext d
    simp only [freeD, hposD, husedD, mem_filter, mem_sdiff, mem_univ, true_and,
      not_and, not_exists, ne_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩⟩
  have h2 : (freeD H a b S q).card + usedD.card = posD.card := by
    have hsub : usedD ⊆ posD := by
      rw [husedD]
      exact filter_subset _ posD
    have hd := card_sdiff_add_card_eq_card hsub
    rwa [← hfree] at hd
  have hnegL : (univ.filter fun l : 𝓛 => ¬ Ins a b S l) = univ \ insL := by
    ext l
    simp only [hinsL, mem_filter, mem_sdiff, mem_univ, true_and]
  have h3 : (univ.filter fun l : 𝓛 => ¬ Ins a b S l).card + insL.card = Fintype.card 𝓛 := by
    have hL' := card_sdiff_add_card_eq_card (subset_univ insL)
    rw [← hnegL, card_univ] at hL'
    exact hL'
  omega

private lemma hole_ends_inj {V I : Type} {H : ℕ} {S : Finset V} {u : I → Fin 8 → V}
    (first : ∀ i, u i 0 ∈ S) (last : ∀ i, u i 7 ∈ S)
    (einj : Function.Injective fun z : I × Bool => cond z.2 (u z.1 0) (u z.1 7))
    {q₀ : V → ℕ} (inj : Set.InjOn q₀ S) {p : I → Pair H}
    (hp0 : ∀ i, (p i).1.val = q₀ (u i 0)) (hp7 : ∀ i, (p i).2.val = q₀ (u i 7)) :
    Function.Injective (fun z : I × Bool => cond z.2 (p z.1).1 (p z.1).2) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hz
  have hmem : ∀ z : I × Bool, cond z.2 (u z.1 0) (u z.1 7) ∈ S := by
    rintro ⟨i, b⟩
    cases b with
    | false => exact last i
    | true => exact first i
  have hval : q₀ (cond b₁ (u i₁ 0) (u i₁ 7)) = q₀ (cond b₂ (u i₂ 0) (u i₂ 7)) := by
    have hz' := congrArg Fin.val hz
    cases b₁ with
    | false =>
      cases b₂ with
      | false =>
        simp only [cond_false] at hz' ⊢
        rw [← hp7 i₁, ← hp7 i₂, hz']
      | true =>
        simp only [cond_false, cond_true] at hz' ⊢
        rw [← hp7 i₁, ← hp0 i₂, hz']
    | true =>
      cases b₂ with
      | false =>
        simp only [cond_true, cond_false] at hz' ⊢
        rw [← hp0 i₁, ← hp7 i₂, hz']
      | true =>
        simp only [cond_true] at hz' ⊢
        rw [← hp0 i₁, ← hp0 i₂, hz']
  exact einj (inj (hmem (i₁, b₁)) (hmem (i₂, b₂)) hval)

private lemma hole_isPairing {V I : Type} [Fintype I] {H : ℕ} {S : Finset V} {u : I → Fin 8 → V}
    (first : ∀ i, u i 0 ∈ S) (last : ∀ i, u i 7 ∈ S)
    (einj : Function.Injective fun z : I × Bool => cond z.2 (u z.1 0) (u z.1 7))
    {q₀ : V → ℕ} (inj : Set.InjOn q₀ S) {p : I → Pair H}
    (hp0 : ∀ i, (p i).1.val = q₀ (u i 0)) (hp7 : ∀ i, (p i).2.val = q₀ (u i 7)) :
    Function.Injective p ∧ IsPairing (endL H u q₀) (univ.image p) := by
  have hend := hole_ends_inj first last einj inj hp0 hp7
  have hend' : ∀ {i₁ i₂ : I} {b₁ b₂ : Bool},
      cond b₁ (p i₁).1 (p i₁).2 = cond b₂ (p i₂).1 (p i₂).2 → i₁ = i₂ ∧ b₁ = b₂ :=
    fun h => Prod.mk.inj (hend h)
  have hpinj : Function.Injective p := fun i₁ i₂ hpi =>
    (hend' (b₁ := true) (b₂ := true) (congrArg Prod.fst hpi)).1
  refine ⟨hpinj, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, _, rfl⟩ := mem_image.1 hr
    intro hEq
    exact absurd (hend' (b₁ := true) (b₂ := false) hEq).2 (by decide)
  · intro r₁ hr₁ r₂ hr₂ hne
    obtain ⟨i₁, _, rfl⟩ := mem_image.1 (mem_coe.1 hr₁)
    obtain ⟨i₂, _, rfl⟩ := mem_image.1 (mem_coe.1 hr₂)
    have hi : i₁ ≠ i₂ := fun h => hne (congrArg p h)
    show Disjoint ({(p i₁).1, (p i₁).2} : Finset (Fin H)) {(p i₂).1, (p i₂).2}
    rw [disjoint_left]
    intro x hx₁ hx₂
    rw [mem_insert, mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with hx | hx
    · exact hi (hend' (b₁ := true) (b₂ := true) hx).1
    · exact hi (hend' (b₁ := true) (b₂ := false) hx).1
    · exact hi (hend' (b₁ := false) (b₂ := true) hx).1
    · exact hi (hend' (b₁ := false) (b₂ := false) hx).1
  · ext x
    simp only [mem_biUnion, mem_image, mem_univ, true_and, mem_insert, mem_singleton,
      endL, mem_filter]
    constructor
    · rintro ⟨r, ⟨i, rfl⟩, rfl | rfl⟩
      · exact ⟨i, Or.inl (hp0 i).symm⟩
      · exact ⟨i, Or.inr (hp7 i).symm⟩
    · rintro ⟨i, hi | hi⟩
      · exact ⟨p i, ⟨i, rfl⟩, Or.inl (Fin.ext ((hp0 i).trans hi).symm)⟩
      · exact ⟨p i, ⟨i, rfl⟩, Or.inr (Fin.ext ((hp7 i).trans hi).symm)⟩

private noncomputable def holeQ {V I : Type} {H : ℕ} (S : Finset V) (u : I → Fin 8 → V)
    (inner : Set.BijOn (fun z : I × Fin 6 => u z.1 z.2.succ.castSucc) Set.univ {v | v ∉ S})
    (q₀ : V → ℕ) (p : I → Pair H) (X : Pair H → Inside H) (v : V) : ℕ :=
  if hv : v ∈ S then q₀ v
  else (X (p (Classical.choose (inner.surjOn hv)).1) (Classical.choose (inner.surjOn hv)).2).val

private lemma holeQ_vertices {V I : Type} {H : ℕ} {S : Finset V} {u : I → Fin 8 → V}
    (first : ∀ i, u i 0 ∈ S) (last : ∀ i, u i 7 ∈ S)
    (inner : Set.BijOn (fun z : I × Fin 6 => u z.1 z.2.succ.castSucc) Set.univ {v | v ∉ S})
    (q₀ : V → ℕ) {p : I → Pair H}
    (hp0 : ∀ i, (p i).1.val = q₀ (u i 0)) (hp7 : ∀ i, (p i).2.val = q₀ (u i 7))
    (X : Pair H → Inside H) (i : I) (j : Fin 8) :
    holeQ S u inner q₀ p X (u i j) = (vertices (p i) (X (p i)) j).val := by
  have hinner (k : Fin 6) : holeQ S u inner q₀ p X (u i k.succ.castSucc) = (X (p i) k).val := by
    have hnot : u i k.succ.castSucc ∉ S := inner.mapsTo (Set.mem_univ (i, k))
    unfold holeQ
    rw [dif_neg hnot]
    have hspec := (Classical.choose_spec (inner.surjOn hnot)).2
    have hzeq := inner.injOn (Set.mem_univ _) (Set.mem_univ (i, k)) hspec
    rw [hzeq]
  have h0 : holeQ S u inner q₀ p X (u i 0) = (vertices (p i) (X (p i)) 0).val := by
    unfold holeQ
    rw [dif_pos (first i)]
    exact (hp0 i).symm
  have h7 : holeQ S u inner q₀ p X (u i 7) = (vertices (p i) (X (p i)) 7).val := by
    unfold holeQ
    rw [dif_pos (last i)]
    exact (hp7 i).symm
  fin_cases j
  · exact h0
  · exact hinner 0
  · exact hinner 1
  · exact hinner 2
  · exact hinner 3
  · exact hinner 4
  · exact hinner 5
  · exact h7

private lemma holeQ_edge {V 𝓛 I : Type} {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V}
    {S : Finset V} {u : I → Fin 8 → V} {ed : I → Fin 7 → 𝓛}
    (ends : ∀ h j, (a (ed h j) = .inr (u h j.castSucc) ∧ b (ed h j) = u h j.succ) ∨
      (a (ed h j) = .inr (u h j.succ) ∧ b (ed h j) = u h j.castSucc))
    (first : ∀ i, u i 0 ∈ S) (last : ∀ i, u i 7 ∈ S)
    (inner : Set.BijOn (fun z : I × Fin 6 => u z.1 z.2.succ.castSucc) Set.univ {v | v ∉ S})
    (q₀ : V → ℕ) {p : I → Pair H}
    (hp0 : ∀ i, (p i).1.val = q₀ (u i 0)) (hp7 : ∀ i, (p i).2.val = q₀ (u i 7))
    (X : Pair H → Inside H) (i : I) (j : Fin 7) :
    llen a b (holeQ S u inner q₀ p X) (ed i j) = (edge (p i) (X (p i)) j).val := by
  have h1 := holeQ_vertices first last inner q₀ hp0 hp7 X i j.castSucc
  have h2 := holeQ_vertices first last inner q₀ hp0 hp7 X i j.succ
  rcases ends i j with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp only [llen, ha, hb, lv, h1, h2]
    rfl
  · simp only [llen, ha, hb, lv, h1, h2]
    change (((vertices (p i) (X (p i)) j.succ).val : ℤ) -
        (vertices (p i) (X (p i)) j.castSucc).val).natAbs =
      (((vertices (p i) (X (p i)) j.castSucc).val : ℤ) -
        (vertices (p i) (X (p i)) j.succ).val).natAbs
    omega

private lemma holeQ_inj {V I : Type} [Fintype V] [Fintype I] {H : ℕ} {S : Finset V} {u : I → Fin 8 → V}
    (inner : Set.BijOn (fun z : I × Fin 6 => u z.1 z.2.succ.castSucc) Set.univ {v | v ∉ S})
    {q₀ : V → ℕ} (inj : Set.InjOn q₀ S) {p : I → Pair H} (hpinj : Function.Injective p)
    {X : Pair H → Inside H}
    (hX_pos : Set.BijOn (fun z : Pair H × Fin 6 => X z.1 z.2)
      (↑(univ.image p) ×ˢ Set.univ) ↑(freeL H S q₀)) :
    Function.Injective (holeQ S u inner q₀ p X) := by
  intro v₁ v₂ hv
  have hfree : ∀ (v : V) (hn : v ∉ S),
      X (p (Classical.choose (inner.surjOn hn)).1) (Classical.choose (inner.surjOn hn)).2 ∈
        freeL H S q₀ := by
    intro v hn
    have hmem : (p (Classical.choose (inner.surjOn hn)).1, (Classical.choose (inner.surjOn hn)).2) ∈
        (↑(univ.image p) ×ˢ Set.univ : Set (Pair H × Fin 6)) :=
      ⟨mem_coe.2 (mem_image_of_mem p (mem_univ _)), Set.mem_univ _⟩
    exact mem_coe.1 (hX_pos.mapsTo hmem)
  by_cases hv₁ : v₁ ∈ S <;> by_cases hv₂ : v₂ ∈ S
  · unfold holeQ at hv
    rw [dif_pos hv₁, dif_pos hv₂] at hv
    exact inj hv₁ hv₂ hv
  · exfalso
    unfold holeQ at hv
    rw [dif_pos hv₁, dif_neg hv₂] at hv
    have hf := hfree v₂ hv₂
    rw [freeL, mem_filter] at hf
    exact hf.2 v₁ hv₁ hv
  · exfalso
    unfold holeQ at hv
    rw [dif_neg hv₁, dif_pos hv₂] at hv
    have hf := hfree v₁ hv₁
    rw [freeL, mem_filter] at hf
    exact hf.2 v₂ hv₂ hv.symm
  · unfold holeQ at hv
    rw [dif_neg hv₁, dif_neg hv₂] at hv
    have hmem₁ : (p (Classical.choose (inner.surjOn hv₁)).1,
        (Classical.choose (inner.surjOn hv₁)).2) ∈
        (↑(univ.image p) ×ˢ Set.univ : Set (Pair H × Fin 6)) :=
      ⟨mem_coe.2 (mem_image_of_mem p (mem_univ _)), Set.mem_univ _⟩
    have hmem₂ : (p (Classical.choose (inner.surjOn hv₂)).1,
        (Classical.choose (inner.surjOn hv₂)).2) ∈
        (↑(univ.image p) ×ˢ Set.univ : Set (Pair H × Fin 6)) :=
      ⟨mem_coe.2 (mem_image_of_mem p (mem_univ _)), Set.mem_univ _⟩
    have hzeq := hX_pos.injOn hmem₁ hmem₂ (Fin.ext hv)
    have hi : (Classical.choose (inner.surjOn hv₁)).1 =
        (Classical.choose (inner.surjOn hv₂)).1 :=
      hpinj (Prod.mk.inj hzeq).1
    have hk : (Classical.choose (inner.surjOn hv₁)).2 =
        (Classical.choose (inner.surjOn hv₂)).2 :=
      (Prod.mk.inj hzeq).2
    have hz₁ := (Classical.choose_spec (inner.surjOn hv₁)).2
    have hz₂ := (Classical.choose_spec (inner.surjOn hv₂)).2
    refine hz₁.symm.trans (Eq.trans ?_ hz₂)
    show u _ _ = u _ _
    rw [hi, hk]

private lemma holeQ_llen_ins {V 𝓛 I : Type} {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V}
    {S : Finset V} {u : I → Fin 8 → V}
    (inner : Set.BijOn (fun z : I × Fin 6 => u z.1 z.2.succ.castSucc) Set.univ {v | v ∉ S})
    (q₀ : V → ℕ) (p : I → Pair H) (X : Pair H → Inside H)
    {l : 𝓛} (hl : Ins a b S l) :
    llen a b (holeQ S u inner q₀ p X) l = llen a b q₀ l := by
  have hqS : ∀ v ∈ S, holeQ S u inner q₀ p X v = q₀ v := fun v hv => by
    unfold holeQ
    exact dif_pos hv
  have hb : holeQ S u inner q₀ p X (b l) = q₀ (b l) := hqS (b l) hl.2
  have ha : lv (holeQ S u inner q₀ p X) (a l) = lv q₀ (a l) := by
    cases ha_eq : a l with
    | inl c => rfl
    | inr v =>
      simp only [lv]
      exact congrArg (fun n : ℕ => (n : ℤ)) (hqS v (hl.1 v ha_eq))
  unfold llen
  rw [ha, hb]

private lemma holeQ_lengths {V 𝓛 I : Type} [Fintype V] [Fintype 𝓛] [Fintype I] {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V}
    {S : Finset V} {u : I → Fin 8 → V} {ed : I → Fin 7 → 𝓛}
    (ends : ∀ h j, (a (ed h j) = .inr (u h j.castSucc) ∧ b (ed h j) = u h j.succ) ∨
      (a (ed h j) = .inr (u h j.succ) ∧ b (ed h j) = u h j.castSucc))
    (first : ∀ i, u i 0 ∈ S) (last : ∀ i, u i 7 ∈ S)
    (inner : Set.BijOn (fun z : I × Fin 6 => u z.1 z.2.succ.castSucc) Set.univ {v | v ∉ S})
    (links : Set.BijOn (fun z : I × Fin 7 => ed z.1 z.2) Set.univ {l | ¬ Ins a b S l})
    {q₀ : V → ℕ} (len : ∀ l, Ins a b S l → 0 < llen a b q₀ l ∧ llen a b q₀ l < H)
    (linj : Set.InjOn (llen a b q₀) {l | Ins a b S l})
    {p : I → Pair H} (hp0 : ∀ i, (p i).1.val = q₀ (u i 0)) (hp7 : ∀ i, (p i).2.val = q₀ (u i 7))
    (hpinj : Function.Injective p) {X : Pair H → Inside H}
    (hX_edge : Set.BijOn (fun z : Pair H × Fin 7 => edge z.1 (X z.1) z.2)
      (↑(univ.image p) ×ˢ Set.univ) ↑(freeD H a b S q₀)) :
    (∀ l, 0 < llen a b (holeQ S u inner q₀ p X) l) ∧
    (∀ l, llen a b (holeQ S u inner q₀ p X) l < H) ∧
    Function.Injective (llen a b (holeQ S u inner q₀ p X)) := by
  have hfree : ∀ (i : I) (j : Fin 7), edge (p i) (X (p i)) j ∈ freeD H a b S q₀ := by
    intro i j
    have hmem : (p i, j) ∈ (↑(univ.image p) ×ˢ Set.univ : Set (Pair H × Fin 7)) :=
      ⟨mem_coe.2 (mem_image_of_mem p (mem_univ i)), Set.mem_univ j⟩
    exact mem_coe.1 (hX_edge.mapsTo hmem)
  have hpos : ∀ l, 0 < llen a b (holeQ S u inner q₀ p X) l := by
    intro l
    by_cases hl : Ins a b S l
    · rw [holeQ_llen_ins inner q₀ p X hl]
      exact (len l hl).1
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := links.surjOn hl
      rw [holeQ_edge ends first last inner q₀ hp0 hp7 X i j]
      have hf := hfree i j
      rw [freeD, mem_filter] at hf
      exact hf.2.1
  have hlt : ∀ l, llen a b (holeQ S u inner q₀ p X) l < H := by
    intro l
    by_cases hl : Ins a b S l
    · rw [holeQ_llen_ins inner q₀ p X hl]
      exact (len l hl).2
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := links.surjOn hl
      rw [holeQ_edge ends first last inner q₀ hp0 hp7 X i j]
      exact (edge (p i) (X (p i)) j).isLt
  have hlinj : Function.Injective (llen a b (holeQ S u inner q₀ p X)) := by
    intro l₁ l₂ hll
    by_cases hl₁ : Ins a b S l₁ <;> by_cases hl₂ : Ins a b S l₂
    · rw [holeQ_llen_ins inner q₀ p X hl₁, holeQ_llen_ins inner q₀ p X hl₂] at hll
      exact linj hl₁ hl₂ hll
    · exfalso
      obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := links.surjOn hl₂
      rw [holeQ_llen_ins inner q₀ p X hl₁,
        holeQ_edge ends first last inner q₀ hp0 hp7 X i₂ j₂] at hll
      have hf := hfree i₂ j₂
      rw [freeD, mem_filter] at hf
      exact hf.2.2 l₁ hl₁ hll
    · exfalso
      obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := links.surjOn hl₁
      rw [holeQ_edge ends first last inner q₀ hp0 hp7 X i₁ j₁,
        holeQ_llen_ins inner q₀ p X hl₂] at hll
      have hf := hfree i₁ j₁
      rw [freeD, mem_filter] at hf
      exact hf.2.2 l₂ hl₂ hll.symm
    · obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := links.surjOn hl₁
      obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := links.surjOn hl₂
      rw [holeQ_edge ends first last inner q₀ hp0 hp7 X i₁ j₁,
        holeQ_edge ends first last inner q₀ hp0 hp7 X i₂ j₂] at hll
      have hmem₁ : (p i₁, j₁) ∈ (↑(univ.image p) ×ˢ Set.univ : Set (Pair H × Fin 7)) :=
        ⟨mem_coe.2 (mem_image_of_mem p (mem_univ i₁)), Set.mem_univ j₁⟩
      have hmem₂ : (p i₂, j₂) ∈ (↑(univ.image p) ×ˢ Set.univ : Set (Pair H × Fin 7)) :=
        ⟨mem_coe.2 (mem_image_of_mem p (mem_univ i₂)), Set.mem_univ j₂⟩
      have hzeq := hX_edge.injOn hmem₁ hmem₂ (Fin.ext hll)
      have hi : i₁ = i₂ := hpinj (congrArg Prod.fst hzeq)
      have hj : j₁ = j₂ := congrArg Prod.snd hzeq
      rw [hi, hj]
  exact ⟨hpos, hlt, hlinj⟩

/-- **Filling the holes.** -/
theorem Holes.fill {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S : Finset V} {u : I → Fin 8 → V} {ed : I → Fin 7 → 𝓛} (h : Holes a b S u ed) (hV : Fintype.card V = H) (hL : Fintype.card 𝓛 + 1 = H)
    {q₀ : V → ℕ} (lt : ∀ v ∈ S, q₀ v < H) (inj : Set.InjOn q₀ S) (len : ∀ l, Ins a b S l → 0 < llen a b q₀ l ∧ llen a b q₀ l < H) (linj : Set.InjOn (llen a b q₀) {l | Ins a b S l})
    {ω : Draw H → Hue} {ρ : ℝ} (good : ∀ (E P D : Finset (Fin H)) (A : Finset (Pair H)), Permitted ω ρ E P D → IsPairing E A → BalancedParity E A P D → Covers7 A P D)
    (perm : Permitted ω ρ (endL H u q₀) (freeL H S q₀) (freeD H a b S q₀)) (par : (∑ d ∈ freeD H a b S q₀, d.val) % 2 = (∑ x ∈ endL H u q₀, x.val) % 2) :
    ∃ q : V → ℕ, (∀ v ∈ S, q v = q₀ v) ∧ Full H a b q := by
  obtain ⟨p, hp⟩ : ∃ p : I → Pair H,
      p = fun i => (⟨q₀ (u i 0), lt _ (h.first i)⟩, ⟨q₀ (u i 7), lt _ (h.last i)⟩) :=
    ⟨_, rfl⟩
  have hp0 : ∀ i, (p i).1.val = q₀ (u i 0) := fun i => by rw [hp]
  have hp7 : ∀ i, (p i).2.val = q₀ (u i 7) := fun i => by rw [hp]
  obtain ⟨hpinj, hpair⟩ := hole_isPairing h.first h.last h.einj inj hp0 hp7
  have hA_card : (univ.image p).card = Fintype.card I := by
    rw [card_image_of_injective univ hpinj, card_univ]
  have hpos_card : (freeL H S q₀).card = 6 * (univ.image p).card := by
    rw [freeL_card S hV lt inj, hA_card]
    have hbij : (univ : Finset (I × Fin 6)).card = (univ.filter fun v : V => v ∉ S).card := by
      refine card_nbij (fun z : I × Fin 6 => u z.1 z.2.succ.castSucc)
        (fun z _ => mem_filter.2 ⟨mem_univ _, h.inner.mapsTo (Set.mem_univ z)⟩)
        (fun z₁ _ z₂ _ hz => h.inner.injOn (Set.mem_univ z₁) (Set.mem_univ z₂) hz)
        (fun v hv => ?_)
      obtain ⟨z, _, rfl⟩ := h.inner.surjOn (mem_filter.1 (mem_coe.1 hv)).2
      exact ⟨z, mem_coe.2 (mem_univ z), rfl⟩
    rw [← hbij, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  have hlen_card : (freeD H a b S q₀).card = 7 * (univ.image p).card := by
    rw [freeD_card hL len linj, hA_card]
    have hbij : (univ : Finset (I × Fin 7)).card = (univ.filter fun l : 𝓛 => ¬ Ins a b S l).card := by
      refine card_nbij (fun z : I × Fin 7 => ed z.1 z.2)
        (fun z _ => mem_filter.2 ⟨mem_univ _, h.links.mapsTo (Set.mem_univ z)⟩)
        (fun z₁ _ z₂ _ hz => h.links.injOn (Set.mem_univ z₁) (Set.mem_univ z₂) hz)
        (fun l hl => ?_)
      obtain ⟨z, _, rfl⟩ := h.links.surjOn (mem_filter.1 (mem_coe.1 hl)).2
      exact ⟨z, mem_coe.2 (mem_univ z), rfl⟩
    rw [← hbij, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  have hbal : BalancedParity (endL H u q₀) (univ.image p) (freeL H S q₀) (freeD H a b S q₀) :=
    ⟨hpos_card, hlen_card, par⟩
  obtain ⟨X, _, hX_pos, hX_edge⟩ :=
    good (endL H u q₀) (freeL H S q₀) (freeD H a b S q₀) (univ.image p) perm hpair hbal
  have hlt_v : ∀ v, holeQ S u h.inner q₀ p X v < H := by
    intro v
    by_cases hv : v ∈ S
    · unfold holeQ
      rw [dif_pos hv]
      exact lt v hv
    · unfold holeQ
      rw [dif_neg hv]
      exact (X (p (Classical.choose (h.inner.surjOn hv)).1)
        (Classical.choose (h.inner.surjOn hv)).2).isLt
  obtain ⟨hpos, hlt, hlinj⟩ :=
    holeQ_lengths h.ends h.first h.last h.inner h.links len linj hp0 hp7 hpinj hX_edge
  refine ⟨holeQ S u h.inner q₀ p X, fun v hv => ?_,
    ⟨hlt_v, holeQ_inj h.inner inj hpinj hX_pos, hpos, hlt, hlinj⟩⟩
  unfold holeQ
  exact dif_pos hv

end LargeTrees.LongChains
