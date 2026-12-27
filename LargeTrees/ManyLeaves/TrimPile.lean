import LargeTrees.ManyLeaves.Prepare

/-! Class 2, one linear pile: leaves are removed from a pile, the smaller tree is labelled with the site at `0`,
and the leaves are put back at `0`. -/

open Finset
open scoped Classical

namespace LargeTrees.ManyLeaves

/-- A graceful labelling with `z` at `0`. -/
def GracefulAt {n : ℕ} (G : SimpleGraph (Fin n)) (z : Fin n) : Prop :=
  ∃ f : Equiv.Perm (Fin n), (f z).val = 0 ∧
    Set.BijOn (Sym2.lift ⟨fun i j => ((f i).val - ((f j).val : ℤ)).natAbs,
      fun i j => by dsimp; omega⟩) ↑G.edgeFinset (Set.Icc 1 (n - 1))

/-- `G'` is `G` without the set `L` of leaves at `z`; `ι` embeds its vertices and `z' ↦ z`. -/
structure Trim {n k : ℕ} (G : SimpleGraph (Fin n)) (z : Fin n) (L : Finset (Fin n)) (G' : SimpleGraph (Fin k))
    (z' : Fin k) (ι : Fin k ↪ Fin n) : Prop where
  leaf : ∀ v ∈ L, G.Adj z v ∧ G.degree v = 1
  size : k + L.card = n
  range : ∀ v, v ∉ L ↔ ∃ a, ι a = v
  adj : ∀ a b, G'.Adj a b ↔ G.Adj (ι a) (ι b)
  site : ι z' = z
  tree : G'.IsTree

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n} {L : Finset (Fin n)} {G' : SimpleGraph (Fin k)}
  {z' : Fin k} {ι : Fin k ↪ Fin n}

/-- Any set of leaves at `z` can be removed. -/
theorem exists_trim (hG : G.IsTree) (z : Fin n) (L : Finset (Fin n)) (hL : ∀ v ∈ L, G.Adj z v ∧ G.degree v = 1) :
    ∃ (k : ℕ) (G' : SimpleGraph (Fin k)) (z' : Fin k) (ι : Fin k ↪ Fin n), Trim G z L G' z' ι := by
  -- Induction on `L.card` using `RandomTree.Prune.remove`, `tree_remove`, `degree_remove`, and `leaf_unique`
  -- from `Graceful/Prune.lean`.
  have aux : ∀ (m : ℕ) {n : ℕ} {G : SimpleGraph (Fin n)}, G.IsTree → ∀ (z : Fin n) (L : Finset (Fin n)),
      L.card = m → (∀ v ∈ L, G.Adj z v ∧ G.degree v = 1) →
      ∃ (k : ℕ) (G' : SimpleGraph (Fin k)) (z' : Fin k) (ι : Fin k ↪ Fin n), Trim G z L G' z' ι := by
    intro m
    induction m with
    | zero =>
      intro n G hG z L hcard hL
      have hL0 : L = ∅ := card_eq_zero.1 hcard
      subst hL0
      exact ⟨n, G, z, Function.Embedding.refl _, hL, by simp, fun v => by simp, fun _ _ => Iff.rfl, rfl, hG⟩
    | succ m ih =>
      intro n G hG z L hcard hL
      cases n with
      | zero => exact Fin.elim0 z
      | succ n' =>
        obtain ⟨l, hl⟩ := card_pos.1 (by omega : 0 < L.card)
        have hlz : l ≠ z := fun h => by
          have hzl := (hL l hl).1
          rw [h] at hzl
          exact G.loopless z hzl
        obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hlz.symm
        let G1 : SimpleGraph (Fin n') := RandomTree.Prune.remove G l
        have ha : G.Adj l (l.succAbove u) := by rw [hu]; exact (hL l hl).1.symm
        have hG1 : G1.IsTree := RandomTree.Prune.tree_remove hG (by convert (hL l hl).2) ha
        let L1 : Finset (Fin n') := univ.filter fun i => l.succAbove i ∈ L.erase l
        have hL1_img : L1.image l.succAbove = L.erase l := by
          ext v
          simp only [L1, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact hi
          · intro hv
            obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_erase hv)
            exact ⟨i, hv, rfl⟩
        have hL1_card : L1.card = m := by
          rw [← card_image_of_injective L1 Fin.succAbove_right_injective, hL1_img,
            card_erase_of_mem hl, hcard]
          omega
        have hL1 : ∀ i ∈ L1, G1.Adj u i ∧ G1.degree i = 1 := by
          intro i hi
          have hi' : l.succAbove i ∈ L.erase l := (mem_filter.1 hi).2
          have hiL : l.succAbove i ∈ L := mem_of_mem_erase hi'
          refine ⟨?_, ?_⟩
          · change G.Adj (l.succAbove u) (l.succAbove i)
            rw [hu]
            exact (hL _ hiL).1
          · have hnot : ¬ G.Adj l (l.succAbove i) := by
              intro hli
              have hiz : z = l.succAbove i :=
                RandomTree.Prune.leaf_unique (by convert (hL l hl).2) (hL l hl).1.symm hli
              rw [← hiz] at hiL
              exact G.loopless z (hL z hiL).1
            have hdeg : G1.degree i = G.degree (l.succAbove i) := by
              have hd := RandomTree.Prune.degree_remove G l i
              rw [if_neg hnot, add_zero] at hd
              convert hd.symm
            exact hdeg.trans (hL _ hiL).2
        obtain ⟨k, G', z', ι', hT⟩ := ih hG1 u L1 hL1_card hL1
        let emb : Fin n' ↪ Fin (n' + 1) := ⟨l.succAbove, Fin.succAbove_right_injective⟩
        let ι : Fin k ↪ Fin (n' + 1) := ι'.trans emb
        refine ⟨k, G', z', ι, hL, ?_, ?_, ?_, ?_, hT.tree⟩
        · have hsz := hT.size
          omega
        · intro v
          constructor
          · intro hv
            have hvl : v ≠ l := fun h => hv (h ▸ hl)
            obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hvl
            have hi : i ∉ L1 := fun h => hv (mem_of_mem_erase (mem_filter.1 h).2)
            obtain ⟨a, ha⟩ := (hT.range i).1 hi
            exact ⟨a, by simp [ι, emb, ha]⟩
          · rintro ⟨a, rfl⟩ hv
            have hne : ι a ≠ l := Fin.succAbove_ne l (ι' a)
            have hmem : ι' a ∈ L1 := mem_filter.2 ⟨mem_univ _, mem_erase.2 ⟨hne, hv⟩⟩
            exact (hT.range (ι' a)).2 ⟨a, rfl⟩ hmem
        · intro a b
          rw [hT.adj a b]
          rfl
        · change l.succAbove (ι' z') = z
          rw [hT.site, hu]
  exact aux L.card hG z L rfl hL

theorem Trim.degree_ne (h : Trim G z L G' z' ι) {a : Fin k} (ha : a ≠ z') : G'.degree a = G.degree (ι a) := by
  -- Reuses `SimpleGraph.card_neighborFinset_eq_degree`, `SimpleGraph.mem_neighborFinset`, and
  -- `RandomTree.Prune.leaf_unique` (`Graceful/Prune.lean`).
  rw [← G'.card_neighborFinset_eq_degree a, ← G.card_neighborFinset_eq_degree (ι a),
    ← card_image_of_injective (G'.neighborFinset a) ι.injective]
  congr 1
  ext v
  simp only [mem_image, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (h.adj a b).1 hb
  · intro hav
    have hvL : v ∉ L := fun hv => by
      have h1 := h.leaf v hv
      have hia : ι a = z :=
        RandomTree.Prune.leaf_unique (by convert h1.2) hav.symm h1.1.symm
      exact ha (ι.injective (hia.trans h.site.symm))
    obtain ⟨b, rfl⟩ := (h.range v).1 hvL
    exact ⟨b, (h.adj a b).2 hav, rfl⟩

theorem Trim.degree_site (h : Trim G z L G' z' ι) : G'.degree z' + L.card = G.degree z := by
  -- Reuses `SimpleGraph.card_neighborFinset_eq_degree` and `SimpleGraph.mem_neighborFinset`.
  rw [← G'.card_neighborFinset_eq_degree z', ← G.card_neighborFinset_eq_degree z,
    ← card_image_of_injective (G'.neighborFinset z') ι.injective, ← card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_union, mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (⟨b, hb, rfl⟩ | hv)
      · rw [← h.site]
        exact (h.adj z' b).1 hb
      · exact (h.leaf v hv).1
    · intro hzv
      by_cases hvL : v ∈ L
      · exact Or.inr hvL
      · obtain ⟨b, rfl⟩ := (h.range v).1 hvL
        refine Or.inl ⟨b, (h.adj z' b).2 ?_, rfl⟩
        rwa [h.site]
  · rw [disjoint_left]
    intro v hv1 hv2
    obtain ⟨b, -, rfl⟩ := mem_image.1 hv1
    exact (h.range (ι b)).2 ⟨b, rfl⟩ hv2

private lemma Trim.degree_eq_one_iff (h : Trim G z L G' z' ι) (h2 : 2 ≤ G'.degree z') (b : Fin k) :
    G'.degree b = 1 ↔ G.degree (ι b) = 1 := by
  rcases eq_or_ne b z' with rfl | hb
  · have hz : 2 ≤ G.degree (ι b) := by rw [h.site, ← h.degree_site]; omega
    constructor <;> intro h1 <;> omega
  · rw [h.degree_ne hb]

theorem Trim.pile_ne (h : Trim G z L G' z' ι) (h2 : 2 ≤ G'.degree z') {a : Fin k} (ha : a ≠ z') :
    pile G' a = pile G (ι a) := by
  -- Reuses `LargeTrees.ManyLeaves.pile` (`ManyLeaves/Prepare.lean`), `RandomTree.Prune.leaf_unique`,
  -- and the `convert` pattern from `ManyLeaves/AlongFailures.lean`.
  unfold pile
  rw [← card_image_of_injective _ ι.injective]
  congr 1
  ext v
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨b, ⟨hab, hdb⟩, rfl⟩
    refine ⟨(h.adj a b).1 hab, ?_⟩
    convert (h.degree_eq_one_iff h2 b).1 (by convert hdb)
  · rintro ⟨hav, hdv⟩
    have hvL : v ∉ L := fun hv => by
      have hia : ι a = z :=
        RandomTree.Prune.leaf_unique (by convert (h.leaf v hv).2) hav.symm (h.leaf v hv).1.symm
      exact ha (ι.injective (hia.trans h.site.symm))
    obtain ⟨b, rfl⟩ := (h.range v).1 hvL
    refine ⟨b, ⟨(h.adj a b).2 hav, ?_⟩, rfl⟩
    convert (h.degree_eq_one_iff h2 b).2 (by convert hdv)

theorem Trim.pile_site (h : Trim G z L G' z' ι) (h2 : 2 ≤ G'.degree z') : pile G' z' + L.card = pile G z := by
  -- Reuses `LargeTrees.ManyLeaves.pile` (`ManyLeaves/Prepare.lean`) and `convert` (`ManyLeaves/AlongFailures.lean`).
  unfold pile
  rw [← card_image_of_injective _ ι.injective, ← card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨b, ⟨hzb, hdb⟩, rfl⟩ | hv)
      · rw [← h.site]
        refine ⟨(h.adj z' b).1 hzb, ?_⟩
        convert (h.degree_eq_one_iff h2 b).1 (by convert hdb)
      · exact ⟨(h.leaf v hv).1, by convert (h.leaf v hv).2⟩
    · rintro ⟨hzv, hdv⟩
      by_cases hvL : v ∈ L
      · exact Or.inr hvL
      · obtain ⟨b, rfl⟩ := (h.range v).1 hvL
        refine Or.inl ⟨b, ⟨(h.adj z' b).2 ?_, ?_⟩, rfl⟩
        · rwa [h.site]
        · convert (h.degree_eq_one_iff h2 b).2 (by convert hdv)
  · rw [disjoint_left]
    intro v hv1 hv2
    obtain ⟨b, -, rfl⟩ := mem_image.1 hv1
    exact (h.range (ι b)).2 ⟨b, rfl⟩ hv2

theorem Trim.leafParents_le (h : Trim G z L G' z' ι) (h2 : 2 ≤ G'.degree z') :
    (leafParents G').card ≤ (leafParents G).card := by
  -- Reuses `LargeTrees.ManyLeaves.leafParents` (`ManyLeaves/Sections.lean`) and `convert` (`ManyLeaves/AlongFailures.lean`).
  refine card_le_card_of_injOn ι (fun a ha => ?_) (fun _ _ _ _ he => ι.injective he)
  simp only [leafParents, mem_filter, mem_univ, true_and] at ha ⊢
  obtain ⟨b, hab, hdb⟩ := ha
  refine ⟨ι b, (h.adj a b).1 hab, ?_⟩
  convert (h.degree_eq_one_iff h2 b).1 (by convert hdb)

/-- The removed leaves are put back at `0`, with the unused labels. -/
theorem Trim.graceful (h : Trim G z L G' z' ι) (hG : G.IsTree) (hf : GracefulAt G' z') : Graceful G := by
  -- Reuses `RandomTree.Prune.rooted` / `Rooted.first` / `Rooted.top` / `Rooted.step` (`Graceful/Rooted.lean`),
  -- `RandomTree.Prune.leaf_unique` (`Graceful/Prune.lean`), `LargeTrees.BoundedSkeleton.rooted_inj` (`BoundedSkeleton/RootedTrees.lean`),
  -- `LargeTrees.BoundedSkeleton.len` / `len_mk` / `lens` / `mem_lens` / `nodup_lens` / `eq_of_nodup` (`BoundedSkeleton/AlphaLabellings.lean`),
  -- and `LargeTrees.ManyLeaves.fill_zero` / `lens_eq_erase` (`ManyLeaves/FillAtZero.lean`).
  obtain ⟨g, hg0, hgbij⟩ := hf
  obtain ⟨R⟩ := RandomTree.Prune.rooted hG z
  have hzL : z ∉ L := fun hz => G.loopless z (h.leaf z hz).1
  have hzC : z ∈ Lᶜ := mem_compl.2 hzL
  have hout : ∀ v ∉ Lᶜ, R.p v = z := fun v hv => by
    rw [mem_compl, not_not] at hv
    exact R.first (h.leaf v hv).1
  have hin : ∀ v ∈ Lᶜ, R.p v ∈ Lᶜ := by
    intro v hv
    rw [mem_compl] at hv ⊢
    intro hpL
    by_cases hvz : v = z
    · subst hvz
      rw [R.top] at hpL
      exact hzL hpL
    · have hp := h.leaf (R.p v) hpL
      exact hvz (RandomTree.Prune.leaf_unique (by convert hp.2) (R.step v hvz).symm hp.1.symm)
  let f : Fin n → ℕ := fun v => if hv : ∃ a, ι a = v then (g (Classical.choose hv)).val else 0
  have hfι : ∀ a, f (ι a) = (g a).val := fun a => by
    have hex : ∃ b, ι b = ι a := ⟨a, rfl⟩
    simp only [f, dif_pos hex]
    rw [ι.injective (Classical.choose_spec hex)]
  have hf0 : f z = 0 := by rw [← h.site, hfι, hg0]
  have hinj : Set.InjOn f ↑Lᶜ := by
    intro v hv w hw hvw
    rw [mem_coe, mem_compl] at hv hw
    obtain ⟨a, rfl⟩ := (h.range v).1 hv
    obtain ⟨b, rfl⟩ := (h.range w).1 hw
    rw [hfι, hfι] at hvw
    rw [g.injective (Fin.ext hvw)]
  have hlt : ∀ v ∈ Lᶜ, f v < n := by
    intro v hv
    rw [mem_compl] at hv
    obtain ⟨a, rfl⟩ := (h.range v).1 hv
    rw [hfι]
    have hgk : (g a).val < k := (g a).isLt
    have hkn : k ≤ n := by have := h.size; omega
    omega
  have hC_erase : Lᶜ.erase z = (univ.erase z').map ι := by
    ext v
    simp only [mem_erase, mem_compl, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨hvz, hvL⟩
      obtain ⟨a, rfl⟩ := (h.range v).1 hvL
      exact ⟨a, ⟨fun haz => hvz (by rw [haz, h.site]), True.intro⟩, rfl⟩
    · rintro ⟨a, haz, rfl⟩
      exact ⟨fun hia => haz.1 (ι.injective (hia.trans h.site.symm)), (h.range (ι a)).2 ⟨a, rfl⟩⟩
  have hrhs : (Lᶜ.erase z).val.map f = LargeTrees.BoundedSkeleton.lens k := by
    rw [hC_erase, map_val, Multiset.map_map]
    have heq : (univ.erase z').val.map (f ∘ ι) = (univ.erase z').val.map fun a => (g a).val :=
      Multiset.map_congr rfl fun a _ => hfι a
    rw [heq]
    have hginj : Function.Injective fun a => (g a).val := fun a b hab => g.injective (Fin.ext hab)
    have hguniv : (univ : Finset (Fin k)).val.map (fun a => (g a).val) = Multiset.range k := by
      refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
        (Multiset.Nodup.map hginj univ.nodup)).2 fun x hx => ?_) (by simp)
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
      exact Multiset.mem_range.2 (g a).isLt
    rw [erase_val, Multiset.map_erase _ hginj, hguniv]
    rw [hg0, ← lens_eq_erase]
  let ℓG : Sym2 (Fin n) → ℕ := Sym2.lift ⟨fun x y => LargeTrees.BoundedSkeleton.len s(f x, f y),
    fun x y => by dsimp; exact Nat.add_comm _ _⟩
  let ℓG' : Sym2 (Fin k) → ℕ := Sym2.lift ⟨fun i j => ((g i).val - ((g j).val : ℤ)).natAbs,
    fun i j => by dsimp; omega⟩
  have hℓ_map : ∀ e : Sym2 (Fin k), ℓG (ι.sym2Map e) = ℓG' e := by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      simp only [ℓG, ℓG', Function.Embedding.sym2Map_apply, Sym2.map_pair_eq, Sym2.lift_mk,
        hfι, LargeTrees.BoundedSkeleton.len_mk]
      omega
  set E1 : Finset (Sym2 (Fin n)) := (Lᶜ.erase z).image fun v => s(v, R.p v) with hE1
  set E2 : Finset (Sym2 (Fin n)) := G'.edgeFinset.map ι.sym2Map with hE2
  have hE1_inj : Set.InjOn (fun v => s(v, R.p v)) ↑(Lᶜ.erase z) :=
    (LargeTrees.BoundedSkeleton.rooted_inj R).mono (coe_subset.2 (erase_subset_erase z (subset_univ _)))
  have hE12 : E1 ⊆ E2 := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    have hvz : v ≠ z := ne_of_mem_erase hv
    have hvC : v ∈ Lᶜ := mem_of_mem_erase hv
    have hpC : R.p v ∈ Lᶜ := hin v hvC
    obtain ⟨a, rfl⟩ := (h.range v).1 (mem_compl.1 hvC)
    obtain ⟨b, hb⟩ := (h.range (R.p (ι a))).1 (mem_compl.1 hpC)
    have hadj : G'.Adj a b := (h.adj a b).2 (by rw [hb]; exact R.step (ι a) hvz)
    refine mem_map.2 ⟨s(a, b), SimpleGraph.mem_edgeFinset.2 (G'.mem_edgeSet.2 hadj), ?_⟩
    simp [hb]
  have hE12_eq : E1 = E2 := by
    refine eq_of_subset_of_card_le hE12 ?_
    have hec := h.tree.card_edgeFinset
    rw [Fintype.card_fin] at hec
    rw [hE2, card_map, hE1, card_image_of_injOn hE1_inj, hC_erase, card_map,
      card_erase_of_mem (mem_univ z'), card_univ, Fintype.card_fin]
    omega
  have hlhs : ((Lᶜ.erase z).val.map fun v => LargeTrees.BoundedSkeleton.len s(f v, f (R.p v))) =
      LargeTrees.BoundedSkeleton.lens k := by
    have e1 : ((Lᶜ.erase z).val.map fun v => LargeTrees.BoundedSkeleton.len s(f v, f (R.p v))) =
        ((Lᶜ.erase z).val.map fun v => s(v, R.p v)).map ℓG := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun _ _ => rfl
    rw [e1, ← image_val_of_injOn hE1_inj, ← hE1, hE12_eq, hE2, map_val, Multiset.map_map]
    have e2 : G'.edgeFinset.val.map (ℓG ∘ ι.sym2Map) = G'.edgeFinset.val.map ℓG' :=
      Multiset.map_congr rfl fun e _ => hℓ_map e
    rw [e2]
    refine LargeTrees.BoundedSkeleton.eq_of_nodup (G'.edgeFinset.nodup.map_on hgbij.injOn)
      (LargeTrees.BoundedSkeleton.nodup_lens k) fun d => ?_
    rw [Multiset.mem_map, LargeTrees.BoundedSkeleton.mem_lens]
    have hkpos : 0 < k := z'.pos
    constructor
    · rintro ⟨e, he, rfl⟩
      have hd := hgbij.mapsTo (mem_coe.2 he)
      rw [Set.mem_Icc] at hd
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
      have hlt : ℓG' e < k - 1 + 1 := Nat.lt_succ_of_le hd.2
      rw [hk1] at hlt
      exact ⟨hd.1, hlt⟩
    · rintro ⟨hd1, hdk⟩
      have hdI : d ∈ Set.Icc 1 (k - 1) := Set.mem_Icc.2 ⟨hd1, by omega⟩
      obtain ⟨e, he, hde⟩ := hgbij.surjOn hdI
      exact ⟨e, mem_coe.1 he, hde⟩
  exact fill_zero R Lᶜ hzC hout hin f hf0 hinj hlt (hlhs.trans hrhs.symm)

end LargeTrees.ManyLeaves

/-!
| Theorem | Status | Reused | Step trusted least |
|---|---|---|---|
| `exists_trim` | complete | `RandomTree.Prune.remove`, `tree_remove`, `degree_remove`, `leaf_unique` (`Graceful/Prune.lean`) | `convert hd.symm` on `degree_remove` inside the `succ m` inductive step |
| `Trim.degree_ne` | complete | `SimpleGraph.card_neighborFinset_eq_degree`, `SimpleGraph.mem_neighborFinset`, `RandomTree.Prune.leaf_unique` | `congr 1` reducing `((G'.neighborFinset a).image ι).card = (G.neighborFinset (ι a)).card` |
| `Trim.degree_site` | complete | `SimpleGraph.card_neighborFinset_eq_degree`, `SimpleGraph.mem_neighborFinset` | `rw [← card_union_of_disjoint]` matching `((G'.neighborFinset z').image ι).card + L.card` |
| `Trim.pile_ne` | complete | `LargeTrees.ManyLeaves.pile` (`ManyLeaves/Prepare.lean`), `RandomTree.Prune.leaf_unique`, `convert` (`ManyLeaves/AlongFailures.lean`) | `convert (h.degree_eq_one_iff h2 b).1 (by convert hdb)` matching `Fintype` instances |
| `Trim.pile_site` | complete | `LargeTrees.ManyLeaves.pile` (`ManyLeaves/Prepare.lean`), `convert` (`ManyLeaves/AlongFailures.lean`) | `rw [← card_image_of_injective _ ι.injective, ← card_union_of_disjoint]` and nested `convert` |
| `Trim.leafParents_le` | complete | `LargeTrees.ManyLeaves.leafParents` (`ManyLeaves/Sections.lean`), `convert` (`ManyLeaves/AlongFailures.lean`) | `card_le_card_of_injOn ι` and `convert` on `G'.degree b = 1` vs `G.degree (ι b) = 1` |
| `Trim.graceful` | complete | `RandomTree.Prune.rooted` / `Rooted.*`, `leaf_unique`, `LargeTrees.BoundedSkeleton.rooted_inj`, `len`/`lens`/`eq_of_nodup`, `fill_zero`, `lens_eq_erase` | `LargeTrees.BoundedSkeleton.eq_of_nodup (G'.edgeFinset.nodup.map_on hgbij.injOn)` matching `ℓG'` to the `Sym2.lift` in `GracefulAt` |
-/
