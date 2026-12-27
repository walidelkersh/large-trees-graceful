import LargeTrees.BoundedSkeleton.RootedTrees

/-!
# Consistent labellings and filling at zero (`density/ports.tex`, opening paragraph)

"A partial tree rooted at zero is *consistent* if its vertex labels are distinct nonnegative
integers and its lengths are precisely the positive labels, each once. Every unused rank through `N`
may then be filled by a leaf at zero."

* `fill_zero`: a consistent labelling of a core `C ∋ z` (closed under parents, with every other
  vertex a child of the root `z`) by labels `< n` extends to a graceful labelling of the whole tree.
* `graceful_of_core`: the same, with the core given as an abstract parent array `par` on
  `0, …, |C|-1` (root `0`, `par v < v`), which is the form `signed` and `anchor` produce.
-/

open Finset LargeTrees.BoundedSkeleton RandomTree
open scoped Classical

namespace LargeTrees.ManyLeaves

/-- A consistent labelling of the rooted tree `par` on `0, …, s-1` (root `0`, parent `par v`):
root label `0`, distinct labels, and the parent-edge lengths are exactly the nonzero labels. -/
def Consistent (s : ℕ) (par : ℕ → ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ Set.InjOn f (Finset.range s) ∧
    (Finset.Ico 1 s).val.map f = (Finset.Ico 1 s).val.map fun v => len s(f v, f (par v))

theorem lens_eq_erase (n : ℕ) : lens n = (Multiset.range n).erase 0 :=
  (Multiset.Nodup.ext (nodup_lens n) ((Multiset.nodup_range n).erase 0)).2 fun x => by
    rw [mem_lens, (Multiset.nodup_range n).mem_erase_iff, Multiset.mem_range]
    omega

variable {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n}

/-- **Fill at zero.** A consistent labelling of a parent-closed core `C ∋ z` by labels `< n`, all
other vertices being children of `z`, extends to a graceful labelling: the vertices outside `C`
take the unused ranks, and each has length equal to its own label. -/
theorem fill_zero (R : Prune.Rooted G z) (C : Finset (Fin n)) (hz : z ∈ C)
    (hout : ∀ v ∉ C, R.p v = z) (hin : ∀ v ∈ C, R.p v ∈ C) (f : Fin n → ℕ) (hf0 : f z = 0)
    (hinj : Set.InjOn f C) (hlt : ∀ v ∈ C, f v < n)
    (hcons : ((C.erase z).val.map fun v => len s(f v, f (R.p v))) = (C.erase z).val.map f) :
    Graceful G := by
  set U := Finset.range n \ C.image f with hU
  have hsub : C.image f ⊆ Finset.range n := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (hlt v hv)
  have hcard : Fintype.card {v // v ∈ Cᶜ} = Fintype.card {x // x ∈ U} := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hU,
      Finset.card_sdiff hsub, Finset.card_range, Finset.card_image_of_injOn hinj]
  let e := Fintype.equivOfCardEq hcard
  let g : Fin n → ℕ := fun v => if hv : v ∈ C then f v else (e ⟨v, Finset.mem_compl.2 hv⟩ : ℕ)
  have gC : ∀ v ∈ C, g v = f v := fun v hv => dif_pos hv
  have gO : ∀ v (hv : v ∉ C), g v = (e ⟨v, Finset.mem_compl.2 hv⟩ : ℕ) := fun v hv => dif_neg hv
  have gU : ∀ v ∉ C, g v ∈ U := fun v hv => by rw [gO v hv]; exact (e _).2
  have ginj : Function.Injective g := by
    intro v w h
    by_cases hv : v ∈ C <;> by_cases hw : w ∈ C
    · rw [gC v hv, gC w hw] at h; exact hinj hv hw h
    · exfalso
      have := gU w hw
      rw [← h, gC v hv, hU, Finset.mem_sdiff] at this
      exact this.2 (Finset.mem_image_of_mem f hv)
    · exfalso
      have := gU v hv
      rw [h, gC w hw, hU, Finset.mem_sdiff] at this
      exact this.2 (Finset.mem_image_of_mem f hw)
    · rw [gO v hv, gO w hw] at h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
  have glt : ∀ v, g v < n := fun v => by
    by_cases hv : v ∈ C
    · rw [gC v hv]; exact hlt v hv
    · have := gU v hv
      rw [hU, Finset.mem_sdiff, Finset.mem_range] at this
      exact this.1
  have hg : univ.val.map g = Multiset.range n := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
      (Multiset.Nodup.map ginj univ.nodup)).2 fun x hx => ?_) ?_
    · obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
      exact Multiset.mem_range.2 (glt v)
    · simp
  have hg0 : g z = 0 := by rw [gC z hz, hf0]
  refine graceful_of_rooted R g hg ?_
  have hdisj : Disjoint (C.erase z) Cᶜ := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_compl.1 hv') (Finset.mem_of_mem_erase hv)
  have hsplit : univ.erase z = (C.erase z).disjUnion Cᶜ hdisj := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_disjUnion, Finset.mem_compl]
    constructor
    · intro hv
      by_cases h : v ∈ C
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr h
    · rintro (⟨hv, -⟩ | hv)
      · exact hv
      · rintro rfl; exact hv hz
  have hval : (univ.erase z).val = (C.erase z).val + Cᶜ.val := by rw [hsplit]; rfl
  have h1 : ((C.erase z).val.map fun v => len s(g v, g (R.p v))) = (C.erase z).val.map g := by
    have e1 : ((C.erase z).val.map fun v => len s(g v, g (R.p v))) =
        (C.erase z).val.map fun v => len s(f v, f (R.p v)) := Multiset.map_congr rfl fun v hv => by
      have hvC := Finset.mem_of_mem_erase hv
      rw [gC v hvC, gC _ (hin v hvC)]
    have e2 : (C.erase z).val.map f = (C.erase z).val.map g :=
      Multiset.map_congr rfl fun v hv => (gC v (Finset.mem_of_mem_erase hv)).symm
    rw [e1, hcons, e2]
  have h2 : (Cᶜ.val.map fun v => len s(g v, g (R.p v))) = Cᶜ.val.map g :=
    Multiset.map_congr rfl fun v hv => by
      rw [hout v (Finset.mem_compl.1 hv), hg0]
      simp [len]
  rw [hval, Multiset.map_add, h1, h2, ← Multiset.map_add, ← hval, Finset.erase_val,
    Multiset.map_erase g ginj, hg, hg0, lens_eq_erase]

/-- **Fill at zero, parent-array form.** If every rooted tree on `|C|` vertices has a consistent
labelling by labels `< n`, then a tree consisting of the core `C` plus leaves at its root is graceful. -/
theorem graceful_of_core (R : Prune.Rooted G z) (C : Finset (Fin n)) (hz : z ∈ C)
    (hout : ∀ v ∉ C, R.p v = z) (hin : ∀ v ∈ C, R.p v ∈ C)
    (hlab : ∀ par : ℕ → ℕ, (∀ v, 1 ≤ v → v < C.card → par v < v) →
      ∃ f : ℕ → ℕ, Consistent C.card par f ∧ ∀ v < C.card, f v < n) : Graceful G := by
  set κ : Fin n → ℕ := fun v => n * Prune.rank G z v + v.val with hκ
  have hκinj : Set.InjOn κ C := by
    intro v _ w _ h
    have h' := congrArg (· % n) h
    simp only [hκ, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt w.isLt] at h'
    exact Fin.ext h'
  have hκp : ∀ v, v ≠ z → κ (R.p v) < κ v := fun v hv => by
    have h1 := R.decrease v hv
    have h2 := (R.p v).isLt
    simp only [hκ]
    nlinarith
  have hκz : ∀ v, v ≠ z → κ z < κ v := fun v hv => by
    have h1 := R.decrease v hv
    have h2 := z.isLt
    simp only [hκ, rank_root, mul_zero, zero_add]
    nlinarith
  obtain ⟨s', idx, hs1, hs2, hmono⟩ := enum z C κ hκinj
  have hidxz : idx z = 0 := by
    by_contra h0
    obtain ⟨h0C, h0i⟩ := hs1 0 (Finset.card_pos.2 ⟨z, hz⟩)
    have hne : s' 0 ≠ z := fun h => h0 (by rw [← h, h0i])
    have := hmono z hz (s' 0) h0C (hκz (s' 0) hne)
    rw [h0i] at this
    omega
  set par : ℕ → ℕ := fun v => idx (R.p (s' v)) with hpar
  have hpar' : ∀ v, 1 ≤ v → v < C.card → par v < v := fun v h1 h2 => by
    obtain ⟨hvC, hvi⟩ := hs1 v h2
    have hne : s' v ≠ z := fun h => by rw [h, hidxz] at hvi; omega
    have := hmono _ (hin _ hvC) _ hvC (hκp _ hne)
    rw [hvi] at this
    exact this
  obtain ⟨f, ⟨hf0, hfinj, hfc⟩, hflt⟩ := hlab par hpar'
  refine fill_zero R C hz hout hin (fun v => f (idx v)) (by simp only; rw [hidxz, hf0]) ?_ ?_ ?_
  · intro v hv w hw h
    have := hfinj (Finset.mem_range.2 (hs2 v hv).1) (Finset.mem_range.2 (hs2 w hw).1) h
    rw [← (hs2 v hv).2, ← (hs2 w hw).2, this]
  · intro v hv
    exact hflt _ (hs2 v hv).1
  · have himg : (C.erase z).image idx = Finset.Ico 1 C.card := by
      ext i
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_Ico]
      constructor
      · rintro ⟨v, ⟨hvz, hvC⟩, rfl⟩
        refine ⟨Nat.one_le_iff_ne_zero.2 fun h => hvz ?_, (hs2 v hvC).1⟩
        rw [← (hs2 v hvC).2, h, ← hidxz, (hs2 z hz).2]
      · rintro ⟨h1, h2⟩
        obtain ⟨hC, hi⟩ := hs1 i h2
        exact ⟨s' i, ⟨fun h => by rw [h, hidxz] at hi; omega, hC⟩, hi⟩
    have hinj' : Set.InjOn idx (C.erase z) := fun v hv w hw h => by
      rw [← (hs2 v (Finset.mem_of_mem_erase hv)).2, ← (hs2 w (Finset.mem_of_mem_erase hw)).2, h]
    have hval : (C.erase z).val.map idx = (Finset.Ico 1 C.card).val := by
      rw [← himg, Finset.image_val_of_injOn hinj']
    have e1 : ((C.erase z).val.map fun v => len s(f (idx v), f (idx (R.p v)))) =
        ((C.erase z).val.map idx).map (fun i => len s(f i, f (par i))) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun v hv => ?_
      simp only [Function.comp_apply, hpar]
      rw [(hs2 v (Finset.mem_of_mem_erase hv)).2]
    have e2 : (C.erase z).val.map (fun v => f (idx v)) = ((C.erase z).val.map idx).map f := by
      rw [Multiset.map_map]; rfl
    beta_reduce
    rw [e1, e2, hval]
    exact hfc.symm

end LargeTrees.ManyLeaves
