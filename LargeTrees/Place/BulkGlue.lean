import LargeTrees.Place.CoreRules
import LargeTrees.Place.GluePlacements
import LargeTrees.Place.Medium.Bulk

/-!
# The chosen bulk pieces give a valid labelling

`Geo`: leaves with parents at labelled sites, and blocks of consecutive chain vertices that touch no labelled vertex. `bulk_glue`: disjoint good pieces, placed
over the labelled core, give a valid labelling that uses exactly the objects of the core and of the pieces.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune LargeTrees.Rows Function LargeTrees.Place.Med
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {Y₀ : Finset (Fin (m+1))} {f₀ : Fin (m+1) → Fin (m+1)}

/-- **A block of a chain** that touches no labelled vertex. -/
theorem block_ok (hf : Valid G Y₀ f₀) {L : ℕ} {b : ℕ → Fin (m+1)} (hbY : ∀ i < L, b i ∉ Y₀) (hadj : ∀ i, i+1 < L → G.Adj (b i) (b (i+1)))
    (honly : ∀ i < L, ∀ z, G.Adj (b i) z → z ∉ Y₀ ∧ ∀ j < L, z = b j → j = i+1 ∨ i = j+1) {g : Fin (m+1) → Fin (m+1)} {lb : ℕ → Fin (m+1)} {ln : ℕ → ℕ}
    (hg : ∀ i < L, g (b i) = lb i) (hl : ∀ i < L, ∀ j < L, lb i = lb j → i = j) (hl' : ∀ i < L, lb i ∉ Y₀.image f₀) (hd : ∀ i, i+1 < L → distLabel (lb i) (lb (i+1)) = ln i)
    (hn : ∀ i, i+1 < L → ∀ j, j+1 < L → ln i = ln j → i = j) (hn' : ∀ i, i+1 < L → ln i ∉ lengths G Y₀ f₀) :
    Valid G (Y₀ ∪ (range L).image b) (over f₀ ((range L).image b) g) ∧ fresh G Y₀ f₀ ((range L).image b) g = (range (L-1)).image ln := by
  set Z := (range L).image b with hZ
  have mZ {i} (hi : i < L) : b i ∈ Z := mem_image_of_mem _ (mem_range.2 hi)
  have oZ {i} (hi : i < L) : over f₀ Z g (b i) = lb i := (if_pos (mZ hi)).trans (hg i hi)
  have oY : Set.EqOn (over f₀ Z g) f₀ ↑Y₀ := fun y hy => if_neg fun h => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    exact hbY i (mem_range.1 hi) (mem_coe.1 hy)
  have edges {a : Sym2 (Fin (m+1))} (ha : a ∈ internal G (Y₀ ∪ Z)) : a ∈ internal G Y₀ ∨ ∃ i, i+1 < L ∧ a = s(b i, b (i+1)) := by
    induction a using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨h1, h2⟩ := mem_inter.1 ha
      have h1 : G.Adj x y := by simpa using h1
      obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.1 h2
      have two {x y} (hx : x ∈ Z) (hy : y ∈ Y₀ ∪ Z) (h1 : G.Adj x y) : ∃ i, i+1 < L ∧ s(x, y) = s(b i, b (i+1)) := by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        obtain ⟨h3, h4⟩ := honly i (mem_range.1 hi) y h1
        obtain ⟨j, hj, rfl⟩ := mem_image.1 ((mem_union.1 hy).resolve_left h3)
        rcases h4 j (mem_range.1 hj) rfl with rfl | rfl
        · exact ⟨i, mem_range.1 hj, rfl⟩
        · exact ⟨j, mem_range.1 hi, Sym2.eq_swap⟩
      rcases mem_union.1 hx with hx' | hx'
      · rcases mem_union.1 hy with hy' | hy'
        · exact .inl (mem_inter.2 ⟨by simpa using h1, mk_mem_sym2_iff.2 ⟨hx', hy'⟩⟩)
        · obtain ⟨i, hi, h3⟩ := two hy' hx h1.symm
          exact .inr ⟨i, hi, Sym2.eq_swap.trans h3⟩
      · exact .inr (two hx' hy h1)
  have new {i} (hi : i+1 < L) : partialLength (over f₀ Z g) s(b i, b (i+1)) = ln i := by
    show distLabel (over f₀ Z g (b i)) (over f₀ Z g (b (i+1))) = _
    rw [oZ (Nat.lt_of_succ_lt hi), oZ hi, hd i hi]
  have inew {i} (hi : i+1 < L) : s(b i, b (i+1)) ∈ internal G (Y₀ ∪ Z) :=
    mem_inter.2 ⟨by simpa using hadj i hi, mk_mem_sym2_iff.2 ⟨mem_union_right _ (mZ (Nat.lt_of_succ_lt hi)), mem_union_right _ (mZ hi)⟩⟩
  have onew {i} (hi : i+1 < L) : s(b i, b (i+1)) ∉ internal G Y₀ := fun h => hbY i (Nat.lt_of_succ_lt hi) (mk_mem_sym2_iff.1 (mem_inter.1 h).2).1
  have old {a} (ha : a ∈ internal G Y₀) : partialLength (over f₀ Z g) a = partialLength f₀ a := same_length G oY (mem_coe.2 ha)
  refine ⟨⟨fun x hx y hy hxy => ?_, fun a ha a' ha' h => ?_⟩, ?_⟩
  · rcases mem_union.1 (mem_coe.1 hx) with hx | hx <;> rcases mem_union.1 (mem_coe.1 hy) with hy | hy
    · exact hf.inj (mem_coe.2 hx) (mem_coe.2 hy) (by rwa [oY (mem_coe.2 hx), oY (mem_coe.2 hy)] at hxy)
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      rw [oY (mem_coe.2 hx), oZ (mem_range.1 hi)] at hxy
      exact absurd (mem_image.2 ⟨x, hx, hxy⟩) (hl' i (mem_range.1 hi))
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      rw [oY (mem_coe.2 hy), oZ (mem_range.1 hi)] at hxy
      exact absurd (mem_image.2 ⟨y, hy, hxy.symm⟩) (hl' i (mem_range.1 hi))
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      rw [oZ (mem_range.1 hi), oZ (mem_range.1 hj)] at hxy
      rw [hl i (mem_range.1 hi) j (mem_range.1 hj) hxy]
  · rcases edges (mem_coe.1 ha) with ha | ⟨i, hi, rfl⟩ <;> rcases edges (mem_coe.1 ha') with ha' | ⟨j, hj, rfl⟩
    · exact hf.diff (mem_coe.2 ha) (mem_coe.2 ha') (by rwa [old ha, old ha'] at h)
    · rw [old ha, new hj] at h
      exact absurd (mem_image.2 ⟨a, ha, h⟩) (hn' j hj)
    · rw [old ha', new hi] at h
      exact absurd (mem_image.2 ⟨a', ha', h.symm⟩) (hn' i hi)
    · rw [new hi, new hj] at h
      rw [hn i hi j hj h]
  · ext d
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := mem_image.1 h
      obtain ⟨h1, h2⟩ := mem_sdiff.1 ha
      obtain ⟨i, hi, rfl⟩ := (edges h1).resolve_left h2
      rw [new hi]
      exact mem_image_of_mem _ (mem_range.2 (by omega))
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      have hi : i+1 < L := by have := mem_range.1 hi; omega
      exact mem_image.2 ⟨_, mem_sdiff.2 ⟨inew hi, onew hi⟩, new hi⟩

/-- **A leaf.** -/
theorem leaf_ok (hf : Valid G Y₀ f₀) {v p : Fin (m+1)} (hv : v ∉ Y₀) (hp : p ∈ Y₀) (adj : G.Adj v p) (only : ∀ z, G.Adj v z → z = p) {g : Fin (m+1) → Fin (m+1)}
    (hl : g v ∉ Y₀.image f₀) (hd : distLabel (g v) (f₀ p) ∉ lengths G Y₀ f₀) :
    Valid G (Y₀ ∪ {v}) (over f₀ {v} g) ∧ fresh G Y₀ f₀ {v} g = {distLabel (g v) (f₀ p)} := by
  have hprev : previous G Y₀ v = {p} := Subset.antisymm (fun y hy => mem_singleton.2 (only y ((G.mem_neighborFinset _ _).1 (mem_inter.1 hy).2)))
    (singleton_subset_iff.2 (mem_inter.2 ⟨hp, (G.mem_neighborFinset _ _).2 adj⟩))
  have ex := hf.step (P:=univ) (D:={distLabel (g v) (f₀ p)}) hv hl (by
    rw [hprev, image_singleton]
    refine mem_filter.2 ⟨mem_univ _, fun y hy => ?_, ?_⟩
    · rw [mem_singleton.1 hy]; exact mem_singleton_self _
    · rw [coe_singleton]; exact Set.injOn_singleton _ _) (fun j hj => by rw [hprev] at hj; rw [mem_singleton.1 hj]; exact hd)
  have eY : Y₀ ∪ {v} = insert v Y₀ := by rw [union_comm]; rfl
  have eo : over f₀ {v} g = update f₀ v (g v) := by
    funext y
    by_cases h : y = v
    · subst h; rw [update_self]; exact if_pos (mem_singleton_self _)
    · rw [update_of_ne h]; exact if_neg fun h1 => h (mem_singleton.1 h1)
  refine ⟨by rw [eY, eo]; exact ex.ok, ?_⟩
  ext d
  rw [fresh, eY, eo, mem_singleton]
  have ov : update f₀ v (g v) v = g v := update_self _ _ _
  have op : update f₀ v (g v) p = f₀ p := update_of_ne (fun h => hv (by rw [← h]; exact hp)) _ _
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h
    obtain ⟨h1, h2⟩ := mem_sdiff.1 ha
    exact mem_singleton.1 (ex.dif a h1 h2)
  · rintro rfl
    refine mem_image.2 ⟨s(v, p), mem_sdiff.2 ⟨mem_inter.2 ⟨by simpa using adj, mk_mem_sym2_iff.2 ⟨mem_insert_self _ _, mem_insert_of_mem hp⟩⟩, fun h => hv (mk_mem_sym2_iff.1 (mem_inter.1 h).2).1⟩, ?_⟩
    show distLabel (update f₀ v (g v) v) (update f₀ v (g v) p) = _
    rw [ov, op]

variable {L w : ℕ} {Lf Bk : Type} [Fintype Lf] [Fintype Bk]

/-- Leaves and blocks around a labelled set. -/
structure Geo (G : SimpleGraph (Fin (m+1))) (Y₀ : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1)) (S : Blk Lf) (L : ℕ) (lv pa : Lf → Fin (m+1)) (bv : Bk → ℕ → Fin (m+1)) : Prop where
  lvi : Injective lv
  lv0 : ∀ l, lv l ∉ Y₀
  pa0 : ∀ l, pa l ∈ Y₀
  adj : ∀ l, G.Adj (lv l) (pa l)
  only : ∀ l z, G.Adj (lv l) z → z = pa l
  lab : ∀ l, (f₀ (pa l)).val = ats m (S.lo l) (S.e l)
  bvi : ∀ β β' i i', i < L → i' < L → bv β i = bv β' i' → β = β' ∧ i = i'
  bv0 : ∀ β i, i < L → bv β i ∉ Y₀
  badj : ∀ β i, i + 1 < L → G.Adj (bv β i) (bv β (i+1))
  bonly : ∀ β i, i < L → ∀ z, G.Adj (bv β i) z → z ∉ Y₀ ∧ (∀ l, z ≠ lv l) ∧ ∀ β' i', i' < L → z = bv β' i' → β' = β ∧ (i' = i+1 ∨ i = i'+1)

/-- Vertices of a piece. -/
def Zp (L : ℕ) (lv : Lf → Fin (m+1)) (bv : Bk → ℕ → Fin (m+1)) : Edg m L w Lf Bk → Finset (Fin (m+1))
  | .inl (l, _) => {lv l}
  | .inr (β, _, _) => (range L).image (bv β)

/-- Slot of a vertex in a block. -/
def sx (L : ℕ) (b : ℕ → Fin (m+1)) (v : Fin (m+1)) : ℕ := if h : ∃ i, i < L ∧ b i = v then h.choose else 0

/-- Labels of a piece. -/
def gp (S : Blk Lf) (bv : Bk → ℕ → Fin (m+1)) : Edg m L w Lf Bk → Fin (m+1) → Fin (m+1)
  | .inl (l, t), _ => (ob 1 (ats m (S.lo l) t) : Nm m).2
  | .inr (β, s, σ), v => (ob 1 (slab m s σ (sx L (bv β) v)) : Nm m).2

variable {S : Blk Lf} {lv pa : Lf → Fin (m+1)} {bv : Bk → ℕ → Fin (m+1)} {J H : ℕ} {T Ψ : ℕ → ℝ} {X₀ : Finset (Nm m)}

theorem slab_dist (hw : 0 < w) {s : ℕ} (hs : s + 2*w + 2 + J ≤ m) (σ : Fin L → Fin w) (i : ℕ) :
    (((slab m s σ i : ℕ) : ℤ) - (slab m s σ (i+1) : ℕ)).natAbs = slen m s σ i := by
  have o1 := off_lt hw σ i
  have o2 := off_lt hw σ (i+1)
  unfold slab slen
  by_cases h : i % 2 = 0
  · rw [if_pos h, if_neg (show ¬ (i+1) % 2 = 0 by omega)]; omega
  · rw [if_neg h, if_pos (show (i+1) % 2 = 0 by omega)]; omega

/-- A good piece over the core. -/
theorem piece_ok (hf : Valid G Y₀ f₀) (hg : Geo G Y₀ f₀ S L lv pa bv) (hS : S.Ok m L w J H Bk T Ψ) (hU : Uo G Y₀ f₀ ⊆ X₀) {e : Edg m L w Lf Bk} (he : Gd S X₀ e) :
    Valid G (Y₀ ∪ Zp L lv bv e) (over f₀ (Zp L lv bv e) (gp S bv e)) ∧ (∀ y, y ∈ (Zp L lv bv e).image (gp S bv e) ↔ ((1 : Fin 3), y) ∈ Obs S e) ∧
      (∀ d : Fin (m+1), d.val ∈ fresh G Y₀ f₀ (Zp L lv bv e) (gp S bv e) ↔ ((2 : Fin 3), d) ∈ Obs S e) ∧ ∀ d ∈ fresh G Y₀ f₀ (Zp L lv bv e) (gp S bv e), d ≤ m := by
  obtain ⟨h1, h2⟩ := he
  have nl {x : ℕ} (hx : (ob 1 x : Nm m) ∈ Obs S e) : (ob 1 x : Nm m).2 ∉ Y₀.image f₀ := fun h => h1 _ hx (hU (mem_filter.2 ⟨mem_univ _, .inl ⟨rfl, h⟩⟩))
  have nn {d : ℕ} (hd : d ≤ m) (hx : (ob 2 d : Nm m) ∈ Obs S e) : d ∉ lengths G Y₀ f₀ := fun h => h1 _ hx (hU (mem_filter.2 ⟨mem_univ _, .inr ⟨rfl, by rw [ob_val hd]; exact h⟩⟩))
  have ne12 {x d : ℕ} : (ob 1 x : Nm m) ≠ ob 2 d := fun h => absurd (congrArg Prod.fst h) (show (1 : Fin 3) ≠ 2 by decide)
  have o2 {d : Fin (m+1)} {x : ℕ} (hx : x ≤ m) : (((2 : Fin 3), d) : Nm m) = ob 2 x ↔ d.val = x := by
    constructor
    · intro h; rw [← ob_val (m:=m) (i:=2) hx, ← h]
    · intro h; exact Prod.ext rfl (Fin.ext (by rw [ob_val hx]; exact h))
  rcases e with ⟨l, t⟩ | ⟨β, s, σ⟩
  · -- a leaf
    obtain ⟨h3, h4⟩ := h2
    have ht := Nat.lt_succ_iff.1 t.isLt
    have hte : S.e l < t.val := (hS.e0 l).trans_lt (hS.gH _ h4)
    have hdm : t.val - S.e l ≤ m := (Nat.sub_le _ _).trans ht
    have m1 : (ob 1 (ats m (S.lo l) t) : Nm m) ∈ Obs S (.inl (l, t) : Edg m L w Lf Bk) := mem_insert_self _ _
    have m2 : (ob 2 (t.val - S.e l) : Nm m) ∈ Obs S (.inl (l, t) : Edg m L w Lf Bk) := mem_insert_of_mem (mem_singleton_self _)
    have hdist : distLabel (gp S bv (.inl (l, t) : Edg m L w Lf Bk) (lv l)) (f₀ (pa l)) = t.val - S.e l := by
      show (((ob 1 (ats m (S.lo l) t) : Nm m).2.val : ℤ) - (f₀ (pa l)).val).natAbs = _
      rw [ob_val (ats_le ht), hg.lab l]
      unfold ats
      split <;> omega
    obtain ⟨k1, k2⟩ := leaf_ok hf (hg.lv0 l) (hg.pa0 l) (hg.adj l) (hg.only l) (g:=gp S bv (.inl (l, t) : Edg m L w Lf Bk)) (nl m1) (by rw [hdist]; exact nn hdm m2)
    rw [hdist] at k2
    have k2' : fresh G Y₀ f₀ (Zp L lv bv (.inl (l, t) : Edg m L w Lf Bk)) (gp S bv (.inl (l, t) : Edg m L w Lf Bk)) = {t.val - S.e l} := k2
    refine ⟨k1, fun y => ?_, fun d => ?_, fun d hd => ?_⟩
    · show y ∈ ({lv l} : Finset (Fin (m+1))).image _ ↔ _ ∈ ({ob 1 (ats m (S.lo l) t), ob 2 (t.val - S.e l)} : Finset (Nm m))
      rw [image_singleton, mem_singleton, mem_insert, mem_singleton]
      constructor
      · rintro rfl; exact .inl rfl
      · rintro (h | h)
        · exact congrArg Prod.snd h
        · exact absurd (congrArg Prod.fst h) (show (1 : Fin 3) ≠ 2 by decide)
    · rw [k2', mem_singleton]
      show _ ↔ _ ∈ ({ob 1 (ats m (S.lo l) t), ob 2 (t.val - S.e l)} : Finset (Nm m))
      rw [mem_insert, mem_singleton, o2 hdm]
      exact ⟨.inr, fun h => h.resolve_left fun h => absurd (congrArg Prod.fst h) (show (2 : Fin 3) ≠ 1 by decide)⟩
    · rw [k2', mem_singleton] at hd; rw [hd]; exact hdm
  · -- a block
    obtain ⟨h3, h4⟩ := h2
    have hs := hS.br _ h4
    have hsb (i) : slab m s σ i ≤ m := slab_le hS.hw hs σ i
    have hsn (i) : slen m s σ i ≤ m := slen_le _ _ _
    have mo {a : Bool × ℕ} (ha : a ∈ slt L) : slO m s σ a ∈ Obs S (.inr (β, s, σ) : Edg m L w Lf Bk) := mem_blk.2 ⟨a, ha, rfl⟩
    have sl {i} (hi : i < L) : ((false, i) : Bool × ℕ) ∈ slt L := mem_union_left _ (mem_image_of_mem _ (mem_range.2 hi))
    have sn {i} (hi : i+1 < L) : ((true, i) : Bool × ℕ) ∈ slt L := mem_union_right _ (mem_image_of_mem _ (mem_range.2 (by omega)))
    have hsx {i} (hi : i < L) : sx L (bv β) (bv β i) = i := by
      have h : ∃ j, j < L ∧ bv β j = bv β i := ⟨i, hi, rfl⟩
      rw [sx, dif_pos h]
      exact (hg.bvi β β _ _ h.choose_spec.1 hi h.choose_spec.2).2
    have hgb {i} (hi : i < L) : gp S bv (.inr (β, s, σ) : Edg m L w Lf Bk) (bv β i) = (ob 1 (slab m s σ i) : Nm m).2 := by
      show (ob 1 (slab m s σ (sx L (bv β) (bv β i))) : Nm m).2 = _
      rw [hsx hi]
    obtain ⟨k1, k2⟩ := block_ok hf (L:=L) (b:=bv β) (hg.bv0 β) (hg.badj β)
      (fun i hi z hz => ⟨(hg.bonly β i hi z hz).1, fun j hj h => ((hg.bonly β i hi z hz).2.2 β j hj h).2⟩)
      (g:=gp S bv (.inr (β, s, σ) : Edg m L w Lf Bk)) (lb:=fun i => (ob 1 (slab m s σ i) : Nm m).2) (ln:=slen m s σ) (fun i hi => hgb hi)
      (fun i hi j hj h => Classical.byContradiction fun hij => h3 _ (sl hi) _ (sl hj) (fun h => hij (congrArg Prod.snd h)) (by
        have h := congrArg Fin.val h
        dsimp only at h
        rwa [ob_val (hsb i), ob_val (hsb j)] at h))
      (fun i hi => nl (mo (sl hi)))
      (fun i hi => by
        show (((ob 1 (slab m s σ i) : Nm m).2.val : ℤ) - (ob 1 (slab m s σ (i+1)) : Nm m).2.val).natAbs = _
        rw [ob_val (hsb i), ob_val (hsb (i+1)), slab_dist hS.hw hs σ i])
      (fun i hi j hj h => Classical.byContradiction fun hij => h3 _ (sn hi) _ (sn hj) (fun h => hij (congrArg Prod.snd h)) h)
      (fun i hi => nn (hsn i) (mo (sn hi)))
    refine ⟨k1, fun y => ?_, fun d => ?_, fun d hd => ?_⟩
    · show y ∈ ((range L).image (bv β)).image _ ↔ _ ∈ (range L).image (fun i => (ob 1 (slab m s σ i) : Nm m)) ∪ (range (L-1)).image fun i => ob 2 (slen m s σ i)
      constructor
      · intro h
        obtain ⟨v, hv, rfl⟩ := mem_image.1 h
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
        rw [hgb (mem_range.1 hi)]
        exact mem_union_left _ (mem_image.2 ⟨i, hi, rfl⟩)
      · intro h
        rcases mem_union.1 h with h | h <;> obtain ⟨i, hi, h5⟩ := mem_image.1 h
        · exact mem_image.2 ⟨bv β i, mem_image_of_mem _ hi, (hgb (mem_range.1 hi)).trans (congrArg Prod.snd h5)⟩
        · exact absurd (congrArg Prod.fst h5) (show (2 : Fin 3) ≠ 1 by decide)
    · show d.val ∈ fresh G Y₀ f₀ ((range L).image (bv β)) _ ↔ _ ∈ (range L).image (fun i => (ob 1 (slab m s σ i) : Nm m)) ∪ (range (L-1)).image fun i => ob 2 (slen m s σ i)
      rw [k2]
      constructor
      · intro h
        obtain ⟨i, hi, h5⟩ := mem_image.1 h
        exact mem_union_right _ (mem_image.2 ⟨i, hi, ((o2 (hsn i)).2 h5.symm).symm⟩)
      · intro h
        rcases mem_union.1 h with h | h <;> obtain ⟨i, hi, h5⟩ := mem_image.1 h
        · exact absurd (congrArg Prod.fst h5) (show (1 : Fin 3) ≠ 2 by decide)
        · exact mem_image.2 ⟨i, hi, ((o2 (hsn i)).1 h5.symm).symm⟩
    · have hd : d ∈ fresh G Y₀ f₀ ((range L).image (bv β)) (gp S bv (.inr (β, s, σ) : Edg m L w Lf Bk)) := hd
      rw [k2] at hd
      obtain ⟨i, _, rfl⟩ := mem_image.1 hd
      exact hsn i

/-- **The bulk is placed.** -/
theorem bulk_glue (hf : Valid G Y₀ f₀) (hg : Geo G Y₀ f₀ S L lv pa bv) (hS : S.Ok m L w J H Bk T Ψ) (hU : Uo G Y₀ f₀ ⊆ X₀) {M : Finset (Edg m L w Lf Bk)}
    (hM : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Idx e ≠ Idx e' ∧ Disjoint (gO S X₀ e) (gO S X₀ e')) :
    ∃ Y k, Valid G Y k ∧ Y₀ ⊆ Y ∧ Set.EqOn k f₀ ↑Y₀ ∧ Uo G Y k = Uo G Y₀ f₀ ∪ M.biUnion (gO S X₀) ∧ ∀ v ∈ Y, v ∈ Y₀ ∨ (∃ l, v = lv l) ∨ ∃ β i, i < L ∧ v = bv β i := by
  let M' := M.filter fun e => Gd S X₀ e
  have hM' {e} (he : e ∈ M') : e ∈ M ∧ Gd S X₀ e := mem_filter.1 he
  have hO {e} (he : e ∈ M') : gO S X₀ e = Obs S e := if_pos (hM' he).2
  have P {e} (he : e ∈ M') := piece_ok hf hg hS hU (hM' he).2
  have dis {e e'} (he : e ∈ M') (he' : e' ∈ M') (hne : e ≠ e') : Disjoint (Obs S e) (Obs S e') := by
    have h := (hM e (hM' he).1 e' (hM' he').1 hne).2
    rwa [hO he, hO he'] at h
  -- vertices of a piece
  have zv {e : Edg m L w Lf Bk} {v} (hv : v ∈ Zp L lv bv e) : (∃ l t, e = .inl (l, t) ∧ v = lv l) ∨ ∃ β s σ i, e = .inr (β, s, σ) ∧ i < L ∧ v = bv β i := by
    rcases e with ⟨l, t⟩ | ⟨β, s, σ⟩
    · exact .inl ⟨l, t, rfl, mem_singleton.1 hv⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      exact .inr ⟨β, s, σ, i, rfl, mem_range.1 hi, rfl⟩
  have lb_ne {l β i} (hi : i < L) : lv l ≠ bv β i := fun h => (hg.bonly β i hi (pa l) (h ▸ hg.adj l)).1 (hg.pa0 l)
  have gl : Glue G Y₀ f₀ M' (Zp L lv bv) (gp S bv) := by
    refine ⟨hf, fun e _ => disjoint_left.2 fun v hv h => ?_, fun e he => (P he).1, fun e he e' he' hne => disjoint_left.2 fun v hv hv' => ?_, fun e he e' he' hne u hu v hv huv => ?_,
      fun e he e' he' hne => disjoint_left.2 fun y h1 h2 => ?_, fun e he e' he' hne => disjoint_left.2 fun d h1 h2 => ?_⟩
    · rcases zv hv with ⟨l, t, _, rfl⟩ | ⟨β, s, σ, i, _, hi, rfl⟩
      · exact hg.lv0 l h
      · exact hg.bv0 β i hi h
    · have h0 := (hM e (hM' he).1 e' (hM' he').1 hne).1
      rcases zv hv with ⟨l, t, rfl, rfl⟩ | ⟨β, s, σ, i, rfl, hi, rfl⟩ <;> rcases zv hv' with ⟨l', t', rfl, h⟩ | ⟨β', s', σ', i', rfl, hi', h⟩
      · exact h0 (congrArg Sum.inl (hg.lvi h))
      · exact lb_ne hi' h
      · exact lb_ne hi h.symm
      · exact h0 (congrArg Sum.inr (hg.bvi _ _ _ _ hi hi' h).1)
    · have h0 := (hM e (hM' he).1 e' (hM' he').1 hne).1
      rcases zv hu with ⟨l, t, rfl, rfl⟩ | ⟨β, s, σ, i, rfl, hi, rfl⟩ <;> rcases zv hv with ⟨l', t', rfl, rfl⟩ | ⟨β', s', σ', i', rfl, hi', rfl⟩
      · exact hg.lv0 l' (by rw [hg.only l _ huv]; exact hg.pa0 l)
      · exact (hg.bonly β' i' hi' _ huv.symm).2.1 l rfl
      · exact (hg.bonly β i hi _ huv).2.1 l' rfl
      · exact h0 (congrArg Sum.inr ((hg.bonly β i hi _ huv).2.2 β' i' hi' rfl).1.symm)
    · exact disjoint_left.1 (dis he he' hne) (((P he).2.1 y).1 h1) (((P he').2.1 y).1 h2)
    · have h3 := (P he).2.2.2 d h1
      exact disjoint_left.1 (dis he he' hne) (((P he).2.2.1 ⟨d, Nat.lt_succ_of_le h3⟩).1 h1) (((P he').2.2.1 ⟨d, Nat.lt_succ_of_le h3⟩).1 h2)
  refine ⟨_, _, gl.valid, subset_union_left, fun v hv => gl.start (mem_coe.1 hv), ?_, fun v hv => ?_⟩
  · ext ⟨i, y⟩
    have bu : (i, y) ∈ M.biUnion (gO S X₀) ↔ ∃ e ∈ M', (i, y) ∈ Obs S e := by
      rw [mem_biUnion]
      constructor
      · rintro ⟨e, he, h⟩
        by_cases h1 : Gd S X₀ e
        · exact ⟨e, mem_filter.2 ⟨he, h1⟩, by rwa [gO, if_pos h1] at h⟩
        · rw [gO, if_neg h1] at h; exact absurd h (not_mem_empty _)
      · rintro ⟨e, he, h⟩
        exact ⟨e, (hM' he).1, by rw [hO he]; exact h⟩
    rw [mem_union, bu, Uo, Uo, mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    have key1 : y ∈ (Y₀ ∪ M'.biUnion (Zp L lv bv)).image (glued f₀ M' (Zp L lv bv) (gp S bv)) ↔ y ∈ Y₀.image f₀ ∨ ∃ e ∈ M', ((1 : Fin 3), y) ∈ Obs S e := by
      constructor
      · intro h
        obtain ⟨v, hv, rfl⟩ := mem_image.1 h
        rcases mem_union.1 hv with hv | hv
        · rw [gl.start hv]; exact .inl (mem_image_of_mem _ hv)
        · obtain ⟨e, he, hv⟩ := mem_biUnion.1 hv
          rw [gl.at_mem he hv]
          exact .inr ⟨e, he, ((P he).2.1 _).1 (mem_image_of_mem _ hv)⟩
      · rintro (h | ⟨e, he, h⟩)
        · obtain ⟨v, hv, rfl⟩ := mem_image.1 h
          exact mem_image.2 ⟨v, mem_union_left _ hv, gl.start hv⟩
        · obtain ⟨v, hv, rfl⟩ := mem_image.1 (((P he).2.1 y).2 h)
          exact mem_image.2 ⟨v, mem_union_right _ (mem_biUnion.2 ⟨e, he, hv⟩), gl.at_mem he hv⟩
    have key2 : y.val ∈ lengths G (Y₀ ∪ M'.biUnion (Zp L lv bv)) (glued f₀ M' (Zp L lv bv) (gp S bv)) ↔ y.val ∈ lengths G Y₀ f₀ ∨ ∃ e ∈ M', ((2 : Fin 3), y) ∈ Obs S e := by
      rw [gl.lengths_eq, mem_union, mem_biUnion]
      exact or_congr_right (exists_congr fun e => and_congr_right fun he => (P he).2.2.1 y)
    rw [key1, key2]
    have k0 {e : Edg m L w Lf Bk} : ((0 : Fin 3), y) ∉ Obs S e := fun h => by
      rcases e with ⟨l, t⟩ | ⟨β, s, σ⟩
      · rcases mem_insert.1 h with h | h
        · exact absurd (congrArg Prod.fst h) (show (0 : Fin 3) ≠ 1 by decide)
        · exact absurd (congrArg Prod.fst (mem_singleton.1 h)) (show (0 : Fin 3) ≠ 2 by decide)
      · rcases mem_union.1 h with h | h <;> obtain ⟨i, _, h⟩ := mem_image.1 h
        · exact absurd (congrArg Prod.fst h) (show (1 : Fin 3) ≠ 0 by decide)
        · exact absurd (congrArg Prod.fst h) (show (2 : Fin 3) ≠ 0 by decide)
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · simp [k0]
    · simp
    · simp
  · rcases mem_union.1 hv with hv | hv
    · exact .inl hv
    · obtain ⟨e, _, hv⟩ := mem_biUnion.1 hv
      rcases zv hv with ⟨l, t, _, h⟩ | ⟨β, s, σ, i, _, hi, h⟩
      · exact .inr (.inl ⟨l, h⟩)
      · exact .inr (.inr ⟨β, i, hi, h⟩)

end LargeTrees.Place
