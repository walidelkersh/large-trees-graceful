import Graceful.Rooted
import LargeTrees.BoundedSkeleton.StartingTree
import LargeTrees.Reduction

/-!
# Class 1 bridge: rooted trees, chain decompositions, graceful labellings

A tree with a rooted parent function (Dumas's `Rooted`) is graceful as soon as some vertex labelling
is a bijection onto `0, …, n-1` whose parent-edge differences are `1, …, n-1`. Cutting the tree at a
vertex set `Sk` that contains the root and all vertices of degree `≠ 2` gives chains, and a graceful
chain labelling (`IsChains`) of those chains is such a labelling.
-/

open Finset SimpleGraph RandomTree
open scoped Classical

namespace LargeTrees.BoundedSkeleton

variable {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n}

/-- The edges of a rooted tree: one per non-root vertex, to its parent. -/
theorem rooted_edges (R : Prune.Rooted G z) :
    G.edgeFinset = (univ.erase z).image fun i => s(i, R.p i) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    simp only [mem_edgeFinset, mem_edgeSet, mem_image, mem_erase, mem_univ, and_true]
    constructor
    · intro h
      rcases R.all h with h1 | h1
      · refine ⟨i, fun hi => h.ne ?_, by rw [h1]⟩
        subst hi; rw [R.top] at h1; exact h1
      · refine ⟨j, fun hj => h.ne.symm ?_, by rw [h1, Sym2.eq_swap]⟩
        subst hj; rw [R.top] at h1; exact h1
    · rintro ⟨k, hk, he⟩
      have ha := R.step k hk
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha
      · exact ha.symm

theorem rooted_inj (R : Prune.Rooted G z) :
    Set.InjOn (fun i => s(i, R.p i)) ↑(univ.erase z) := by
  intro i hi j hj hh
  rcases Sym2.eq_iff.1 hh with h | ⟨h, h'⟩
  · exact h.1
  · have h₁ := R.decrease i (mem_erase.1 hi).1
    have h₂ := R.decrease j (mem_erase.1 hj).1
    rw [h'] at h₁
    rw [← h] at h₂
    omega

/-- **Graceful from a parent labelling.** -/
theorem graceful_of_rooted (R : Prune.Rooted G z) (f : Fin n → ℕ)
    (hf : (univ.val.map f) = Multiset.range n)
    (hl : ((univ.erase z).val.map fun v => len s(f v, f (R.p v))) = lens n) : Graceful G := by
  classical
  have hlt : ∀ v, f v < n := fun v => by
    have : f v ∈ univ.val.map f := Multiset.mem_map_of_mem f (mem_univ v)
    rw [hf] at this
    exact Multiset.mem_range.1 this
  have hinj : Function.Injective f := by
    have hnd : (univ.val.map f).Nodup := by rw [hf]; exact Multiset.nodup_range n
    intro a b hab
    exact (Multiset.nodup_map_iff_inj_on univ.nodup).1 hnd a (mem_univ _) b (mem_univ _) hab
  let g : Fin n → Fin n := fun v => ⟨f v, hlt v⟩
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun a b h => hinj (congrArg Fin.val h), rfl⟩
  refine ⟨Equiv.ofBijective g hg, ?_⟩
  have hval : ∀ v w : Fin n, Sym2.lift ⟨fun i j => (((Equiv.ofBijective g hg) i).val -
      (((Equiv.ofBijective g hg) j).val : ℤ)).natAbs, fun i j => by dsimp; omega⟩ s(v, w) =
      len s(f v, f w) := by
    intro v w
    simp only [Sym2.lift_mk, Equiv.ofBijective_apply, len_mk, g]
    omega
  have hnd : ((univ.erase z).val.map fun v => len s(f v, f (R.p v))).Nodup := by
    rw [hl]; exact nodup_lens n
  rw [rooted_edges R]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    rw [hval]
    have : len s(f v, f (R.p v)) ∈ lens n := by
      rw [← hl]; exact Multiset.mem_map_of_mem _ hv
    rw [mem_lens] at this
    simp only [Set.mem_Icc]
    omega
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (mem_coe.1 he₁)
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (mem_coe.1 he₂)
    rw [hval, hval] at heq
    rw [(Multiset.nodup_map_iff_inj_on (univ.erase z).nodup).1 hnd v hv w hw heq]
  · intro x hx
    simp only [Set.mem_Icc] at hx
    have : x ∈ lens n := mem_lens.2 ⟨hx.1, by omega⟩
    rw [← hl] at this
    obtain ⟨v, hv, hvx⟩ := Multiset.mem_map.1 this
    refine ⟨s(v, R.p v), mem_coe.2 (mem_image.2 ⟨v, hv, rfl⟩), ?_⟩
    rw [hval, hvx]

/-! ### Chains of a rooted tree cut at `Sk` -/

section Chains

variable (R : Prune.Rooted G z)

theorem iter_top : ∀ (r : ℕ) (v : Fin n), Prune.rank G z v ≤ r → ∀ t, r ≤ t → R.p^[t] v = z := by
  intro r
  induction r with
  | zero =>
    intro v hv t _
    by_cases h : v = z
    · subst h; exact Function.iterate_fixed R.top t
    · have := R.decrease v h; omega
  | succ r ih =>
    intro v hv t ht
    by_cases h : v = z
    · subst h; exact Function.iterate_fixed R.top t
    · have hd := R.decrease v h
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      exact ih (R.p v) (by omega) t' (by omega)

theorem p_ne (v : Fin n) (hv : v ≠ z) : R.p v ≠ v := fun h => by
  have := R.decrease v hv; rw [h] at this; omega

variable (Sk : Finset (Fin n))

/-- Steps from `v` up to the first proper ancestor in `Sk`. -/
noncomputable def upLen (v : Fin n) : ℕ :=
  if h : ∃ t, 1 ≤ t ∧ R.p^[t] v ∈ Sk then Nat.find h else 0

variable {Sk} (hz : z ∈ Sk)
include hz

theorem upLen_ex (v : Fin n) : ∃ t, 1 ≤ t ∧ R.p^[t] v ∈ Sk :=
  ⟨Prune.rank G z v + 1, by omega, by rw [iter_top R _ v le_rfl _ (by omega)]; exact hz⟩

theorem upLen_spec (v : Fin n) : 1 ≤ upLen R Sk v ∧ R.p^[upLen R Sk v] v ∈ Sk ∧
    ∀ t, 1 ≤ t → t < upLen R Sk v → R.p^[t] v ∉ Sk := by
  have h := upLen_ex R hz v
  simp only [upLen, dif_pos h]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun t ht1 ht2 hm => Nat.find_min h ht2 ⟨ht1, hm⟩⟩

omit hz in
/-- A vertex outside `Sk` (degree two, not the root) has exactly one child. -/
theorem unique_child (h2 : ∀ v, v ∉ Sk → G.degree v = 2) (hz : z ∈ Sk) {v : Fin n} (hv : v ∉ Sk)
    {y y' : Fin n} (hy : R.p y = v) (hy' : R.p y' = v) (hyz : y ≠ z) (hyz' : y' ≠ z) : y = y' := by
  by_contra hne
  have hvz : v ≠ z := fun h => hv (h ▸ hz)
  have hpv : R.p v ≠ y := fun h => by
    have h1 := R.decrease y hyz; have h2' := R.decrease v hvz; rw [hy] at h1; rw [h] at h2'; omega
  have hpv' : R.p v ≠ y' := fun h => by
    have h1 := R.decrease y' hyz'; have h2' := R.decrease v hvz; rw [hy'] at h1; rw [h] at h2'; omega
  have hsub : ({R.p v, y, y'} : Finset (Fin n)) ⊆ G.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl | rfl
    · exact R.step v hvz
    · rw [← hy]; exact (R.step w hyz).symm
    · rw [← hy']; exact (R.step w hyz').symm
  have hc := Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree, h2 v hv, Finset.card_insert_of_not_mem (by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact fun h => h.elim hpv hpv'),
    Finset.card_pair hne] at hc
  omega

omit hz in
theorem exists_child (h2 : ∀ v, v ∉ Sk → G.degree v = 2) (hz : z ∈ Sk)
    {v : Fin n} (hv : v ∉ Sk) : ∃ y, y ≠ z ∧ R.p y = v := by
  have hvz : v ≠ z := fun h => hv (h ▸ hz)
  have hc := h2 v hv
  rw [← card_neighborFinset_eq_degree] at hc
  obtain ⟨y, hy, hyp⟩ : ∃ y ∈ G.neighborFinset v, y ≠ R.p v := by
    by_contra hcon
    push_neg at hcon
    have : G.neighborFinset v ⊆ {R.p v} := fun w hw => Finset.mem_singleton.2 (hcon w hw)
    have := Finset.card_le_card this
    rw [hc, Finset.card_singleton] at this
    omega
  rw [mem_neighborFinset] at hy
  rcases R.all hy with h | h
  · exact absurd h.symm hyp
  · refine ⟨y, fun hyz => ?_, h⟩
    rw [hyz, R.top] at h
    exact hvz h.symm

omit hz in
/-- Chain injectivity: `p^a w = p^a' w'` inside the chains of `w, w' ∈ Sk` forces `w = w'`,
`a = a'`. -/
theorem chain_inj (h2 : ∀ v, v ∉ Sk → G.degree v = 2) (hz : z ∈ Sk) :
    ∀ (a a' : ℕ) (w w' : Fin n), w ∈ Sk → w' ∈ Sk → w ≠ z → w' ≠ z →
      a < upLen R Sk w → a' < upLen R Sk w' → R.p^[a] w = R.p^[a'] w' → w = w' ∧ a = a' := by
  intro a
  induction a with
  | zero =>
    intro a' w w' hw hw' _ _ _ ha' h
    rcases Nat.eq_zero_or_pos a' with rfl | hpos
    · exact ⟨h, rfl⟩
    · exfalso
      exact (upLen_spec R hz w').2.2 a' hpos ha' (by rw [← h]; exact hw)
  | succ a ih =>
    intro a' w w' hw hw' hwz hwz' ha ha' h
    rcases Nat.eq_zero_or_pos a' with rfl | hpos
    · exfalso
      exact (upLen_spec R hz w).2.2 (a + 1) (by omega) ha (by rw [h]; exact hw')
    · obtain ⟨b, rfl⟩ : ∃ b, a' = b + 1 := ⟨a' - 1, by omega⟩
      have hx : R.p^[a + 1] w ∉ Sk := (upLen_spec R hz w).2.2 (a + 1) (by omega) ha
      have hne : ∀ (c : ℕ) (u : Fin n), u ∈ Sk → u ≠ z → c < upLen R Sk u → R.p^[c] u ≠ z :=
        fun c u hu huz hc h0 => by
          rcases Nat.eq_zero_or_pos c with rfl | hc0
          · exact huz h0
          · exact (upLen_spec R hz u).2.2 c hc0 hc (by rw [h0]; exact hz)
      have hc := unique_child R h2 hz hx (y := R.p^[a] w) (y' := R.p^[b] w')
        (by rw [← Function.iterate_succ_apply' R.p]) (by rw [h, ← Function.iterate_succ_apply' R.p])
        (hne a w hw hwz (by omega)) (hne b w' hw' hwz' (by omega))
      obtain ⟨h1, h2'⟩ := ih b w w' hw hw' hwz hwz' (by omega) (by omega) hc
      exact ⟨h1, by omega⟩

omit hz in
theorem chain_surj (h2 : ∀ v, v ∉ Sk → G.degree v = 2) (hz : z ∈ Sk) :
    ∀ (k : ℕ) (x : Fin n),
      (univ.filter fun w => Prune.rank G z x < Prune.rank G z w).card ≤ k → x ≠ z →
      ∃ w, w ∈ Sk ∧ w ≠ z ∧ ∃ a < upLen R Sk w, R.p^[a] w = x := by
  intro k
  induction k with
  | zero =>
    intro x hk hx
    by_cases hxs : x ∈ Sk
    · exact ⟨x, hxs, hx, 0, (upLen_spec R hz x).1, rfl⟩
    · exfalso
      obtain ⟨y, hyz, hy⟩ := exists_child R h2 hz hxs
      have hlt : Prune.rank G z x < Prune.rank G z y := by
        have := R.decrease y hyz; rw [hy] at this; exact this
      have hm : y ∈ univ.filter fun w => Prune.rank G z x < Prune.rank G z w := by simp [hlt]
      have := Finset.card_pos.2 ⟨y, hm⟩
      omega
  | succ k ih =>
    intro x hk hx
    by_cases hxs : x ∈ Sk
    · exact ⟨x, hxs, hx, 0, (upLen_spec R hz x).1, rfl⟩
    · obtain ⟨y, hyz, hy⟩ := exists_child R h2 hz hxs
      have hlt : Prune.rank G z x < Prune.rank G z y := by
        have := R.decrease y hyz; rw [hy] at this; exact this
      have hsub : (univ.filter fun w => Prune.rank G z y < Prune.rank G z w) ⊂
          univ.filter fun w => Prune.rank G z x < Prune.rank G z w := by
        refine Finset.ssubset_iff_of_subset (fun w hw => ?_) |>.2 ⟨y, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; omega
        · simp [hlt]
        · simp
      have hcard := Finset.card_lt_card hsub
      obtain ⟨w, hw, hwz, a, ha, hpa⟩ := ih y (by omega) hyz
      refine ⟨w, hw, hwz, a + 1, ?_, by rw [Function.iterate_succ_apply', hpa, hy]⟩
      rcases Nat.lt_or_ge (a + 1) (upLen R Sk w) with h | h
      · exact h
      · exfalso
        have he : a + 1 = upLen R Sk w := by omega
        have hm := (upLen_spec R hz w).2.1
        rw [← he, Function.iterate_succ_apply', hpa, hy] at hm
        exact hxs hm

omit hz in
theorem val_map_eq_sum {α β : Type*} (s : Finset β) (h : β → α) :
    s.val.map h = ∑ x ∈ s, ({h x} : Multiset α) := by
  rw [Finset.sum_eq_multiset_sum]
  conv_lhs => rw [← Multiset.sum_map_singleton (s.val.map h)]
  rw [Multiset.map_map]
  rfl

omit hz in
/-- **Chain decomposition** of the non-root vertices, chain of `w` read from the top. -/
theorem chain_multiset (h2 : ∀ v, v ∉ Sk → G.degree v = 2) (hz : z ∈ Sk)
    {α : Type*} (g : Fin n → α) :
    (univ.erase z).val.map g = ∑ w ∈ Sk.erase z,
      (Multiset.range (upLen R Sk w)).map fun k => g (R.p^[upLen R Sk w - 1 - k] w) := by
  set I := (Sk.erase z).sigma fun w => Finset.range (upLen R Sk w) with hI
  set ψ : (Σ _ : Fin n, ℕ) → Fin n := fun x => R.p^[upLen R Sk x.1 - 1 - x.2] x.1 with hψ
  have hinj : Set.InjOn ψ ↑I := by
    rintro ⟨w, k⟩ hx ⟨w', k'⟩ hx' he
    simp only [hI, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_erase,
      Finset.mem_range] at hx hx'
    obtain ⟨h1, h2'⟩ := chain_inj R h2 hz (upLen R Sk w - 1 - k) (upLen R Sk w' - 1 - k') w w'
      hx.1.2 hx'.1.2 hx.1.1 hx'.1.1 (by omega) (by omega) he
    subst h1
    have : k = k' := by omega
    subst this; rfl
  have himg : I.image ψ = univ.erase z := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨w, k⟩, hx, rfl⟩
      simp only [hI, Finset.mem_sigma, Finset.mem_erase, Finset.mem_range] at hx
      intro h0
      have hlt : upLen R Sk w - 1 - k < upLen R Sk w := by omega
      rcases Nat.eq_zero_or_pos (upLen R Sk w - 1 - k) with h | h
      · simp only [hψ, h, Function.iterate_zero, id] at h0; exact hx.1.1 h0
      · exact (upLen_spec R hz w).2.2 _ h hlt (by simp only [hψ] at h0; rw [h0]; exact hz)
    · intro hx
      obtain ⟨w, hw, hwz, a, ha, hpa⟩ := chain_surj R h2 hz _ x le_rfl hx
      refine ⟨⟨w, upLen R Sk w - 1 - a⟩, ?_, ?_⟩
      · simp only [hI, Finset.mem_sigma, Finset.mem_erase, Finset.mem_range]
        exact ⟨⟨hwz, hw⟩, by omega⟩
      · simp only [hψ]; rw [show upLen R Sk w - 1 - (upLen R Sk w - 1 - a) = a by omega, hpa]
  rw [← himg, Finset.image_val_of_injOn hinj, Multiset.map_map, val_map_eq_sum, hI,
    Finset.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.range_val, val_map_eq_sum]
  rfl

omit hz in
theorem sum_upLen (h2 : ∀ v, v ∉ Sk → G.degree v = 2) (hz : z ∈ Sk) :
    ∑ w ∈ Sk.erase z, upLen R Sk w = n - 1 := by
  have h := congrArg Multiset.card (chain_multiset R h2 hz id)
  simp only [Multiset.card_map, Multiset.card_sum, Multiset.card_range] at h
  rw [← h, ← Finset.card_def, Finset.card_erase_of_mem (mem_univ z), Finset.card_univ,
    Fintype.card_fin]

end Chains

/-- Enumerate a finite set in increasing order of an injective key. -/
theorem enum {α : Type*} (d : α) (S : Finset α) (κ : α → ℕ) (hκ : Set.InjOn κ S) :
    ∃ (s : ℕ → α) (idx : α → ℕ), (∀ i < S.card, s i ∈ S ∧ idx (s i) = i) ∧
      (∀ v ∈ S, idx v < S.card ∧ s (idx v) = v) ∧
      (∀ v ∈ S, ∀ w ∈ S, κ v < κ w → idx v < idx w) := by
  classical
  have hK : (S.image κ).card = S.card := card_image_of_injOn hκ
  set iso := (S.image κ).orderIsoOfFin hK
  have hdec : ∀ x : {x // x ∈ S.image κ}, ∃ v, v ∈ S ∧ κ v = x.val := fun x => by
    obtain ⟨v, hv, h⟩ := mem_image.1 x.2; exact ⟨v, hv, h⟩
  choose dec hdecS hdecκ using hdec
  refine ⟨fun i => if h : i < S.card then dec (iso ⟨i, h⟩) else d,
    fun v => if h : v ∈ S then (iso.symm ⟨κ v, mem_image_of_mem κ h⟩).val else 0,
    fun i hi => ⟨?_, ?_⟩, fun v hv => ⟨?_, ?_⟩, fun v hv w hw hlt => ?_⟩
  · simp only [dif_pos hi]; exact hdecS _
  · simp only [dif_pos hi, dif_pos (hdecS _)]
    have : (⟨κ (dec (iso ⟨i, hi⟩)), mem_image_of_mem κ (hdecS _)⟩ : {x // x ∈ S.image κ}) =
        iso ⟨i, hi⟩ := Subtype.ext (hdecκ _)
    rw [this, OrderIso.symm_apply_apply]
  · simp only [dif_pos hv]; exact (iso.symm _).isLt
  · simp only [dif_pos hv, dif_pos (iso.symm _).isLt]
    apply hκ (hdecS _) hv
    rw [hdecκ]
    simp
  · simp only [dif_pos hv, dif_pos hw]
    exact Fin.lt_def.1 (iso.symm.lt_iff_lt.2 (Subtype.mk_lt_mk.2 hlt))

section Graceful

variable (R : Prune.Rooted G z)

theorem rank_root : Prune.rank G z z = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨SimpleGraph.Walk.nil, rfl⟩)

theorem rank_iter_lt {v : Fin n} (hv : v ≠ z) : ∀ t, Prune.rank G z (R.p^[t + 1] v) <
    Prune.rank G z v
  | 0 => R.decrease v hv
  | t + 1 => by
    have ih := rank_iter_lt hv t
    rw [Function.iterate_succ_apply']
    by_cases hu : R.p^[t + 1] v = z
    · rw [hu, R.top, rank_root]; omega
    · exact lt_trans (R.decrease _ hu) ih

theorem walk_iter : ∀ (t : ℕ) (v : Fin n), (∀ s < t, R.p^[s] v ≠ z) →
    ∃ W : G.Walk v (R.p^[t] v), W.length = t
  | 0, v, _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | t + 1, v, h => by
    obtain ⟨W, hW⟩ := walk_iter t (R.p v) fun s hs => by
      rw [← Function.iterate_succ_apply]; exact h (s + 1) (by omega)
    refine ⟨SimpleGraph.Walk.cons (R.step v (h 0 (by omega))) (W.copy rfl ?_), ?_⟩
    · rw [Function.iterate_succ_apply]
    · simp [hW]

include R in
/-- **Bridge.** Cutting a rooted tree at `Sk ∋ z` (all vertices of degree `≠ 2` in `Sk`) gives
chains `0, …, m-1` with `π i ≤ i`, lengths `ℓ i ≥ 1` summing to `n - 1`, chain `0` at least as long
as the rank of some vertex of `Sk`, and any graceful chain labelling makes the tree graceful. -/
theorem graceful_of_chains {Sk : Finset (Fin n)} (hz : z ∈ Sk)
    (h2 : ∀ v, v ∉ Sk → G.degree v = 2) :
    ∃ (m : ℕ) (π ℓ : ℕ → ℕ), m = (Sk.erase z).card ∧ (∀ i, π i ≤ i) ∧ (∀ i, 1 ≤ ℓ i) ∧
      ∑ i ∈ Finset.range m, ℓ i = n - 1 ∧
      (0 < m → ∃ x ∈ Sk.erase z, Prune.rank G z x ≤ ℓ 0) ∧
      (∀ c R0, IsChains m π ℓ c R0 (n - 1) → Graceful G) := by
  classical
  set S := Sk.erase z with hS
  set κ : Fin n → ℕ := fun v => v.val + Prune.rank G z v * n with hκ
  have hκinj : Set.InjOn κ ↑S := by
    intro v _ w _ h
    have h1 := congrArg (· % n) h
    simp only [hκ, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt,
      Nat.mod_eq_of_lt w.isLt] at h1
    exact Fin.ext h1
  obtain ⟨s', idx, hs1, hs2, hmono⟩ := enum z S κ hκinj
  have hSz : ∀ v ∈ S, v ≠ z ∧ v ∈ Sk := fun v hv => Finset.mem_erase.1 hv
  -- the first `Sk`-ancestor comes earlier
  have hanc : ∀ v ∈ S, R.p^[upLen R Sk v] v ≠ z →
      idx (R.p^[upLen R Sk v] v) < idx v ∧ R.p^[upLen R Sk v] v ∈ S := by
    intro v hv ha
    have hmem : R.p^[upLen R Sk v] v ∈ S :=
      Finset.mem_erase.2 ⟨ha, (upLen_spec R hz v).2.1⟩
    refine ⟨hmono _ hmem v hv ?_, hmem⟩
    have h1 := (upLen_spec R hz v).1
    have hr := rank_iter_lt R (hSz v hv).1 (upLen R Sk v - 1)
    rw [Nat.sub_add_cancel h1] at hr
    have hlt := (R.p^[upLen R Sk v] v).isLt
    have : (Prune.rank G z (R.p^[upLen R Sk v] v) + 1) * n ≤ Prune.rank G z v * n :=
      Nat.mul_le_mul_right _ hr
    simp only [hκ]
    nlinarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → ℕ, ℓ = fun i => if i < S.card then upLen R Sk (s' i) else 1 :=
    ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π : ℕ → ℕ, π = fun i => if i < S.card then
      (if R.p^[upLen R Sk (s' i)] (s' i) = z then 0 else idx (R.p^[upLen R Sk (s' i)] (s' i)) + 1)
      else 0 := ⟨_, rfl⟩
  have hℓw : ∀ w ∈ S, ℓ (idx w) = upLen R Sk w := fun w hw => by
    rw [hℓ]; beta_reduce; rw [if_pos (hs2 w hw).1, (hs2 w hw).2]
  have hπw : ∀ w ∈ S, π (idx w) = if R.p^[upLen R Sk w] w = z then 0 else
      idx (R.p^[upLen R Sk w] w) + 1 := fun w hw => by
    rw [hπ]; beta_reduce; rw [if_pos (hs2 w hw).1, (hs2 w hw).2]
  refine ⟨S.card, π, ℓ, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hπ]
    beta_reduce
    split_ifs with hi ha
    · omega
    · have := hanc (s' i) (hs1 i hi).1 ha
      rw [(hs1 i hi).2] at this
      omega
    · omega
  · intro i
    rw [hℓ]
    beta_reduce
    split_ifs with hi
    · exact (upLen_spec R hz _).1
    · exact le_refl 1
  · rw [hℓ, Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi), ← sum_upLen R h2 hz]
    exact Finset.sum_nbij' s' idx (fun i hi => (hs1 i (Finset.mem_range.1 hi)).1)
      (fun v hv => Finset.mem_range.2 (hs2 v hv).1)
      (fun i hi => (hs1 i (Finset.mem_range.1 hi)).2) (fun v hv => (hs2 v hv).2) fun _ _ => rfl
  · intro hm
    refine ⟨s' 0, (hs1 0 hm).1, ?_⟩
    rw [hℓ]
    beta_reduce
    rw [if_pos hm]
    have hv := (hs1 0 hm).1
    have ha : R.p^[upLen R Sk (s' 0)] (s' 0) = z := by
      by_contra ha
      have := (hanc _ hv ha).1
      rw [(hs1 0 hm).2] at this
      omega
    obtain ⟨W, hW⟩ := walk_iter R (upLen R Sk (s' 0)) (s' 0) fun t ht h0 => by
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · exact (hSz _ hv).1 h0
      · exact (upLen_spec R hz _).2.2 t htp ht (by rw [h0]; exact hz)
    rw [← hW]
    exact Nat.sInf_le ⟨W.copy rfl ha, by simp⟩
  · intro c R0 hC
    have hco : ∀ v, ∃ w a, v ≠ z → w ∈ S ∧ a < upLen R Sk w ∧ R.p^[a] w = v := by
      intro v
      by_cases hv : v = z
      · exact ⟨z, 0, fun h => absurd hv h⟩
      · obtain ⟨w, hw, hwz, a, ha, hpa⟩ := chain_surj R h2 hz _ v le_rfl hv
        exact ⟨w, a, fun _ => ⟨Finset.mem_erase.2 ⟨hwz, hw⟩, ha, hpa⟩⟩
    choose W A hWA using hco
    obtain ⟨f, hf⟩ : ∃ f : Fin n → ℕ, f = fun v => if v = z then R0 else
        c (idx (W v)) (upLen R Sk (W v) - A v) := ⟨_, rfl⟩
    have hne : ∀ w ∈ S, ∀ a < upLen R Sk w, R.p^[a] w ≠ z := fun w hw a ha h0 => by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · exact (hSz w hw).1 h0
      · exact (upLen_spec R hz w).2.2 a hpos ha (by rw [h0]; exact hz)
    have fval : ∀ w ∈ S, ∀ a < upLen R Sk w, f (R.p^[a] w) = c (idx w) (upLen R Sk w - a) := by
      intro w hw a ha
      have hv := hne w hw a ha
      obtain ⟨h1, h2', h3⟩ := hWA _ hv
      obtain ⟨e1, e2⟩ := chain_inj R h2 hz _ _ _ _ (hSz _ h1).2 (hSz w hw).2 (hSz _ h1).1
        (hSz w hw).1 h2' ha h3
      rw [hf]
      beta_reduce
      rw [if_neg hv, e1, e2]
    have fz : f z = R0 := by rw [hf]; beta_reduce; rw [if_pos rfl]
    have ftop : ∀ w ∈ S, ∀ k < upLen R Sk w,
        f (R.p^[upLen R Sk w - 1 - k] w) = c (idx w) (k + 1) := by
      intro w hw k hk
      rw [fval w hw _ (by omega), show upLen R Sk w - (upLen R Sk w - 1 - k) = k + 1 by omega]
    have fpar : ∀ w ∈ S, ∀ k < upLen R Sk w,
        f (R.p (R.p^[upLen R Sk w - 1 - k] w)) = c (idx w) k := by
      intro w hw k hk
      rw [← Function.iterate_succ_apply' R.p, Nat.succ_eq_add_one,
        show upLen R Sk w - 1 - k + 1 = upLen R Sk w - k by omega]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [Nat.sub_zero, hC.start (idx w) (hs2 w hw).1, skl, hπw w hw]
        by_cases ha : R.p^[upLen R Sk w] w = z
        · rw [if_pos ha, if_pos rfl, ha, fz]
        · have hm := (hanc w hw ha).2
          rw [if_neg ha, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, hℓw _ hm]
          have := fval _ hm 0 (upLen_spec R hz _).1
          simpa using this
      · rw [fval w hw _ (by omega), Nat.sub_sub_self hk.le]
    have hre : ∀ F : ℕ → ℕ → Multiset ℕ,
        ∑ w ∈ S, F (idx w) (upLen R Sk w) = ∑ i ∈ Finset.range S.card, F i (ℓ i) := fun F =>
      Finset.sum_nbij' idx s' (fun v hv => Finset.mem_range.2 (hs2 v hv).1)
        (fun i hi => (hs1 i (Finset.mem_range.1 hi)).1) (fun v hv => (hs2 v hv).2)
        (fun i hi => (hs1 i (Finset.mem_range.1 hi)).2) (fun v hv => by rw [hℓw v hv])
    have hn1 : n - 1 + 1 = n := by have := z.isLt; omega
    have hu : (univ : Finset (Fin n)).val = z ::ₘ (univ.erase z).val := by
      rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val z)]
    refine graceful_of_rooted R f ?_ ?_
    · rw [hu, Multiset.map_cons, chain_multiset R h2 hz,
        Finset.sum_congr rfl fun w hw => Multiset.map_congr rfl fun k hk =>
          ftop w hw k (Multiset.mem_range.1 hk),
        hre fun i L => (Multiset.range L).map fun k => c i (k + 1), fz, ← Multiset.singleton_add]
      have hl := hC.labels
      rw [hn1] at hl
      exact hl
    · rw [chain_multiset R h2 hz,
        Finset.sum_congr rfl fun w hw => Multiset.map_congr rfl fun k hk => by
          rw [ftop w hw k (Multiset.mem_range.1 hk), fpar w hw k (Multiset.mem_range.1 hk)],
        hre fun i L => (Multiset.range L).map fun k => len s(c i (k + 1), c i k)]
      have hl := hC.lengths
      rw [hn1] at hl
      rw [← hl, map_fsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [pathE, Multiset.map_map, Nat.add_sub_cancel, Function.comp_def]
      exact Multiset.map_congr rfl fun k _ => by rw [Sym2.eq_swap]

end Graceful

section Far

variable (R : Prune.Rooted G z) {Sk : Finset (Fin n)}

/-- Neighbours of an interior chain vertex: the next one up and the next one down. -/
theorem chain_nbr (h2 : ∀ v, v ∉ Sk → G.degree v = 2) (hz : z ∈ Sk) {w : Fin n}
    (hwz : w ≠ z) {t : ℕ} (h1 : 1 ≤ t) (ht : t < upLen R Sk w) {y : Fin n}
    (hadj : G.Adj (R.p^[t] w) y) : y = R.p^[t + 1] w ∨ y = R.p^[t - 1] w := by
  have hu : R.p^[t] w ∉ Sk := (upLen_spec R hz w).2.2 t h1 ht
  have huz : R.p^[t] w ≠ z := fun h => hu (by rw [h]; exact hz)
  rcases R.all hadj with h | h
  · left; rw [← h, Function.iterate_succ_apply']
  · right
    have hc : R.p (R.p^[t - 1] w) = R.p^[t] w := by
      rw [← Function.iterate_succ_apply' R.p, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
    have hcz : R.p^[t - 1] w ≠ z := by
      intro h0
      rcases Nat.eq_zero_or_pos (t - 1) with h' | h'
      · rw [h', Function.iterate_zero, id] at h0; exact hwz h0
      · exact (upLen_spec R hz w).2.2 (t - 1) h' (by omega) (by rw [h0]; exact hz)
    have hyz : y ≠ z := fun h0 => by rw [h0, R.top] at h; exact huz h.symm
    exact unique_child R h2 hz hu h hc hyz hcz

/-- A walk from the interior vertex `p^t w` of the chain of `w` to a vertex outside the interior
has length at least `min t (L - t)`. -/
theorem walk_bound (h2 : ∀ v, v ∉ Sk → G.degree v = 2) (hz : z ∈ Sk) {w : Fin n}
    (hwz : w ≠ z) : ∀ {u x : Fin n} (W : G.Walk u x),
      (∀ t', 1 ≤ t' → t' < upLen R Sk w → R.p^[t'] w ≠ x) →
      ∀ t, 1 ≤ t → t < upLen R Sk w → u = R.p^[t] w → min t (upLen R Sk w - t) ≤ W.length := by
  intro u x W
  induction W with
  | nil => intro hx t h1 ht hu; exact absurd hu.symm (hx t h1 ht)
  | cons hadj W ih =>
    intro hx t h1 ht hu
    subst hu
    rw [SimpleGraph.Walk.length_cons]
    rcases chain_nbr R h2 hz hwz h1 ht hadj with hv | hv
    · by_cases ht1 : t + 1 < upLen R Sk w
      · have := ih hx (t + 1) (by omega) ht1 hv; omega
      · omega
    · by_cases ht0 : 1 ≤ t - 1
      · have := ih hx (t - 1) ht0 (by omega) hv; omega
      · omega

/-- **Far root.** The midpoint `z'` of the chain of `w` is at distance at least `L / 2` from every
vertex of `Sk`. -/
theorem far_root (ht : G.IsTree) (h2 : ∀ v, v ∉ Sk → G.degree v = 2) (hz : z ∈ Sk) {w : Fin n}
    (hwz : w ≠ z) (hL : 2 ≤ upLen R Sk w) :
    R.p^[upLen R Sk w / 2] w ∉ Sk ∧
      ∀ x ∈ Sk, upLen R Sk w / 2 ≤ Prune.rank G (R.p^[upLen R Sk w / 2] w) x := by
  refine ⟨(upLen_spec R hz w).2.2 _ (by omega) (by omega), fun x hx => ?_⟩
  have hne : (Set.range (SimpleGraph.Walk.length :
      G.Walk x (R.p^[upLen R Sk w / 2] w) → ℕ)).Nonempty := by
    obtain ⟨W⟩ := ht.1 x (R.p^[upLen R Sk w / 2] w)
    exact ⟨_, W, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨W, rfl⟩
  have := walk_bound R h2 hz hwz W.reverse
    (fun t' h1 h2' h => (upLen_spec R hz w).2.2 t' h1 h2' (by rw [h]; exact hx)) (upLen R Sk w / 2)
    (by omega) (by omega) rfl
  rw [SimpleGraph.Walk.length_reverse] at this
  omega

end Far

end LargeTrees.BoundedSkeleton
