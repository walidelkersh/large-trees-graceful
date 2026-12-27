import LargeTrees.BoundedSkeleton.RootedTrees
import LargeTrees.LongChains.Deficits.TailTip

/-!
# Classes 3/4: cores of the start (Younso, `bounded_degree_arbitrary_chains.tex` §§2–3)

`pieces_of_rooted`: root the tree at `x`. A set closed under parents in which every unmarked vertex has exactly one child splits into paths
going up from the marked vertices, one mark each. This covers the star at `x`, a path with a star at `x`, and the approach with `2k` arms.
`cf_free`, `cf_root`: the coefficients of the tip identity for such a set.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset SimpleGraph RandomTree
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n} (R : Prune.Rooted G x)

theorem mem_inner_rooted {C : Finset (Fin n)} {e : Sym2 (Fin n)} : e ∈ inner G C ↔ ∃ u ∈ C, u ≠ x ∧ R.p u ∈ C ∧ e = s(u, R.p u) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [mem_inner]
    constructor
    · rintro ⟨ha, hb, h⟩
      rcases R.all h with h1 | h1
      · exact ⟨a, ha, fun h2 => h.ne (by rw [← h1, h2, R.top]), by rwa [h1], by rw [h1]⟩
      · exact ⟨b, hb, fun h2 => h.ne (by rw [← h1, h2, R.top]), by rwa [h1], by rw [h1, Sym2.eq_swap]⟩
    · rintro ⟨u, hu, hux, hp, he⟩
      have h := R.step u hux
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu, hp, h⟩
      · exact ⟨hp, hu, h.symm⟩

theorem edge_inj : Set.InjOn (fun i => s(i, R.p i)) {i | i ≠ x} := fun i hi j hj h => rooted_inj R (by simpa using hi) (by simpa using hj) h

/-- Edges inside a parent-closed set. -/
theorem inner_closed {C : Finset (Fin n)} (hC : ∀ v ∈ C, v ≠ x → R.p v ∈ C) : (inner G C).val = (C.erase x).val.map fun u => s(u, R.p u) := by
  have h : inner G C = (C.erase x).image fun u => s(u, R.p u) := by
    ext e; rw [mem_inner_rooted R, mem_image]
    exact ⟨fun ⟨u, h1, h2, _, h4⟩ => ⟨u, mem_erase.2 ⟨h2, h1⟩, h4.symm⟩, fun ⟨u, h1, h2⟩ => ⟨u, (mem_erase.1 h1).2, (mem_erase.1 h1).1, hC u (mem_erase.1 h1).2 (mem_erase.1 h1).1, h2.symm⟩⟩
  rw [h, image_val_of_injOn fun i hi j hj hij => edge_inj R (mem_erase.1 (mem_coe.1 hi)).1 (mem_erase.1 (mem_coe.1 hj)).1 hij]

theorem iter_inj {v : Fin n} {j : ℕ} (h : ∀ i < j, R.p^[i] v ≠ x) : ∀ a ≤ j, ∀ b ≤ j, R.p^[a] v = R.p^[b] v → a = b := by
  have key : ∀ a b, a < b → b ≤ j → R.p^[a] v ≠ R.p^[b] v := fun a b hab hb he => by
    have h1 := rank_iter_lt R (h a (by omega)) (b-a-1)
    rw [← Function.iterate_add_apply, show b-a-1+1+a = b by omega, ← he] at h1; omega
  intro a ha b hb he
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd he (key a b h1 hb)
  · exact h1
  · exact absurd he.symm (key b a h1 ha)

variable {Mk : Set (Fin n)}

/-- **Cores split into singly marked paths.** -/
theorem pieces_of_rooted (hxM : x ∈ Mk) : ∀ (c : ℕ) (C : Finset (Fin n)), x ∈ C → (∀ v ∈ C, v ≠ x → R.p v ∈ C) →
    (∀ v ∈ C, v ∉ Mk → ∃ u ∈ C, u ≠ x ∧ R.p u = v ∧ ∀ u' ∈ C, u' ≠ x → R.p u' = v → u' = u) → (C.filter (· ∈ Mk)).card = c + 1 → Pieces G Mk c C x := by
  intro c
  induction c with
  | zero =>
    intro C hx hcl hch hc
    obtain ⟨v, hv, hmax⟩ := exists_max_image C (Prune.rank G x) ⟨x, hx⟩
    have hvM : v ∈ Mk := Classical.byContradiction fun h => by
      obtain ⟨u, hu, hux, hp, -⟩ := hch v hv h
      have h1 := R.decrease u hux; have h2 := hmax u hu; rw [hp] at h1; omega
    have hvx : v = x := card_le_one.1 hc.le v (mem_filter.2 ⟨hv, hvM⟩) x (mem_filter.2 ⟨hx, hxM⟩)
    have hC : C = {x} := eq_singleton_iff_unique_mem.2 ⟨hx, fun u hu => Classical.byContradiction fun h => by
      have h1 := R.decrease u h; have h2 := hmax u hu; rw [hvx, BoundedSkeleton.rank_root] at h2; omega⟩
    refine .one (m := 1) (v := fun _ => x) le_rfl (fun a ha b hb _ => by have := mem_range.1 (mem_coe.1 ha); have := mem_range.1 (mem_coe.1 hb); omega) (by rw [hC]; rfl) ?_ hx fun a ha b hb _ _ => by
      rw [hC] at ha hb; rw [mem_singleton.1 ha, mem_singleton.1 hb]
    rw [inner_closed R hcl, hC]; simp
  | succ c ih =>
    intro C hx hcl hch hc
    obtain ⟨v, hv, hmax⟩ := exists_max_image C (Prune.rank G x) ⟨x, hx⟩
    have hnoch : ∀ u ∈ C, u ≠ x → R.p u ≠ v := fun u hu hux hp => by have h1 := R.decrease u hux; have h2 := hmax u hu; rw [hp] at h1; omega
    have hvM : v ∈ Mk := Classical.byContradiction fun h => by obtain ⟨u, hu, hux, hp, -⟩ := hch v hv h; exact hnoch u hu hux hp
    have hvx : v ≠ x := fun h => by
      have : C.filter (· ∈ Mk) ⊆ {x} := fun u hu => mem_singleton.2 (Classical.byContradiction fun h1 => by
        have h2 := R.decrease u h1; have h3 := hmax u (mem_filter.1 hu).1; rw [h, BoundedSkeleton.rank_root] at h3; omega)
      have := card_le_card this; rw [card_singleton] at this; omega
    have hex : ∃ i, 1 ≤ i ∧ R.p^[i] v ∈ Mk := ⟨Prune.rank G x v + 1, by omega, by rw [iter_top R _ v le_rfl _ (by omega)]; exact hxM⟩
    obtain ⟨j, hj⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
    obtain ⟨j1, jM⟩ : 1 ≤ j ∧ R.p^[j] v ∈ Mk := hj ▸ Nat.find_spec hex
    have hun : ∀ i, 1 ≤ i → i < j → R.p^[i] v ∉ Mk := fun i h1 h2 h3 => Nat.find_min hex (hj ▸ h2) ⟨h1, h3⟩
    have hnx : ∀ i < j, R.p^[i] v ≠ x := fun i hi h => by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact hvx h
      · exact hun i h0 hi (by rw [h]; exact hxM)
    have hinj := iter_inj R hnx
    have hiC : ∀ i, R.p^[i] v ∈ C := fun i => by
      induction i with
      | zero => exact hv
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        by_cases h : R.p^[i] v = x
        · rw [h, R.top]; exact hx
        · exact hcl _ ih h
    obtain ⟨P, hP⟩ : ∃ P, P = (range j).image fun i => R.p^[i] v := ⟨_, rfl⟩
    have hmP : ∀ u, u ∈ P ↔ ∃ i < j, R.p^[i] v = u := fun u => by simp [hP]
    have hPC : P ⊆ C := fun u hu => by obtain ⟨i, _, rfl⟩ := (hmP u).1 hu; exact hiC i
    have hPM : ∀ u ∈ P, u ∈ Mk → u = v := fun u hu hm => by
      obtain ⟨i, hi, rfl⟩ := (hmP u).1 hu
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rfl
      · exact absurd hm (hun i h0 hi)
    have hxP : x ∉ P := fun h => by obtain ⟨i, hi, h1⟩ := (hmP x).1 h; exact hnx i hi h1
    have hjP : R.p^[j] v ∉ P := fun h => by obtain ⟨i, hi, h1⟩ := (hmP _).1 h; have := hinj i hi.le j le_rfl h1; omega
    have hcl' : ∀ w ∈ C \ P, w ≠ x → R.p w ∈ C \ P := fun w hw hwx => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
      refine mem_sdiff.2 ⟨hcl w h1 hwx, fun h => ?_⟩
      obtain ⟨i, hi, h3⟩ := (hmP _).1 h
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact hnoch w h1 hwx h3.symm
      · obtain ⟨u, -, -, -, h4⟩ := hch _ (hiC i) (hun i h0 hi)
        have h5 := h4 w h1 hwx h3.symm
        have h6 := h4 (R.p^[i-1] v) (hiC _) (hnx _ (by omega)) (by rw [← Function.iterate_succ_apply' R.p, Nat.succ_eq_add_one, show i-1+1 = i by omega])
        exact h2 ((hmP w).2 ⟨i-1, by omega, h6.trans h5.symm⟩)
    have hF := ih (C \ P) (mem_sdiff.2 ⟨hx, hxP⟩) hcl' (fun w hw hm => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
      obtain ⟨u, g1, g2, g3, g4⟩ := hch w h1 hm
      refine ⟨u, mem_sdiff.2 ⟨g1, fun h => ?_⟩, g2, g3, fun u' hu' => g4 u' (mem_sdiff.1 hu').1⟩
      obtain ⟨i, hi, rfl⟩ := (hmP u).1 h
      rw [← Function.iterate_succ_apply' R.p] at g3
      rcases Nat.lt_or_ge (i+1) j with h3 | h3
      · exact h2 ((hmP w).2 ⟨i+1, h3, g3⟩)
      · exact hm (by rw [← g3, show Nat.succ i = j by omega]; exact jM)) (by
      have h1 : (C \ P).filter (· ∈ Mk) = (C.filter (· ∈ Mk)).erase v := by
        ext u; simp only [mem_filter, mem_sdiff, mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun h => h2 ((hmP u).2 ⟨0, j1, h.symm⟩), h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h2, fun h => h1 (hPM u h h3)⟩, h3⟩⟩
      rw [h1, card_erase_of_mem (mem_filter.2 ⟨hv, hvM⟩), hc]; rfl)
    have hPv : P.val = (Multiset.range j).map fun i => R.p^[i] v := by
      rw [hP, image_val_of_injOn fun a ha b hb h => hinj a (mem_range.1 (mem_coe.1 ha)).le b (mem_range.1 (mem_coe.1 hb)).le h]; rfl
    have hPin : (inner G P).val = (Multiset.range (j-1)).map fun i => s(R.p^[i] v, R.p^[i+1] v) := by
      have h1 : inner G P = (range (j-1)).image fun i => s(R.p^[i] v, R.p^[i+1] v) := by
        ext e; rw [mem_inner_rooted R, mem_image]
        constructor
        · rintro ⟨u, h1, h2, h3, h4⟩
          obtain ⟨i, hi, rfl⟩ := (hmP u).1 h1
          rw [← Function.iterate_succ_apply' R.p] at h3 h4
          refine ⟨i, mem_range.2 (Classical.byContradiction fun h => ?_), h4.symm⟩
          rw [show Nat.succ i = j by omega] at h3; exact hjP h3
        · rintro ⟨i, hi, rfl⟩
          have hi := mem_range.1 hi
          exact ⟨_, (hmP _).2 ⟨i, by omega, rfl⟩, hnx i (by omega), (hmP _).2 ⟨i+1, by omega, Function.iterate_succ_apply' _ _ _⟩, by rw [Function.iterate_succ_apply']⟩
      rw [h1, image_val_of_injOn fun a ha b hb h => ?_]; · rfl
      have ha := mem_range.1 (mem_coe.1 ha); have hb := mem_range.1 (mem_coe.1 hb)
      have h : s(R.p^[a] v, R.p^[a+1] v) = s(R.p^[b] v, R.p^[b+1] v) := h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact hinj a (by omega) b (by omega) (edge_inj R (hnx a (by omega)) (hnx b (by omega)) h)
    have hB : Pieces G Mk 0 P (R.p^[j-1] v) := .one j1 (fun a ha b hb h => hinj a (mem_range.1 (mem_coe.1 ha)).le b (mem_range.1 (mem_coe.1 hb)).le h) (by ext u; simp [hP]) hPin ((hmP _).2 ⟨j-1, by omega, rfl⟩)
      fun a ha b hb hm hm' => by rw [hPM a ha hm, hPM b hb hm']
    have hdis : Disjoint (C \ P) P := sdiff_disjoint
    have hU : (C \ P).disjUnion P hdis = C := by rw [disjUnion_eq_union]; exact sdiff_union_of_subset hPC
    have hcut : (inner G ((C \ P).disjUnion P hdis)).val = s(R.p^[j] v, R.p^[j-1] v) ::ₘ ((inner G (C \ P)).val + (inner G P).val) := by
      rw [hU, inner_closed R hcl, inner_closed R hcl', hPin]
      have h1 : C.erase x = ((C \ P).erase x).disjUnion P (disjoint_of_subset_left (erase_subset _ _) hdis) := by
        ext u; simp only [mem_erase, mem_disjUnion, mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩; by_cases h : u ∈ P
          · exact .inr h
          · exact .inl ⟨h1, h2, h⟩
        · rintro (⟨h1, h2, -⟩ | h)
          · exact ⟨h1, h2⟩
          · exact ⟨fun h1 => hxP (h1 ▸ h), hPC h⟩
      rw [h1]
      show Multiset.map _ (((C \ P).erase x).val + P.val) = _
      rw [Multiset.map_add, hPv, Multiset.map_map]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
      rw [Nat.add_sub_cancel, Multiset.range_succ, Multiset.map_cons, Multiset.add_cons]
      congr 1
      · show s(R.p^[i] v, R.p (R.p^[i] v)) = _; rw [← Function.iterate_succ_apply' R.p, Sym2.eq_swap]
      · congr 1; exact Multiset.map_congr rfl fun k _ => by show s(R.p^[k] v, R.p (R.p^[k] v)) = _; rw [← Function.iterate_succ_apply' R.p]
    have := Pieces.join hF hB (u := R.p^[j] v) (mem_sdiff.2 ⟨hiC j, hjP⟩) hdis hcut
    rw [hU] at this; exact this

/-! ### Coefficients of the tip identity -/

theorem inner_at {C : Finset (Fin n)} (hC : ∀ v ∈ C, v ≠ x → R.p v ∈ C) (v : Fin n) :
    ((inner G C).filter (v ∈ ·)).card = ((C.erase x).filter fun u => R.p u = v).card + if v ∈ C ∧ v ≠ x then 1 else 0 := by
  have h1 : (inner G C).filter (v ∈ ·) = ((C.erase x).filter fun u => R.p u = v ∨ u = v).image fun u => s(u, R.p u) := by
    ext e; simp only [mem_filter, mem_image, mem_inner_rooted R, mem_erase]
    constructor
    · rintro ⟨⟨u, h1, h2, h3, rfl⟩, h⟩
      exact ⟨u, ⟨⟨h2, h1⟩, by rcases Sym2.mem_iff.1 h with h | h; exacts [.inr h.symm, .inl h.symm]⟩, rfl⟩
    · rintro ⟨u, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨⟨u, h2, h1, hC u h2 h1, rfl⟩, Sym2.mem_iff.2 (by rcases h3 with h | h; exacts [.inr h.symm, .inl h.symm])⟩
  rw [h1, card_image_of_injOn fun i hi j hj h => edge_inj R (mem_erase.1 (mem_filter.1 (mem_coe.1 hi)).1).1 (mem_erase.1 (mem_filter.1 (mem_coe.1 hj)).1).1 h, filter_or, card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [filter_eq' (C.erase x) v, if_pos (mem_erase.2 ⟨h.2, h.1⟩), card_singleton]
    · rw [filter_eq' (C.erase x) v, if_neg fun h2 => h ⟨(mem_erase.1 h2).2, (mem_erase.1 h2).1⟩, card_empty]
  · refine disjoint_left.2 fun u hu hu' => ?_
    obtain ⟨h2, h3⟩ := mem_filter.1 hu; obtain ⟨-, h4⟩ := mem_filter.1 hu'
    exact BoundedSkeleton.p_ne R u (mem_erase.1 h2).1 (h3.trans h4.symm)

theorem cf_at {C : Finset (Fin n)} (hC : ∀ v ∈ C, v ≠ x → R.p v ∈ C) (v : Fin n) :
    cf G C x v = ((((C.erase x).filter fun u => R.p u = v).card + if v ∈ C ∧ v ≠ x then 1 else 0 : ℕ) : ℤ) + (if v = x then 1 else 0) - 2 := by
  rw [← inner_at R hC v, cf]; congr!

theorem cf_free {C : Finset (Fin n)} (hC : ∀ v ∈ C, v ≠ x → R.p v ∈ C) {v : Fin n} (hv : v ∈ C) (hvx : v ≠ x) (h : ∃ u ∈ C, u ≠ x ∧ R.p u = v ∧ ∀ u' ∈ C, u' ≠ x → R.p u' = v → u' = u) : cf G C x v = 0 := by
  obtain ⟨u, h1, h2, h3, h4⟩ := h
  have h5 : (C.erase x).filter (fun u => R.p u = v) = {u} := eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_erase.2 ⟨h2, h1⟩, h3⟩, fun u' hu' => by
    obtain ⟨g1, g2⟩ := mem_filter.1 hu'; exact h4 u' (mem_erase.1 g1).2 (mem_erase.1 g1).1 g2⟩
  rw [cf_at R hC, h5, card_singleton, if_pos ⟨hv, hvx⟩, if_neg hvx]; rfl

theorem cf_root {C : Finset (Fin n)} (hC : ∀ v ∈ C, v ≠ x → R.p v ∈ C) : cf G C x x = ((C.erase x).filter fun u => R.p u = x).card - 1 := by
  rw [cf_at R hC, if_neg (fun h => h.2 rfl), if_pos rfl]; push_cast; ring

end LargeTrees.LongChains
