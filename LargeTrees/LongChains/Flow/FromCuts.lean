import LargeTrees.LongChains.Flow.CutCondition
import LargeTrees.LongChains.Ports.Units

/-!
# Classes 3/4: the flow property from cuts (Younso, `automatic_midpoint_ports.tex` §1, `long_region_absorption.tex` §4)

`Routes.of_cut`: if across every set of groups the ordinary boundaries have enough capacity for the demand (of the set or of its complement), and two disjoint sets of
boundaries connect all groups, then `Routes` holds.
-/

namespace LargeTrees.LongChains
open Finset

open Classical in
/-- Ordinary boundaries: `j` stands for the boundary between the depths `j-1` and `j`. -/
noncomputable def bdry (H : ℕ) {ι : Type} (u : ℕ → ι) (sh : ι → Prop) : Finset ℕ := (range H).filter fun j => 0 < j ∧ ¬ sh (u (j-1)) ∧ ¬ sh (u j)

/-- Boundary `j` leaves the set `T` of units. -/
def Cross {ι : Type} (u : ℕ → ι) (T : Finset ι) (j : ℕ) : Prop := (u (j-1) ∈ T ∧ u j ∉ T) ∨ (u (j-1) ∉ T ∧ u j ∈ T)

/-- `B` connects all groups. -/
def Joins {ι : Type} (u : ℕ → ι) (sh : ι → Prop) (B : Finset ℕ) : Prop :=
  ∀ T : Finset ι, (∀ i ∈ T, ¬ sh i) → T.Nonempty → (∃ i, ¬ sh i ∧ i ∉ T) → ∃ j ∈ B, Cross u T j

open Classical in
/-- Demand of a unit: its size minus the basic sizes of its packets. -/
noncomputable def dem (H : ℕ) (W e b : ℤ) {ι : Type} (u : ℕ → ι) (S : ι → ℤ) (sh : ι → Prop) (d : ι → ℤ) (i : ι) : ℤ :=
  S i - ∑ x ∈ (range H).filter (u · = i), base H W e b (fun j => sh (u j)) (fun j => d (u j)) x

open Classical in
/-- **Flows from cuts.** It is enough to bound the demand of `T` or of the other groups (the whole set of groups has no boundary to cross). -/
theorem Routes.of_cut {H : ℕ} {W e b : ℤ} {ι : Type} [Fintype ι] {u : ℕ → ι} {S : ι → ℤ} {sh : ι → Prop} {d : ι → ℤ} {cap : ℕ} (hM : 0 ≤ 4*(e+12+2*b)+8)
    (hcap : 100*((cap:ℤ) + 8*(4*(e+12+2*b)+8)) ≤ W) {B₁ B₂ : Finset ℕ} (h1 : B₁ ⊆ bdry H u sh) (h2 : B₂ ⊆ bdry H u sh) (hd : Disjoint B₁ B₂) (c1 : Joins u sh B₁) (c2 : Joins u sh B₂)
    (hcut : ∀ T : Finset ι, (∀ i ∈ T, ¬ sh i) →
      ∑ i ∈ T, (dem H W e b u S sh d i + 8*(((range H).filter (u · = i)).card : ℤ)) ≤ 2*cap*((bdry H u sh).filter (Cross u T)).card ∨
      ∑ i ∈ univ.filter (fun i => ¬ sh i ∧ i ∉ T), (-dem H W e b u S sh d i + 8*(((range H).filter (u · = i)).card : ℤ)) ≤ 2*cap*((bdry H u sh).filter (Cross u T)).card) :
    Routes H W e b u S sh d := by
  intro h hs h0 hh
  let V := {i : ι // ¬ sh i}
  let E := {j : ℕ // j ∈ bdry H u sh}
  have hb : ∀ {j}, j ∈ bdry H u sh → j < H ∧ 0 < j ∧ ¬ sh (u (j-1)) ∧ ¬ sh (u j) := fun hj => by
    have := mem_filter.1 hj; exact ⟨mem_range.1 this.1, this.2⟩
  let src : E → V := fun j => ⟨u (j.1-1), (hb j.2).2.2.1⟩
  let tgt : E → V := fun j => ⟨u j.1, (hb j.2).2.2.2⟩
  let hV : V → ℤ := fun i => h i.1
  -- sums over groups
  have hsumV (F : ι → ℤ) (hF : ∀ i, sh i → F i = 0) : ∑ i : V, F i.1 = ∑ i, F i := by
    rw [← sum_filter_of_ne (p := fun i => ¬ sh i) fun i _ hi h' => hi (hF i h')]
    exact (sum_subtype _ (fun i => by simp) F).symm
  have h0' : ∑ v, hV v = 0 := (hsumV h hs).trans h0
  have hcut' : ∀ T : Finset V, ∑ v ∈ T, hV v ≤ cap * ((univ.filter fun j : E => (src j ∈ T ∧ tgt j ∉ T) ∨ (src j ∉ T ∧ tgt j ∈ T)).card : ℤ) := fun T => by
    let T' : Finset ι := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hT : ∀ i ∈ T', ¬ sh i := fun i hi => by obtain ⟨v, -, rfl⟩ := mem_map.1 hi; exact v.2
    have hmem : ∀ v : V, v.1 ∈ T' ↔ v ∈ T := fun v => mem_map' ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : (univ.filter fun j : E => (src j ∈ T ∧ tgt j ∉ T) ∨ (src j ∉ T ∧ tgt j ∈ T)).card = ((bdry H u sh).filter (Cross u T')).card := by
      rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩]
      congr 1
      ext j
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.2, by rw [← hmem, ← hmem] at hj; exact hj⟩
      · rintro ⟨hj, hc⟩
        exact ⟨⟨j, hj⟩, by rw [← hmem, ← hmem]; exact hc, rfl⟩
    have h4 : ∑ v ∈ T, hV v = ∑ i ∈ T', h i := (sum_map T ⟨Subtype.val, Subtype.val_injective⟩ h).symm
    rw [h4, hcard]
    rcases hcut T' hT with h3 | h3
    · have h5 : 2*∑ i ∈ T', h i ≤ ∑ i ∈ T', (dem H W e b u S sh d i + 8*(((range H).filter (u · = i)).card : ℤ)) := by
        rw [mul_sum]
        exact sum_le_sum fun i hi => by have := (abs_le.1 (hh i (hT i hi))).2; unfold dem; linarith only [this]
      linarith only [h3, h5]
    · have h6 : ∑ i ∈ T', h i + ∑ i ∈ univ.filter (fun i => ¬ sh i ∧ i ∉ T'), h i = 0 := by
        rw [← h0, ← sum_filter_add_sum_filter_not univ (· ∈ T') h, filter_mem_eq_inter, univ_inter]
        congr 1
        refine sum_subset (fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.2⟩) fun i hi hi' => hs i (Classical.byContradiction fun h7 => hi' (mem_filter.2 ⟨mem_univ _, h7, (mem_filter.1 hi).2⟩))
      have h5 : 2*∑ i ∈ univ.filter (fun i => ¬ sh i ∧ i ∉ T'), -h i ≤ ∑ i ∈ univ.filter (fun i => ¬ sh i ∧ i ∉ T'), (-dem H W e b u S sh d i + 8*(((range H).filter (u · = i)).card : ℤ)) := by
        rw [mul_sum]
        exact sum_le_sum fun i hi => by have := (abs_le.1 (hh i (mem_filter.1 hi).2.1)).1; unfold dem; linarith only [this]
      rw [sum_neg_distrib] at h5
      linarith only [h3, h5, h6]
  obtain ⟨f, f1, f2⟩ := flow_of_cut_both src tgt cap hV h0' hcut'
  let pre : Finset ℕ → Finset E := fun B => univ.filter fun j => j.1 ∈ B
  have hconn : ∀ B ⊆ bdry H u sh, Joins u sh B → Conn src tgt (pre B) := fun B hB hj T hT hT' => by
    let T' : Finset ι := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hmem : ∀ v : V, v.1 ∈ T' ↔ v ∈ T := fun v => mem_map' ⟨Subtype.val, Subtype.val_injective⟩
    obtain ⟨w, hw⟩ := hT'
    obtain ⟨j, hj, hc⟩ := hj T' (fun i hi => by obtain ⟨v, -, rfl⟩ := mem_map.1 hi; exact v.2) (hT.map) ⟨w.1, w.2, by rw [hmem]; exact mem_compl.1 hw⟩
    exact ⟨⟨j, hB hj⟩, mem_filter.2 ⟨mem_univ _, hj⟩, by rw [← hmem, ← hmem]; exact hc⟩
  obtain ⟨f', g1, g2⟩ := flow_fix (T₁ := pre B₁) (T₂ := pre B₂) (disjoint_left.2 fun j hj hj' => disjoint_left.1 hd (mem_filter.1 hj).2 (mem_filter.1 hj').2)
    (hconn B₁ h1 c1) (hconn B₂ h2 c2) f (K := cap + 8*(4*(e+12+2*b)+8)) hM (fun j => by rw [add_sub_cancel_right]; exact f1 j)
  let φ : ℕ → ℤ := fun j => if hj : j ∈ bdry H u sh then f' ⟨j, hj⟩ else 0
  have hφ : ∀ j : E, φ j.1 = f' j := fun j => dif_pos j.2
  refine ⟨φ, fun j hj a1 a2 => ?_, fun j hj => dif_neg fun hj' => hj ⟨(hb hj').2.1, (hb hj').1, (hb hj').2.2⟩, fun i hi => ?_⟩
  · have hm : j + 1 ∈ bdry H u sh := mem_filter.2 ⟨mem_range.2 hj, by omega, by rwa [Nat.add_sub_cancel], a2⟩
    have := g2 ⟨j+1, hm⟩
    rw [← hφ] at this
    exact ⟨this.1, by linarith only [this.2, hcap]⟩
  · have k1 := (g1 ⟨i, hi⟩).trans (f2 ⟨i, hi⟩)
    rw [show hV ⟨i, hi⟩ = h i from rfl] at k1
    rw [← k1, sum_sub_distrib, inflow]
    congr 1
    · -- incoming
      symm
      refine (sum_congr rfl fun j _ => (hφ j).symm).trans ((sum_map _ ⟨Subtype.val, Subtype.val_injective⟩ φ).symm.trans (sum_subset (fun x hx => ?_) fun x hx hx' => ?_))
      · obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
        exact mem_filter.2 ⟨mem_range.2 (hb j.2).1, congrArg Subtype.val (mem_filter.1 hj).2⟩
      · refine dif_neg fun hm => hx' (mem_map.2 ⟨⟨x, hm⟩, mem_filter.2 ⟨mem_univ _, Subtype.ext (mem_filter.1 hx).2⟩, rfl⟩)
    · -- outgoing
      symm
      refine (sum_congr rfl fun j _ => (hφ j).symm).trans ((sum_map _ ⟨Subtype.val, Subtype.val_injective⟩ φ).symm.trans ?_)
      refine Eq.trans ?_ (sum_map ((range H).filter (u · = i)) ⟨Nat.succ, Nat.succ_injective⟩ φ)
      refine sum_subset (fun x hx => ?_) fun x hx hx' => ?_
      · obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
        have k2 := hb j.2
        exact mem_map.2 ⟨j.1 - 1, mem_filter.2 ⟨mem_range.2 (by omega), congrArg Subtype.val (mem_filter.1 hj).2⟩, Nat.succ_pred_eq_of_pos k2.2.1⟩
      · obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
        exact dif_neg fun hm => hx' (mem_map.2 ⟨⟨_, hm⟩, mem_filter.2 ⟨mem_univ _, Subtype.ext (by show u (y.succ - 1) = i; rw [Nat.succ_sub_one]; exact (mem_filter.1 hy).2)⟩, rfl⟩)

end LargeTrees.LongChains
