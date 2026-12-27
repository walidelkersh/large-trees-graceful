import LargeTrees.LongChains.Class3.TreeSetup
import LargeTrees.LongChains.Tree.CutComponents

/-!
# Class 4: small facts on units and branches

Six independent lemmas for the assembly of a tree.
1. `light_branches`: under the vertex `x` of the start, `B` whole branches with few units.
2. `unit_leaf_below`: a leaf below a unit that has a child.
3. `forest_par`: a parity along the forest of units.
4. `USplit.kids_ge`: a unit with one vertex `v` has at least `deg v - 1` children.
5. `USplit.kidsA_ge`: units attached to a vertex `x` of the start.
6. `deg_in_start`: neighbours of a start vertex inside the start.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open scoped Classical

section forest
variable {ι : Type} [Fintype ι] {par : ι → Option ι} {rk : ι → ℕ} (hr : ∀ i j, par i = some j → rk j < rk i)
include hr

/-- **`B` light branches.** `att`: roots under `x`, `bad`: roots that may not be used. `res` is a union of `B` whole branches; it has at most `B/(D-B)` of all units if there are `D` roots to choose from.
Idea: `top_ex par rk hr ∅` (`LongChains/Tree/CutComponents.lean`) or induction on `rk` gives the root `t i` of `i`; the branch of `a` is `{i | t i = a}`. Take the `B` roots with the smallest branches; every other root has a branch at least as large as each of these. -/
theorem light_branches {att : ι → Prop} (ha : ∀ i, att i → par i = none) (bad : Finset ι) {B : ℕ} (hB : B ≤ (univ.filter fun i => att i ∧ i ∉ bad).card) :
    ∃ res : Finset ι, (∀ i j, par i = some j → (i ∈ res ↔ j ∈ res)) ∧ (∀ i ∈ res, par i = none → att i ∧ i ∉ bad) ∧ B ≤ (res.filter att).card ∧
      res.card * ((univ.filter fun i => att i ∧ i ∉ bad).card - B) ≤ B * Fintype.card ι := by
  obtain ⟨tp, htp1, htp2⟩ := top_ex par rk hr ∅
  have hroot : ∀ i, par i = none → tp i = i := fun i hi => htp1 i fun j hj => by rw [hi] at hj; cases hj
  have hstep : ∀ i j, par i = some j → tp i = tp j := fun i j hj => htp2 i j hj (not_mem_empty j)
  let R₀ : Finset ι := univ.filter fun i => att i ∧ i ∉ bad
  let sz : ι → ℕ := fun a => (univ.filter fun i => tp i = a).card
  have hne : (R₀.powersetCard B).Nonempty := by
    obtain ⟨T, hT⟩ := exists_subset_card_eq hB
    exact ⟨T, mem_powersetCard.2 hT⟩
  obtain ⟨S, hSmem, hSmin⟩ := exists_min_image (R₀.powersetCard B) (fun T => ∑ a ∈ T, sz a) hne
  obtain ⟨hSR, hScard⟩ := mem_powersetCard.1 hSmem
  let res : Finset ι := univ.filter fun i => tp i ∈ S
  have hcard_eq : ∀ T : Finset ι, (univ.filter fun i => tp i ∈ T).card = ∑ a ∈ T, sz a := fun T => by
    have heq : (univ.filter fun i => tp i ∈ T) = T.biUnion fun a => univ.filter fun i => tp i = a := by
      ext i; simp
    rw [heq, card_biUnion]
    intro a _ b _ hne
    exact disjoint_left.2 fun i ha hb => hne ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2)
  have hle : ∀ a ∈ S, ∀ b ∈ R₀ \ S, sz a ≤ sz b := fun a ha b hb => by
    have hbR : b ∈ R₀ := (mem_sdiff.1 hb).1
    have hbS : b ∉ S := (mem_sdiff.1 hb).2
    have hbE : b ∉ S.erase a := fun h => hbS (mem_of_mem_erase h)
    have hS' : insert b (S.erase a) ∈ R₀.powersetCard B := by
      refine mem_powersetCard.2 ⟨?_, ?_⟩
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact hbR
        · exact hSR (mem_of_mem_erase hx)
      · rw [card_insert_of_not_mem hbE, card_erase_of_mem ha, hScard]
        have hpos : 0 < S.card := card_pos.2 ⟨a, ha⟩
        omega
    have hm := hSmin (insert b (S.erase a)) hS'
    have hsum1 : ∑ x ∈ S, sz x = sz a + ∑ x ∈ S.erase a, sz x := (add_sum_erase S sz ha).symm
    have hsum2 : ∑ x ∈ insert b (S.erase a), sz x = sz b + ∑ x ∈ S.erase a, sz x := sum_insert hbE
    omega
  refine ⟨res, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [res, mem_filter, mem_univ, true_and, hstep i j hij]
  · intro i hi hpi
    have hti : i ∈ S := by
      have := (mem_filter.1 hi).2
      rwa [hroot i hpi] at this
    exact (mem_filter.1 (hSR hti)).2
  · rw [← hScard]
    refine card_le_card fun a haS => ?_
    have haR := (mem_filter.1 (hSR haS)).2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, haR.1⟩
    rwa [hroot a (ha a haR.1)]
  · have hmul : (∑ a ∈ S, sz a) * (R₀ \ S).card ≤ S.card * ∑ b ∈ R₀ \ S, sz b := by
      calc (∑ a ∈ S, sz a) * (R₀ \ S).card
          = ∑ a ∈ S, ∑ _b ∈ R₀ \ S, sz a := by
            rw [sum_mul]
            refine sum_congr rfl fun a _ => ?_
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ S, ∑ b ∈ R₀ \ S, sz b := sum_le_sum fun a ha => sum_le_sum fun b hb => hle a ha b hb
        _ = S.card * ∑ b ∈ R₀ \ S, sz b := by rw [sum_const, smul_eq_mul]
    have hres_c : res.card = ∑ a ∈ S, sz a := hcard_eq S
    have hdiff_c : (R₀ \ S).card = R₀.card - B := by rw [card_sdiff hSR, hScard]
    have hbound : ∑ b ∈ R₀ \ S, sz b ≤ Fintype.card ι := by
      rw [← hcard_eq (R₀ \ S)]
      exact card_le_univ _
    rw [hres_c, ← hdiff_c]
    exact hmul.trans (by rw [hScard]; exact Nat.mul_le_mul_left B hbound)

/-- **A leaf below `x₀`.** Idea: among the units whose chain of parents contains `x₀` take one with the largest `rk`. -/
theorem unit_leaf_below {x₀ y₀ : ι} (h : par y₀ = some x₀) :
    ∃ x₁ y₁, par x₁ = some y₁ ∧ (∀ y, par y ≠ some x₁) ∧ x₁ ≠ x₀ ∧ ∀ S : Finset ι, (∀ i j, par i = some j → (i ∈ S ↔ j ∈ S)) → (x₁ ∈ S ↔ x₀ ∈ S) := by
  let below : ι → Prop := fun i => Relation.ReflTransGen (fun a b => par b = some a) x₀ i
  have hble : ∀ {i}, below i → rk x₀ ≤ rk i := fun {i} hi => by
    induction hi with
    | refl => exact le_rfl
    | tail _ hstep ih => exact ih.trans (hr _ _ hstep).le
  let T : Finset ι := univ.filter fun i => below i ∧ i ≠ x₀
  have hy0_mem : y₀ ∈ T := by
    refine mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.tail .refl h, ?_⟩
    intro heq
    have := hr y₀ x₀ h
    rw [heq] at this
    exact lt_irrefl _ this
  obtain ⟨x₁, hx₁T, hx₁max⟩ := exists_max_image T rk ⟨y₀, hy0_mem⟩
  obtain ⟨hx₁b, hx₁ne⟩ := (mem_filter.1 hx₁T).2
  have hstep : ∃ y₁, par x₁ = some y₁ := by
    cases hx₁b with
    | refl => exact (hx₁ne rfl).elim
    | tail _ hs => exact ⟨_, hs⟩
  obtain ⟨y₁, hy₁⟩ := hstep
  refine ⟨x₁, y₁, hy₁, ?_, hx₁ne, ?_⟩
  · intro y hy
    have hlt : rk x₁ < rk y := hr y x₁ hy
    have hyT : y ∈ T := by
      refine mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.tail hx₁b hy, ?_⟩
      intro heq
      have hle := hble hx₁b
      rw [heq] at hlt
      omega
    have := hx₁max y hyT
    omega
  · intro S hS
    have hmem : ∀ {i}, below i → (i ∈ S ↔ x₀ ∈ S) := fun {i} hi => by
      induction hi with
      | refl => exact Iff.rfl
      | tail _ hs ih => exact (hS _ _ hs).trans ih
    exact hmem hx₁b

/-- **Parity.** Idea: recursion on `rk`, as in `top_ex`. -/
theorem forest_par (len : ι → ℕ) : ∃ π : ι → ℕ, ∀ i j, par i = some j → π i % 2 = (π j + len j) % 2 := by
  let R : ∀ i : ι, (∀ j, rk j < rk i → ℕ) → ℕ := fun i ih =>
    if h : ∃ j, par i = some j then (ih h.choose (hr _ _ h.choose_spec) + len h.choose) % 2 else 0
  let π : ι → ℕ := (measure rk).wf.fix R
  have hπ : ∀ i, π i = R i fun j _ => π j := fun i => (measure rk).wf.fix_eq R i
  refine ⟨π, fun i j hij => ?_⟩
  have hex : ∃ j', par i = some j' := ⟨j, hij⟩
  have heq : hex.choose = j := Option.some.inj (hex.choose_spec.symm.trans hij)
  rw [hπ i]
  show (if h : ∃ j', par i = some j' then (π h.choose + len h.choose) % 2 else 0) % 2 = (π j + len j) % 2
  rw [dif_pos hex, heq, Nat.mod_mod]
end forest

section tree
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {X : Type} [Fintype X] {z : Fin n}

/-- **Children of a unit with one vertex.** Idea: a neighbour `u` of `v` lies in `A` or in another unit `i`; `USplit.edge_classify` (`LongChains/Class3/TreeSetup.lean`) shows that the edge is the link of `i` (then `i` is a child of `y`) or the link of `y` (only one neighbour). Injectivity: `USplit.disj_C`. -/
theorem USplit.kids_ge (hG : G.IsTree) (R : Prune.Rooted G z) (hz : z ∈ A) (hcl : ∀ v ∈ A, v ≠ z → R.p v ∈ A) (U : USplit G A X) {y : X} {v : Fin n} (hy : U.C y = [v]) :
    G.degree v ≤ (univ.filter fun i => U.up i = .inr y).card + 1 := by
  have hv_mem : v ∈ U.C y := by rw [hy]; simp
  let kids : Finset X := univ.filter fun i => U.up i = .inr y
  let upN : Finset (Fin n) := match U.up y with
    | .inl a => {a}
    | .inr b => {U.e b true}
  have hupN_card : upN.card = 1 := by
    dsimp only [upN]; cases U.up y <;> simp
  have hsub : G.neighborFinset v ⊆ kids.image (fun i => U.e i false) ∪ upN := by
    intro u hu
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).1 hu
    rcases U.edge_classify hG R hz hcl hadj with ⟨hvA, _⟩ | ⟨x, hvx, hux⟩ | ⟨x, a, hux, heq⟩ | ⟨x, b, hux, heq⟩
    · exact absurd hvA (U.out hv_mem)
    · have hxy : x = y := Classical.byContradiction fun h => U.disj_C h hvx hv_mem
      rw [hxy, hy, List.mem_singleton] at hux
      exact (hadj.ne hux.symm).elim
    · rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact absurd (h1 ▸ (U.lkA x a hux).1) (U.out hv_mem)
      · have hxy : x = y := Classical.byContradiction fun h => U.disj_C h (h1 ▸ U.first_mem x) hv_mem
        subst hxy
        exact mem_union_right _ (by dsimp only [upN]; rw [hux]; exact mem_singleton.2 h2)
    · rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hby : b = y := Classical.byContradiction fun h => U.disj_C h (h1 ▸ U.last_mem b) hv_mem
        subst hby
        exact mem_union_left _ (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hux⟩, h2.symm⟩)
      · have hxy : x = y := Classical.byContradiction fun h => U.disj_C h (h1 ▸ U.first_mem x) hv_mem
        subst hxy
        exact mem_union_right _ (by dsimp only [upN]; rw [hux]; exact mem_singleton.2 h2)
  rw [← G.card_neighborFinset_eq_degree]
  calc (G.neighborFinset v).card
      ≤ (kids.image (fun i => U.e i false) ∪ upN).card := card_le_card hsub
    _ ≤ (kids.image fun i => U.e i false).card + upN.card := card_union_le _ _
    _ ≤ kids.card + 1 := Nat.add_le_add card_image_le hupN_card.le

/-- **Units attached to `x`.** Idea: `USplit.up_of_sing_adj_A`. -/
theorem USplit.kidsA_ge (hG : G.IsTree) (R : Prune.Rooted G z) (hz : z ∈ A) (hcl : ∀ v ∈ A, v ≠ z → R.p v ∈ A) (U : USplit G A X) {x : Fin n} (hx : x ∈ A) (h1 : ∀ u ∉ A, G.Adj x u → ∃ i, U.C i = [u]) :
    G.degree x ≤ (univ.filter fun i => U.up i = .inl x).card + (univ.filter fun u => u ∈ A ∧ G.Adj x u).card := by
  let kidsA : Finset X := univ.filter fun i => U.up i = .inl x
  let inA : Finset (Fin n) := univ.filter fun u => u ∈ A ∧ G.Adj x u
  have hsub : G.neighborFinset x ⊆ kidsA.image (fun i => U.e i false) ∪ inA := by
    intro u hu
    have hadj : G.Adj x u := (G.mem_neighborFinset x u).1 hu
    by_cases huA : u ∈ A
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, huA, hadj⟩)
    · obtain ⟨i, hi⟩ := h1 u huA hadj
      have hmem : u ∈ U.C i := by rw [hi]; simp
      have hup : U.up i = .inl x := U.up_of_sing_adj_A hG R hz hcl hmem hx hadj
      have hf : U.e i false = u := by
        obtain ⟨l, hl⟩ := U.xf i
        rw [hi] at hl
        exact (List.cons.inj hl).1.symm
      exact mem_union_left _ (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hup⟩, hf⟩)
  rw [← G.card_neighborFinset_eq_degree]
  calc (G.neighborFinset x).card
      ≤ (kidsA.image (fun i => U.e i false) ∪ inA).card := card_le_card hsub
    _ ≤ (kidsA.image fun i => U.e i false).card + inA.card := card_union_le _ _
    _ ≤ kidsA.card + inA.card := Nat.add_le_add_right card_image_le _

/-- **Neighbours inside the start.** Every branch of `A` at `x` ends in a vertex that is a leaf of `G` or has a neighbour outside `A`.
Idea: for a child `c ∈ A` of `x` take the vertex of `A` of largest `Prune.rank` whose chain of parents contains `c`; different `c` give different vertices. The extra `1` is the parent of `x`. -/
theorem deg_in_start (hG : G.IsTree) (R : Prune.Rooted G z) (hcl : ∀ v ∈ A, v ≠ z → R.p v ∈ A) {x : Fin n} (hx : x ∈ A) :
    (univ.filter fun u => u ∈ A ∧ G.Adj x u).card ≤ (A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u).card + 1 := by
  let _ := hG
  let _ := hcl
  let _ := hx
  let K : Finset (Fin n) := A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u
  let S : Finset (Fin n) := univ.filter fun u => u ∈ A ∧ G.Adj x u
  let C : Finset (Fin n) := S.filter fun c => c ≠ z ∧ R.p c = x
  have hSsub : S ⊆ insert (R.p x) C := fun u hu => by
    obtain ⟨_, huA, hadj⟩ := mem_filter.1 hu
    rcases R.all hadj with hpx | hpu
    · exact mem_insert.2 (.inl hpx.symm)
    · have huz : u ≠ z := fun he => hadj.ne (by rw [← hpu, he, R.top])
      exact mem_insert.2 (.inr (mem_filter.2 ⟨hu, huz, hpu⟩))
  let step : Fin n → Fin n → Prop := fun a b => b ≠ z ∧ R.p b = a
  let below : Fin n → Fin n → Prop := Relation.ReflTransGen step
  have hble : ∀ {a b}, below a b → Prune.rank G z a ≤ Prune.rank G z b := fun {a b} h => by
    induction h with
    | refl => exact le_rfl
    | tail _ hs ih =>
      have := R.decrease _ hs.1
      rw [hs.2] at this
      omega
  have hpick : ∀ c ∈ C, ∃ v ∈ K, below c v := fun c hc => by
    obtain ⟨hcS, hcz, _⟩ := mem_filter.1 hc
    have hcA : c ∈ A := (mem_filter.1 hcS).2.1
    let T : Finset (Fin n) := A.filter fun v => below c v
    have hcT : c ∈ T := mem_filter.2 ⟨hcA, .refl⟩
    obtain ⟨v, hvT, hvmax⟩ := exists_max_image T (Prune.rank G z) ⟨c, hcT⟩
    obtain ⟨hvA, hbv⟩ := mem_filter.1 hvT
    have hvz : v ≠ z := by
      cases hbv with
      | refl => exact hcz
      | tail _ hs => exact hs.1
    refine ⟨v, mem_filter.2 ⟨hvA, ?_⟩, hbv⟩
    by_contra hnot
    push_neg at hnot
    obtain ⟨hd2, hno_out⟩ := hnot
    have hp_mem : R.p v ∈ G.neighborFinset v := (G.mem_neighborFinset v _).2 (R.step v hvz)
    have hcard_er : ((G.neighborFinset v).erase (R.p v)).card = 1 := by
      rw [card_erase_of_mem hp_mem, G.card_neighborFinset_eq_degree, hd2]
    obtain ⟨w, hw⟩ := card_pos.1 (show 0 < ((G.neighborFinset v).erase (R.p v)).card by omega)
    obtain ⟨hw_ne, hw_nb⟩ := mem_erase.1 hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).1 hw_nb
    have hwp : R.p w = v := (R.all hadj).resolve_left (Ne.symm hw_ne)
    have hwz : w ≠ z := fun he => hadj.ne (by rw [← hwp, he, R.top])
    have hwA : w ∈ A := Classical.byContradiction fun hna => hno_out w hna hadj
    have hwT : w ∈ T := mem_filter.2 ⟨hwA, Relation.ReflTransGen.tail hbv ⟨hwz, hwp⟩⟩
    have hlt := R.decrease w hwz
    rw [hwp] at hlt
    have hle := hvmax w hwT
    omega
  have huniq : ∀ {c₁ c₂}, c₁ ∈ C → c₂ ∈ C → ∀ {v}, below c₁ v → below c₂ v → c₁ = c₂ := by
    intro c₁ c₂ hc₁ hc₂ v h1
    obtain ⟨_, hcz1, hpx1⟩ := mem_filter.1 hc₁
    obtain ⟨_, hcz2, hpx2⟩ := mem_filter.1 hc₂
    induction h1 with
    | refl =>
      intro h2
      cases h2 with
      | refl => rfl
      | tail h2' hs =>
        have hx' := hs.2.symm.trans hpx1
        rw [hx'] at h2'
        have hle := hble h2'
        have hlt := R.decrease c₂ hcz2
        rw [hpx2] at hlt
        omega
    | tail h1' hs ih =>
      intro h2
      cases h2 with
      | refl =>
        have hx' := hs.2.symm.trans hpx2
        rw [hx'] at h1'
        have hle := hble h1'
        have hlt := R.decrease c₁ hcz1
        rw [hpx1] at hlt
        omega
      | tail h2' hs' =>
        have heq := hs'.2.symm.trans hs.2
        rw [heq] at h2'
        exact ih h2'
  choose f hfK hfb using fun c hc => hpick c hc
  have hC_le : C.card ≤ K.card := by
    refine card_le_card_of_injOn (fun c => if h : c ∈ C then f c h else x) (fun c hc => ?_) (fun c₁ hc₁ c₂ hc₂ heq => ?_)
    · dsimp only
      rw [dif_pos hc]
      exact hfK c hc
    · dsimp only at heq
      rw [dif_pos (mem_coe.1 hc₁), dif_pos (mem_coe.1 hc₂)] at heq
      exact huniq (mem_coe.1 hc₁) (mem_coe.1 hc₂) (hfb c₁ (mem_coe.1 hc₁)) (heq ▸ hfb c₂ (mem_coe.1 hc₂))
  calc S.card ≤ (insert (R.p x) C).card := card_le_card hSsub
    _ ≤ C.card + 1 := card_insert_le _ _
    _ ≤ K.card + 1 := Nat.add_le_add_right hC_le 1
end tree

end LargeTrees.LongChains
