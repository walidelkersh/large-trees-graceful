import LargeTrees.LongChains.Class3.DealCounts
import LargeTrees.LongChains.Class3.PacketBounds
import LargeTrees.LongChains.Class3.TreeCounts
import LargeTrees.LongChains.Forks.SeparatedForks
import LargeTrees.LongChains.Tree.PacketForest

/-!
# Class 3: tree-setup lemmas for `LongChains/Class3/Layout`

- `count_high_deg_units`: units with more than `J` children are at most `2 * m G / J`.
- `sum_deg_subset`: bound on `∑ y ∈ S, (G.degree (U.e y true) + 1)` using `tailMass`.
- `sum_kids_subset`: bound on total children of any set of units `S`.
- `card_brk_le`: bound on `(brk R A Φ).card` when `z ∈ A` and every vertex of `Φ` has degree `≤ Δ`.
- `exists_clean_forks`: drop forks within distance `65` of `K_A` and trim to `M_Y`.
- `dp_of_uf`: height parities `dp` satisfying `Dsg.Ok.dp1` via `rk_rec`.
- `exists_clean_bun`: drop forks touching `X_cut` using `fork_hit_units`.
- `fork_units_spec`: the units of the forks that are kept.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open scoped Classical

/-- Distinct units have distinct vertices `U.e y true`. -/
theorem USplit.e_true_inj {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {X : Type} [Fintype X]
    (U : USplit G A X) {y y' : X} (h : U.e y true = U.e y' true) : y = y' := by
  by_contra hne
  exact U.disj_C hne (U.last_mem y) (h ▸ U.last_mem y')

/-- Units with more than `J` children (`2 ≤ J`) satisfy `S.card * (J + 1) ≤ tailMass G ∅ J`. -/
theorem count_high_deg_units {n : ℕ} {G : SimpleGraph (Fin n)}
    {A : Finset (Fin n)} {X : Type} [Fintype X] (U : USplit G A X) {J : ℕ} (hJ : 2 ≤ J) :
    (univ.filter fun y : X => J < (univ.filter fun x => U.up x = .inr y).card).card * (J + 1) ≤ tailMass G ∅ J := by
  let S := univ.filter fun y : X => J < (univ.filter fun x => U.up x = .inr y).card
  rw [← card_image_of_injective S (fun _ _ h => U.e_true_inj h)]
  rw [show (S.image fun y => U.e y true).card * (J + 1) = ∑ _v ∈ S.image (fun y => U.e y true), (J + 1) by
    rw [sum_const, smul_eq_mul]]
  calc ∑ _v ∈ S.image (fun y => U.e y true), (J + 1)
      ≤ ∑ v ∈ S.image (fun y => U.e y true), G.degree v := sum_le_sum fun v hv => by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
        have hd : J < G.degree (U.e y true) := (mem_filter.1 hy).2.trans_le (U.parent_deg y)
        omega
    _ ≤ tailMass G ∅ J := sum_le_sum_of_subset fun v hv => by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
        have hd : J < G.degree (U.e y true) := (mem_filter.1 hy).2.trans_le (U.parent_deg y)
        exact mem_filter.2 ⟨mem_univ _, not_mem_empty _, by omega, hd⟩

/-- Total `degree + 1` at `U.e y true` over any set of units `S`, controlled by `J` and `tailMass`. -/
theorem sum_deg_subset {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {X : Type} [Fintype X]
    (U : USplit G A X) (S : Finset X) {J : ℕ} (hJ : 2 ≤ J) :
    ∑ y ∈ S, (G.degree (U.e y true) + 1) ≤ (J + 1) * S.card + 2 * tailMass G ∅ J := by
  let S1 := S.filter fun y => G.degree (U.e y true) ≤ J
  let S2 := S.filter fun y => J < G.degree (U.e y true)
  have hsplit : ∑ y ∈ S, (G.degree (U.e y true) + 1) =
      ∑ y ∈ S1, (G.degree (U.e y true) + 1) + ∑ y ∈ S2, (G.degree (U.e y true) + 1) := by
    rw [← sum_filter_add_sum_filter_not S (fun y => G.degree (U.e y true) ≤ J)]
    congr 1; exact sum_congr (by ext y; simp [S2]) fun _ _ => rfl
  rw [hsplit]
  have h1 : ∑ y ∈ S1, (G.degree (U.e y true) + 1) ≤ (J + 1) * S.card := by
    calc _ ≤ ∑ _y ∈ S1, (J + 1) := sum_le_sum fun y hy => by have := (mem_filter.1 hy).2; omega
      _ = S1.card * (J + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ S.card * (J + 1) := Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = _ := mul_comm _ _
  have h2 : ∑ y ∈ S2, (G.degree (U.e y true) + 1) ≤ 2 * tailMass G ∅ J := by
    have ha : ∑ y ∈ S2, (G.degree (U.e y true) + 1) ≤ ∑ y ∈ S2, 2 * G.degree (U.e y true) :=
      sum_le_sum fun y hy => by have := (mem_filter.1 hy).2; omega
    rw [← mul_sum] at ha
    refine ha.trans (Nat.mul_le_mul_left 2 ?_)
    rw [← sum_image (f := fun v => G.degree v) (g := fun y => U.e y true) fun _ _ _ _ h => U.e_true_inj h]
    refine sum_le_sum_of_subset fun v hv => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
    have hd := (mem_filter.1 hy).2
    exact mem_filter.2 ⟨mem_univ _, not_mem_empty _, by omega, hd⟩
  exact Nat.add_le_add h1 h2

/-- Total children of any set of units `S` is bounded via `sum_deg_subset`. -/
theorem sum_kids_subset {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {X : Type} [Fintype X]
    (U : USplit G A X) (S : Finset X) {J : ℕ} (hJ : 2 ≤ J) :
    (univ.filter fun x : X => ∃ y ∈ S, U.up x = .inr y).card ≤ (J + 1) * S.card + 2 * tailMass G ∅ J := by
  have hsub : (univ.filter fun x : X => ∃ y ∈ S, U.up x = .inr y) ⊆
      S.biUnion fun y => univ.filter fun x => U.up x = .inr y := fun x hx => by
    obtain ⟨y, hy, hup⟩ := (mem_filter.1 hx).2
    exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨mem_univ _, hup⟩⟩
  calc _ ≤ ∑ y ∈ S, (univ.filter fun x => U.up x = .inr y).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ y ∈ S, (G.degree (U.e y true) + 1) := sum_le_sum fun y _ => (U.parent_deg y).trans (Nat.le_succ _)
    _ ≤ _ := sum_deg_subset U S hJ

/-- Upper bound on `(brk R A Φ).card` when `z ∈ A` and every vertex of `Φ` has degree `≤ Δ`. -/
theorem card_brk_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {z : Fin n}
    (R : Prune.Rooted G z) {A Φ : Finset (Fin n)} (hz : z ∈ A) {Δ : ℕ}
    (hΦ : ∀ v ∈ Φ, G.degree v ≤ Δ) :
    (brk R A Φ).card ≤ ((A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)).card +
      2 * m G + 2 + (Δ + 1) * Φ.card := by
  let P1 := (A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)
  let P2 := univ.filter fun v : Fin n => v ∉ A ∧ ∃ w, w ∉ A ∧ w ≠ v ∧ R.p w = R.p v
  let P3 := Φ
  let P4 := Φ.biUnion fun v => G.neighborFinset v
  have hcov : brk R A Φ ⊆ P1 ∪ (P2 ∪ (P3 ∪ P4)) := fun v hv => by
    obtain ⟨-, hvA, h1 | ⟨w, hwA, hwne, hwp⟩ | h3 | h4⟩ := mem_filter.1 hv
    · have hne : v ≠ z := fun e => hvA (e ▸ hz)
      refine mem_union_left _ (mem_filter.2 ⟨mem_biUnion.2 ⟨R.p v, h1, ?_⟩, hvA⟩)
      exact (G.mem_neighborFinset _ _).2 (R.step v hne).symm
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hvA, w, hwA, hwne, hwp⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _ h3))
    · have hne : v ≠ z := fun e => hvA (e ▸ hz)
      refine mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨R.p v, h4, ?_⟩)))
      exact (G.mem_neighborFinset _ _).2 (R.step v hne).symm
  have hP2 : P2.card ≤ 2 * m G + 2 := by
    let B := univ.filter fun u : Fin n => ∃ v w : Fin n, v ∉ A ∧ w ∉ A ∧ w ≠ v ∧ R.p v = u ∧ R.p w = u
    have hBsub : B.erase z ⊆ skel G := fun u hu => by
      obtain ⟨hux, hB⟩ := mem_erase.1 hu
      obtain ⟨-, v, w, hvA, hwA, hwne, hvp, hwp⟩ := mem_filter.1 hB
      have h1 : G.Adj u v := (hvp ▸ R.step v (fun e => hvA (e ▸ hz))).symm
      have h2 : G.Adj u w := (hwp ▸ R.step w (fun e => hwA (e ▸ hz))).symm
      have h3 : G.Adj u (R.p u) := R.step u hux
      have hnv : R.p u ≠ v := fun e => by
        have := R.decrease v (fun e' => hvA (e' ▸ hz))
        have := R.decrease u hux
        rw [hvp] at *; rw [e] at *; omega
      have hnw : R.p u ≠ w := fun e => by
        have := R.decrease w (fun e' => hwA (e' ▸ hz))
        have := R.decrease u hux
        rw [hwp] at *; rw [e] at *; omega
      have hsub : ({v, w, R.p u} : Finset (Fin n)) ⊆ G.neighborFinset u := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact (G.mem_neighborFinset _ _).2 h1
        rcases mem_insert.1 hx with rfl | hx
        · exact (G.mem_neighborFinset _ _).2 h2
        · rw [mem_singleton.1 hx]; exact (G.mem_neighborFinset _ _).2 h3
      have hc := card_le_card hsub
      rw [card_insert_of_not_mem (by simp [hwne.symm, hnv.symm]), card_pair hnw.symm,
        card_neighborFinset_eq_degree] at hc
      exact mem_filter.2 ⟨mem_univ _, by omega⟩
    have hBsum : ∑ u ∈ B, G.degree u ≤ 2 * m G + 2 := by
      by_cases hd : G.degree z = 2
      · calc ∑ u ∈ B, G.degree u
            ≤ ∑ u ∈ B.erase z ∪ {z}, G.degree u := sum_le_sum_of_subset fun u hu => by
              by_cases e : u = z
              · exact mem_union_right _ (mem_singleton.2 e)
              · exact mem_union_left _ (mem_erase.2 ⟨e, hu⟩)
          _ ≤ ∑ u ∈ B.erase z, G.degree u + ∑ u ∈ {z}, G.degree u := by
              rw [← sum_union_inter]; exact Nat.le_add_right _ _
          _ ≤ ∑ u ∈ skel G, G.degree u + 2 := by
              rw [sum_singleton, hd]; exact Nat.add_le_add_right (sum_le_sum_of_subset hBsub) 2
          _ = 2 * m G + 2 := by rw [skel_degree_sum hG]
      · have hBsub' : B ⊆ skel G := fun u hu => by
          by_cases e : u = z
          · exact mem_filter.2 ⟨mem_univ _, e ▸ hd⟩
          · exact hBsub (mem_erase.2 ⟨e, hu⟩)
        calc ∑ u ∈ B, G.degree u ≤ ∑ u ∈ skel G, G.degree u := sum_le_sum_of_subset hBsub'
          _ = 2 * m G := skel_degree_sum hG
          _ ≤ 2 * m G + 2 := Nat.le_add_right _ _
    have hP2_sub : P2 ⊆ B.biUnion fun u => G.neighborFinset u := fun v hv => by
      obtain ⟨-, hvA, w, hwA, hwne, hwp⟩ := mem_filter.1 hv
      exact mem_biUnion.2 ⟨R.p v, mem_filter.2 ⟨mem_univ _, v, w, hvA, hwA, hwne, rfl, hwp⟩,
        (G.mem_neighborFinset _ _).2 (R.step v fun e => hvA (e ▸ hz)).symm⟩
    calc P2.card ≤ (B.biUnion fun u => G.neighborFinset u).card := card_le_card hP2_sub
      _ ≤ ∑ u ∈ B, G.degree u := card_biUnion_le.trans (sum_le_sum fun u _ => by rw [G.card_neighborFinset_eq_degree])
      _ ≤ 2 * m G + 2 := hBsum
  have hP4 : P4.card ≤ Δ * Φ.card := by
    calc P4.card ≤ ∑ v ∈ Φ, G.degree v := card_biUnion_le.trans (sum_le_sum fun v _ => by rw [G.card_neighborFinset_eq_degree])
      _ ≤ ∑ _v ∈ Φ, Δ := sum_le_sum hΦ
      _ = Φ.card * Δ := by rw [sum_const, smul_eq_mul]
      _ = Δ * Φ.card := mul_comm _ _
  have hc := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
  calc (brk R A Φ).card ≤ P1.card + (P2.card + (P3.card + P4.card)) := hc
    _ ≤ P1.card + (2 * m G + 2) + (Φ.card + Δ * Φ.card) := by dsimp only [P3]; omega
    _ = P1.card + 2 * m G + 2 + (Δ + 1) * Φ.card := by ring

/-- Drop forks within distance `65` of `K_A` and trim to size `M_Y`. -/
theorem exists_clean_forks {n R Δ : ℕ} (hR : 140 ≤ R)
    {G : SimpleGraph (Fin n)} {A Y_sp : Finset (Fin n)}
    (hYdeg : ∀ v ∈ Y_sp, G.degree v ≠ 2)
    (hYsep : ∀ v ∈ Y_sp, ∀ u ∈ Y_sp, u ≠ v → u ∉ ball G R {v})
    (hfk : ∀ v ∈ Y_sp, ∃ fk : ForkAt G v,
      (∀ x, G.degree (fk.fn x) ≤ Δ) ∧ ∀ x u, G.Adj (fk.fn x) u → G.degree u ≤ Δ)
    {M_Y N₁ : ℕ} (hK : (A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u).card ≤ N₁)
    (hsize : M_Y + N₁ ≤ Y_sp.card) :
    ∃ (Y_sub : Finset (Fin n)) (fk : ∀ v ∈ Y_sub, ForkAt G v),
      Y_sub ⊆ Y_sp ∧ Y_sub.card = M_Y ∧
      (∀ v ∈ Y_sub, G.degree v ≠ 2) ∧
      (∀ v ∈ Y_sub, ∀ u ∈ Y_sub, u ≠ v → u ∉ ball G R {v}) ∧
      (∀ v (hv : v ∈ Y_sub) x, G.degree ((fk v hv).fn x) ≤ Δ) ∧
      (∀ v (hv : v ∈ Y_sub) x u, G.Adj ((fk v hv).fn x) u → G.degree u ≤ Δ) ∧
      (∀ v (hv : v ∈ Y_sub) x, (fk v hv).fn x ∉ A) ∧
      (∀ v (hv : v ∈ Y_sub) x u, G.Adj ((fk v hv).fn x) u → u ∉ A) ∧
      (∀ v ∈ Y_sub, ∀ a ∈ A, ∀ p : G.Walk v a, 65 < p.length) ∧
      (∀ v (hv : v ∈ Y_sub) v' (hv' : v' ∈ Y_sub), v ≠ v' → ∀ x x',
        (fk v hv).fn x ≠ (fk v' hv').fn x' ∧ ¬ G.Adj ((fk v hv).fn x) ((fk v' hv').fn x')) := by
  let K_A := A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u
  let Y_far := Y_sp.filter fun v => ¬ ∃ a ∈ K_A, ∃ p : G.Walk v a, p.length ≤ 65
  have hdrop := fork_drop_A65 (by omega) hYdeg hYsep (A := K_A)
  have hadd := filter_card_add_filter_neg_card_eq_card (s := Y_sp)
    (fun v => ∃ a ∈ K_A, ∃ p : G.Walk v a, p.length ≤ 65)
  have hfar_card : M_Y ≤ Y_far.card := by
    change (Y_sp.filter _).card + Y_far.card = Y_sp.card at hadd
    change K_A.card ≤ N₁ at hK
    omega
  obtain ⟨Y_sub, hsub, hcard⟩ := exists_subset_card_eq hfar_card
  have hYsub_sp : Y_sub ⊆ Y_sp := hsub.trans (filter_subset _ _)
  choose fk0 hfk0_d hfk0_n using fun v (hv : v ∈ Y_sp) => hfk v hv
  let fk : ∀ v ∈ Y_sub, ForkAt G v := fun v hv => fk0 v (hYsub_sp hv)
  have hfarA : ∀ v ∈ Y_sub, ∀ a ∈ A, ∀ p : G.Walk v a, 65 < p.length := fun v hv a ha p => by
    by_contra h
    have hle : p.length ≤ 65 := Nat.le_of_not_lt h
    have hnot : ¬ ∃ a' ∈ K_A, ∃ q : G.Walk v a', q.length ≤ 65 := (mem_filter.1 (hsub hv)).2
    have hv_notA : v ∉ A := fun hvA =>
      hnot ⟨v, mem_filter.2 ⟨hvA, .inl (hYdeg v (hYsub_sp hv))⟩, .nil, by simp⟩
    obtain ⟨a', ha'A, hnb, q, hq⟩ := walk_hit_K p hv_notA ha
    exact hnot ⟨a', mem_filter.2 ⟨ha'A, .inr hnb⟩, q, hq.trans hle⟩
  refine ⟨Y_sub, fk, hYsub_sp, hcard, fun v hv => hYdeg v (hYsub_sp hv),
    fun v hv u hu hne => hYsep v (hYsub_sp hv) u (hYsub_sp hu) hne,
    fun v hv x => hfk0_d v (hYsub_sp hv) x,
    fun v hv x u hadj => hfk0_n v (hYsub_sp hv) x u hadj,
    fun v hv x => ((fk v hv).avoid_A (hfarA v hv)).1 x,
    fun v hv x u hadj => ((fk v hv).avoid_A (hfarA v hv)).2 x u hadj,
    hfarA,
    fun v hv v' hv' hne x x' =>
      (fk v hv).sep (by omega) (hYdeg v' (hYsub_sp hv'))
        (hYsep v (hYsub_sp hv) v' (hYsub_sp hv') hne.symm) (fk v' hv') x x'⟩

/-- Height parity `dp` satisfying `Dsg.Ok.dp1`, defined by recursion along `F.rk`. -/
theorem dp_of_uf {X : Type} (F : UF X) :
    ∃ dp : X → ℕ, ∀ x y, F.up x = some (.inr y) → dp x % 2 = (dp y + F.len y) % 2 := by
  let par : X → Option X := fun x => match F.up x with
    | some (.inr y) => some y
    | _ => none
  have hp : ∀ x y, par x = some y → F.rk y < F.rk x := fun x y h => by
    dsimp only [par] at h
    rcases hu : F.up x with _ | v
    · rw [hu] at h; cases h
    · rw [hu] at h
      cases v with
      | inl c => cases h
      | inr y' => cases h; exact F.dec x y hu
  obtain ⟨g, hg⟩ := rk_rec F.rk par hp (β := ℕ × ℕ) fun x o => match o with
    | none => (0, F.len x % 2)
    | some (dy, ly) => ((dy + ly) % 2, F.len x % 2)
  have hlen : ∀ y, (g y).2 = F.len y % 2 := fun y => by
    rw [hg y]; rcases par y with _ | z <;> rfl
  refine ⟨fun x => (g x).1, fun x y hup => ?_⟩
  have hpy : par x = some y := by simp only [par, hup]
  have hx := hg x
  rw [hpy] at hx
  have h1 : (g x).1 = ((g y).1 + (g y).2) % 2 := congrArg Prod.fst hx
  dsimp only
  rw [h1, hlen y]
  omega

/-- Classification of all edges of `G` with respect to a `USplit G A X` over a rooted connected `A`. -/
theorem USplit.edge_classify {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {z : Fin n}
    (R : Prune.Rooted G z) {A : Finset (Fin n)} (hz : z ∈ A) (hcl : ∀ v ∈ A, v ≠ z → R.p v ∈ A)
    {X : Type} [Fintype X] (U : USplit G A X) {v w : Fin n} (hadj : G.Adj v w) :
    (v ∈ A ∧ w ∈ A) ∨ (∃ x, v ∈ U.C x ∧ w ∈ U.C x) ∨
      (∃ x a, U.up x = .inl a ∧ s(v, w) = s(a, U.e x false)) ∨
      (∃ x y, U.up x = .inr y ∧ s(v, w) = s(U.e y true, U.e x false)) := by
  -- `G.induce A` is connected, so `A.card - 1 ≤ E_A.card`.
  let E_A : Finset (Sym2 (Fin n)) := G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ A
  have hEA_ge : A.card ≤ E_A.card + 1 := by
    let GA := G.induce (A : Set (Fin n))
    have hreach : ∀ k a (ha : a ∈ A), Prune.rank G z a ≤ k → GA.Reachable ⟨a, ha⟩ ⟨z, hz⟩ := by
      intro k
      induction k with
      | zero =>
        intro a ha hk
        by_cases hax : a = z
        · subst hax; exact .refl _
        · exfalso; have := R.decrease a hax; omega
      | succ k ih =>
        intro a ha hk
        by_cases hax : a = z
        · subst hax; exact .refl _
        · have hpA : R.p a ∈ A := hcl a ha hax
          have hst : GA.Adj ⟨a, ha⟩ ⟨R.p a, hpA⟩ := R.step a hax
          exact hst.reachable.trans (ih (R.p a) hpA (by have := R.decrease a hax; omega))
    haveI : Nonempty ↑(A : Set (Fin n)) := ⟨⟨z, hz⟩⟩
    have hconn : GA.Connected := ⟨fun a b =>
      (hreach _ a.1 a.2 le_rfl).trans (hreach _ b.1 b.2 le_rfl).symm⟩
    have hle := hconn.card_vert_le_card_edgeSet_add_one
    have hAc : Fintype.card ↑(A : Set (Fin n)) = A.card := Fintype.card_coe A
    rw [Nat.card_eq_fintype_card, hAc, Nat.card_eq_fintype_card] at hle
    have hsub : GA.edgeFinset.card ≤ E_A.card := by
      refine card_le_card_of_injOn (Sym2.map Subtype.val) (fun e he => ?_) (fun e₁ _ e₂ _ h => ?_)
      · induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.1 he
          exact mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 hab, fun u hu => by
            rcases Sym2.mem_iff.1 hu with rfl | rfl <;> exact Subtype.prop _⟩
      · exact Sym2.map.injective Subtype.val_injective h
    have heq : Fintype.card GA.edgeSet = GA.edgeFinset.card := by
      rw [← Set.toFinset_card]
    omega
  have chain_adj : ∀ (l : List (Fin n)), l.Chain' G.Adj → ∀ k (hk : k + 1 < l.length), G.Adj l[k] l[k + 1] := by
    intro l; induction l with
    | nil => intro _ k hk; simp at hk
    | cons a t ih =>
      cases t with
      | nil => intro _ k hk; simp at hk
      | cons b rest =>
        intro hc k hk
        cases hc with
        | cons h1 h2 =>
          cases k with
          | zero => exact h1
          | succ k' => exact ih h2 k' (by simpa using hk)
  let E_path : X → Finset (Sym2 (Fin n)) := fun a =>
    univ.image fun k : Fin ((U.C a).length - 1) =>
      s((U.C a)[k.1]'(by have := k.2; omega),
        (U.C a)[k.1 + 1]'(by have := k.2; omega))
  let E_lk : Finset (Sym2 (Fin n)) := univ.image fun a : X => match U.up a with
    | .inl p => s(p, U.e a false)
    | .inr b => s(U.e b true, U.e a false)
  let E_in : Finset (Sym2 (Fin n)) := univ.biUnion E_path
  have hE_in_sub : E_in ⊆ G.edgeFinset := fun e he => by
    obtain ⟨a, -, he⟩ := mem_biUnion.1 he
    obtain ⟨k, -, rfl⟩ := mem_image.1 he
    exact SimpleGraph.mem_edgeFinset.2 (chain_adj (U.C a) (U.path a) k.1 (by have := k.2; omega))
  have hE_lk_sub : E_lk ⊆ G.edgeFinset := fun e he => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 he
    rcases hu : U.up a with p | b
    · exact SimpleGraph.mem_edgeFinset.2 (U.lkA a p hu).2
    · exact SimpleGraph.mem_edgeFinset.2 (U.lkX a b hu)
  have hEA_sub : E_A ⊆ G.edgeFinset := filter_subset _ _
  have hE_path_card : ∀ a, (E_path a).card = (U.C a).length - 1 := fun a => by
    have hnd : (U.C a).Nodup := by
      have htot : (∑ i, (U.C i : Multiset (Fin n)) + A.val).Nodup := U.verts ▸ univ.nodup
      have hsum := (Multiset.nodup_add.1 htot).1
      rw [sum_eq_add_sum_diff_singleton (mem_univ a)] at hsum
      exact (Multiset.nodup_add.1 hsum).1
    rw [card_image_of_injective]
    · simp
    · intro k₁ k₂ heq
      rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h1)
      · have a1 := (List.Nodup.getElem_inj_iff hnd).1 h1
        have a2 := (List.Nodup.getElem_inj_iff hnd).1 h2
        omega
  have hE_in_card : E_in.card = ∑ a : X, ((U.C a).length - 1) := by
    rw [card_biUnion]
    · exact sum_congr rfl fun a _ => hE_path_card a
    · intro a _ b _ hne
      refine disjoint_left.2 fun e ha hb => ?_
      obtain ⟨k₁, -, rfl⟩ := mem_image.1 ha
      obtain ⟨k₂, -, heq⟩ := mem_image.1 hb
      have hm1 : (U.C a)[k₁.1]'(by have := k₁.2; omega) ∈ U.C a := List.getElem_mem _
      have hm2 : (U.C a)[k₁.1]'(by have := k₁.2; omega) ∈ U.C b := by
        have : (U.C a)[k₁.1]'(by have := k₁.2; omega) ∈ s((U.C b)[k₂.1]'(by have := k₂.2; omega), (U.C b)[k₂.1 + 1]'(by have := k₂.2; omega)) := by
          rw [heq]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.1 this with h | h <;> rw [h] <;> exact List.getElem_mem _
      exact U.disj_C hne hm1 hm2
  have hE_lk_card : E_lk.card = Fintype.card X := by
    rw [card_image_of_injective _ (fun a b heq => ?_), card_univ]
    have mem_a : U.e a false ∈ (match U.up a with | .inl p => s(p, U.e a false) | .inr c => s(U.e c true, U.e a false)) := by
      cases U.up a <;> exact Sym2.mem_mk_right _ _
    rw [heq] at mem_a
    rcases hub : U.up b with p | c
    · rw [hub] at mem_a
      rcases Sym2.mem_iff.1 mem_a with h | h
      · exact absurd (h ▸ U.first_mem a |> U.out) (not_not.2 (U.lkA b p hub).1)
      · exact Classical.byContradiction fun hne => U.disj_C hne (U.first_mem a) (h ▸ U.first_mem b)
    · rw [hub] at mem_a
      rcases Sym2.mem_iff.1 mem_a with h | h
      · have hac : a = c := Classical.byContradiction fun hne => U.disj_C hne (U.first_mem a) (h ▸ U.last_mem c)
        subst hac
        rcases hua : U.up a with p | d
        · have heq' : s(p, U.e a false) = s(U.e a true, U.e b false) := by simpa [hua, hub] using heq
          have : p ∈ s(U.e a true, U.e b false) := by rw [← heq']; exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.1 this with h1 | h1
          · exact absurd (h1 ▸ U.last_mem a |> U.out) (not_not.2 (U.lkA a p hua).1)
          · exact absurd (h1 ▸ U.first_mem b |> U.out) (not_not.2 (U.lkA a p hua).1)
        · have heq' : s(U.e d true, U.e a false) = s(U.e a true, U.e b false) := by simpa [hua, hub] using heq
          have hdb : U.e d true ∈ s(U.e a true, U.e b false) := by rw [← heq']; exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.1 hdb with h1 | h1
          · have hda : d = a := Classical.byContradiction fun hne => U.disj_C hne (U.last_mem d) (h1 ▸ U.last_mem a)
            subst hda; exact absurd (U.dec _ _ hua) (lt_irrefl _)
          · have hdb' : d = b := Classical.byContradiction fun hne => U.disj_C hne (U.last_mem d) (h1 ▸ U.first_mem b)
            subst hdb'; have := U.dec _ _ hua; have := U.dec _ _ hub; omega
      · exact Classical.byContradiction fun hne => U.disj_C hne (U.first_mem a) (h ▸ U.first_mem b)
  have hd1 : Disjoint E_A (E_in ∪ E_lk) := disjoint_left.2 fun e ha h => by
    have hA := (mem_filter.1 ha).2
    rcases mem_union.1 h with hi | hl
    · obtain ⟨a, -, hi⟩ := mem_biUnion.1 hi
      obtain ⟨k, -, rfl⟩ := mem_image.1 hi
      exact U.out (List.getElem_mem _) (hA _ (Sym2.mem_mk_left _ _))
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hl
      have hm : U.e a false ∈ (match U.up a with | .inl p => s(p, U.e a false) | .inr b => s(U.e b true, U.e a false)) := by
        cases U.up a <;> exact Sym2.mem_mk_right _ _
      exact U.out (U.first_mem a) (hA _ hm)
  have hd2 : Disjoint E_in E_lk := disjoint_left.2 fun e hi hl => by
    obtain ⟨a, -, hi⟩ := mem_biUnion.1 hi
    obtain ⟨k, -, rfl⟩ := mem_image.1 hi
    obtain ⟨b, -, heq⟩ := mem_image.1 hl
    have hk' := k.2
    have hbf : U.e b false ∈ s((U.C a)[k.1]'(by omega), (U.C a)[k.1 + 1]'(by omega)) := by
      rw [← heq]; cases U.up b <;> exact Sym2.mem_mk_right _ _
    have hab : b = a := by
      rcases Sym2.mem_iff.1 hbf with h | h <;> exact Classical.byContradiction fun hne => U.disj_C hne (U.first_mem b) (h ▸ List.getElem_mem _)
    subst hab
    have hf0 : U.e b false = (U.C b)[0]'(by omega) := by obtain ⟨l, hl⟩ := U.xf b; simp [hl]
    have hnd : (U.C b).Nodup := by
      have htot : (∑ i, (U.C i : Multiset (Fin n)) + A.val).Nodup := U.verts ▸ univ.nodup
      have hsum := (Multiset.nodup_add.1 htot).1
      rw [sum_eq_add_sum_diff_singleton (mem_univ b)] at hsum
      exact (Multiset.nodup_add.1 hsum).1
    have hk0 : k.1 = 0 := by
      rcases Sym2.mem_iff.1 hbf with h | h
      · exact ((List.Nodup.getElem_inj_iff hnd).1 (hf0.symm.trans h)).symm
      · exfalso; have := (List.Nodup.getElem_inj_iff hnd).1 (hf0.symm.trans h); omega
    have h1_mem : (U.C b)[1]'(by omega) ∈ (match U.up b with | .inl p => s(p, U.e b false) | .inr c => s(U.e c true, U.e b false)) := by
      rw [heq]; convert Sym2.mem_mk_right ((U.C b)[k.1]'(by omega)) ((U.C b)[k.1 + 1]'(by omega)) using 2; simp [hk0]
    rcases hub : U.up b with p | c
    · rw [hub] at h1_mem
      rcases Sym2.mem_iff.1 h1_mem with h | h
      · exact U.out (List.getElem_mem _) (h ▸ (U.lkA b p hub).1)
      · have := (List.Nodup.getElem_inj_iff hnd).1 (h.trans hf0); omega
    · rw [hub] at h1_mem
      rcases Sym2.mem_iff.1 h1_mem with h | h
      · have hbc : b = c := Classical.byContradiction fun hne => U.disj_C hne (List.getElem_mem _) (h ▸ U.last_mem c)
        subst hbc; exact absurd (U.dec _ _ hub) (lt_irrefl _)
      · have := (List.Nodup.getElem_inj_iff hnd).1 (h.trans hf0); omega
  have hsum_U : ∑ a : X, ((U.C a).length - 1) + Fintype.card X = ∑ a : X, (U.C a).length := by
    rw [← card_univ, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by have := List.length_pos_of_mem (U.first_mem a); omega
  have htot_n : ∑ a : X, (U.C a).length + A.card = n := by
    have h1 := congrArg Multiset.card U.verts
    rw [Multiset.card_add, Multiset.card_sum] at h1
    simpa [Fintype.card_fin] using h1
  have hunion_eq : E_A ∪ (E_in ∪ E_lk) = G.edgeFinset := by
    refine eq_of_subset_of_card_le (union_subset hEA_sub (union_subset hE_in_sub hE_lk_sub)) ?_
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, hE_in_card, hE_lk_card, hsum_U]
    have hGcard : G.edgeFinset.card = n - 1 := by have := hG.card_edgeFinset; rw [Fintype.card_fin] at this; omega
    omega
  have hvw_mem : s(v, w) ∈ E_A ∪ (E_in ∪ E_lk) := by rw [hunion_eq]; exact SimpleGraph.mem_edgeFinset.2 hadj
  rcases mem_union.1 hvw_mem with hA | hU
  · exact .inl ⟨(mem_filter.1 hA).2 v (Sym2.mem_mk_left _ _), (mem_filter.1 hA).2 w (Sym2.mem_mk_right _ _)⟩
  rcases mem_union.1 hU with hi | hl
  · obtain ⟨a, -, hi⟩ := mem_biUnion.1 hi
    obtain ⟨k, -, heq⟩ := mem_image.1 hi
    have hv' : v ∈ s((U.C a)[k.1]'(by have := k.2; omega), (U.C a)[k.1 + 1]'(by have := k.2; omega)) := by
      rw [heq]; exact Sym2.mem_mk_left _ _
    have hw' : w ∈ s((U.C a)[k.1]'(by have := k.2; omega), (U.C a)[k.1 + 1]'(by have := k.2; omega)) := by
      rw [heq]; exact Sym2.mem_mk_right _ _
    refine .inr (.inl ⟨a, ?_, ?_⟩)
    · rcases Sym2.mem_iff.1 hv' with h | h <;> rw [h] <;> exact List.getElem_mem _
    · rcases Sym2.mem_iff.1 hw' with h | h <;> rw [h] <;> exact List.getElem_mem _
  · obtain ⟨a, -, heq⟩ := mem_image.1 hl
    rcases hua : U.up a with p | b
    · rw [hua] at heq; exact .inr (.inr (.inl ⟨a, p, hua, heq.symm⟩))
    · rw [hua] at heq; exact .inr (.inr (.inr ⟨a, b, hua, heq.symm⟩))

/-- Every edge between distinct units comes from `U.up`. -/
theorem USplit.edge_between {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {z : Fin n}
    (R : Prune.Rooted G z) {A : Finset (Fin n)} (hz : z ∈ A) (hcl : ∀ v ∈ A, v ≠ z → R.p v ∈ A)
    {X : Type} [Fintype X] (U : USplit G A X) {x y : X} {v w : Fin n}
    (hx : v ∈ U.C x) (hy : w ∈ U.C y) (hne : x ≠ y) (hadj : G.Adj v w) :
    U.up x = .inr y ∨ U.up y = .inr x := by
  rcases U.edge_classify hG R hz hcl hadj with ⟨hvA, -⟩ | ⟨a, hva, hwa⟩ | ⟨a, p, hua, heq⟩ | ⟨a, b, hua, heq⟩
  · exact absurd hvA (U.out hx)
  · have hax : a = x := Classical.byContradiction fun h => U.disj_C h hva hx
    have hay : a = y := Classical.byContradiction fun h => U.disj_C h hwa hy
    exact absurd (hax.symm.trans hay) hne
  · have hp : p ∈ s(v, w) := by rw [heq]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 hp with h | h
    · exact absurd (h ▸ (U.lkA a p hua).1) (U.out hx)
    · exact absurd (h ▸ (U.lkA a p hua).1) (U.out hy)
  · rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hbx : b = x := Classical.byContradiction fun h => U.disj_C h (U.last_mem b) (h1 ▸ hx)
      have hay : a = y := Classical.byContradiction fun h => U.disj_C h (U.first_mem a) (h2 ▸ hy)
      exact .inr (by rw [← hay, ← hbx]; exact hua)
    · have hby : b = y := Classical.byContradiction fun h => U.disj_C h (U.last_mem b) (h2 ▸ hy)
      have hax : a = x := Classical.byContradiction fun h => U.disj_C h (U.first_mem a) (h1 ▸ hx)
      exact .inl (by rw [← hax, ← hby]; exact hua)

/-- Every edge from `A` to a singleton unit `x` comes from `U.up x = .inl a`. -/
theorem USplit.up_of_sing_adj_A {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {z : Fin n}
    (R : Prune.Rooted G z) {A : Finset (Fin n)} (hz : z ∈ A) (hcl : ∀ v ∈ A, v ≠ z → R.p v ∈ A)
    {X : Type} [Fintype X] (U : USplit G A X) {x : X} {v a : Fin n}
    (hx : v ∈ U.C x) (ha : a ∈ A) (hadj : G.Adj a v) : U.up x = .inl a := by
  rcases U.edge_classify hG R hz hcl hadj with ⟨-, hvA⟩ | ⟨b, hab, -⟩ | ⟨b, p, hub, heq⟩ | ⟨b, c, hub, heq⟩
  · exact absurd hvA (U.out hx)
  · exact absurd ha (U.out hab)
  · rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hbx : b = x := Classical.byContradiction fun h => U.disj_C h (U.first_mem b) (h2 ▸ hx)
      rw [← hbx, h1]; exact hub
    · exact absurd (h1 ▸ ha) (U.out (U.first_mem b))
  · have : a ∈ s(U.e c true, U.e b false) := by rw [← heq]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 this with h | h
    · exact absurd (h ▸ ha) (U.out (U.last_mem c))
    · exact absurd (h ▸ ha) (U.out (U.first_mem b))

/-- Pick `8 * K_bun` forks from `Y_sub` avoiding `X_cut` and all neighbors of `X_cut`. -/
theorem exists_clean_bun {n R : ℕ} (hR : 66 ≤ R) {G : SimpleGraph (Fin n)}
    {A : Finset (Fin n)} {X : Type} [Fintype X] (U : USplit G A X)
    (hint : ∀ x u, u ∈ U.C x → u ≠ U.e x false → u ≠ U.e x true → ∀ w ∉ A, G.Adj u w → w ∈ U.C x)
    {Y_sub : Finset (Fin n)} (hYdeg : ∀ v ∈ Y_sub, G.degree v ≠ 2)
    (hYsep : ∀ v ∈ Y_sub, ∀ u ∈ Y_sub, u ≠ v → u ∉ ball G R {v})
    (fk : ∀ v ∈ Y_sub, ForkAt G v)
    (hsing : ∀ v (hv : v ∈ Y_sub) c, ∃ x, U.C x = [(fk v hv).fn c])
    (X_cut : Finset X) {K_bun : ℕ} (hsize : 8 * K_bun + 2 * X_cut.card ≤ Y_sub.card) :
    ∃ (bun_v : Fin K_bun × Fin 8 → Fin n) (hb : ∀ p, bun_v p ∈ Y_sub),
      Function.Injective bun_v ∧
      ∀ p c x, x ∈ X_cut → (fk (bun_v p) (hb p)).fn c ∉ U.C x ∧
        ∀ u ∈ U.C x, ¬ G.Adj ((fk (bun_v p) (hb p)).fn c) u := by
  let hit : Fin n → Prop := fun v =>
    ∃ hv : v ∈ Y_sub, ∃ x ∈ X_cut, ∃ c, (fk v hv).fn c ∈ U.C x ∨ ∃ u ∈ U.C x, G.Adj ((fk v hv).fn c) u
  have hhit := fork_hit_units hR U hint hYdeg hYsep fk hsing X_cut
  have hadd := filter_card_add_filter_neg_card_eq_card (s := Y_sub) hit
  let Y_clean := Y_sub.filter fun v => ¬ hit v
  have hcard : 8 * K_bun ≤ Y_clean.card := by
    change (Y_sub.filter hit).card + Y_clean.card = Y_sub.card at hadd
    change (Y_sub.filter hit).card ≤ 2 * X_cut.card at hhit
    omega
  obtain ⟨bv, hbv_inj, hbv_mem⟩ := exists_inj_finset (α := Fin K_bun × Fin 8) Y_clean (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]; exact hcard)
  refine ⟨bv, fun p => (mem_filter.1 (hbv_mem p)).1, hbv_inj, fun p c x hx => ?_⟩
  have hnh := (mem_filter.1 (hbv_mem p)).2
  exact ⟨fun hm => hnh ⟨(mem_filter.1 (hbv_mem p)).1, x, hx, c, .inl hm⟩,
    fun u hu hadj => hnh ⟨(mem_filter.1 (hbv_mem p)).1, x, hx, c, .inr ⟨u, hu, hadj⟩⟩⟩

/-- From `bun_v : Fin K_bun × Fin 8 → Fin n` and `fk`, recover `cu : Fin K_bun → FkC → X` and prove `cu2`, `be`, `bu`. -/
theorem fork_units_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {z : Fin n}
    (R : Prune.Rooted G z) {A : Finset (Fin n)} (hz : z ∈ A) (hcl : ∀ v ∈ A, v ≠ z → R.p v ∈ A)
    {X : Type} [Fintype X] (U : USplit G A X)
    {K_bun : ℕ} {Y_sub : Finset (Fin n)} (bun_v : Fin K_bun × Fin 8 → Fin n)
    (hb : ∀ p, bun_v p ∈ Y_sub) (hb_inj : Function.Injective bun_v)
    (fk : ∀ v ∈ Y_sub, ForkAt G v)
    (hsing : ∀ v (hv : v ∈ Y_sub) c, ∃ x, U.C x = [(fk v hv).fn c])
    (hdisj : ∀ v (hv : v ∈ Y_sub) v' (hv' : v' ∈ Y_sub), v ≠ v' → ∀ c c',
      (fk v hv).fn c ≠ (fk v' hv').fn c' ∧ ¬ G.Adj ((fk v hv).fn c) ((fk v' hv').fn c')) :
    ∃ cu : Fin K_bun → FkC → X,
      (∀ r c, U.C (cu r c) = [(fk (bun_v (r, c.1)) (hb (r, c.1))).fn c.2]) ∧
      (∀ r r' c c', cu r c = cu r' c' → r = r' ∧ c = c') ∧
      (∀ r e, U.up (cu r (fe1 e)) = .inr (cu r (fe2 e)) ∨ U.up (cu r (fe2 e)) = .inr (cu r (fe1 e))) ∧
      (∀ r r' c c', U.up (cu r c) = .inr (cu r' c') → r = r' ∧ ∃ e, (fe1 e = c ∧ fe2 e = c') ∨ (fe1 e = c' ∧ fe2 e = c)) := by
  let cu_fn : Fin K_bun → FkC → X := fun r c => (hsing (bun_v (r, c.1)) (hb (r, c.1)) c.2).choose
  have hC : ∀ r c, U.C (cu_fn r c) = [(fk (bun_v (r, c.1)) (hb (r, c.1))).fn c.2] :=
    fun r c => (hsing (bun_v (r, c.1)) (hb (r, c.1)) c.2).choose_spec
  have hmem : ∀ r c, (fk (bun_v (r, c.1)) (hb (r, c.1))).fn c.2 ∈ U.C (cu_fn r c) := fun r c => by
    rw [hC]; simp
  have hE : ∀ r c σ, U.e (cu_fn r c) σ = (fk (bun_v (r, c.1)) (hb (r, c.1))).fn c.2 := fun r c σ => by
    cases σ
    · obtain ⟨l, hl⟩ := U.xf (cu_fn r c); rw [hC] at hl; exact (List.cons.inj hl).1.symm
    · obtain ⟨l, hl⟩ := U.xl (cu_fn r c); rw [hC] at hl
      have := congrArg (fun l => l.getLast?) hl
      simpa using this.symm
  have hcu2 : ∀ r r' c c', cu_fn r c = cu_fn r' c' → r = r' ∧ c = c' := fun r r' c c' heq => by
    have hveq : (fk (bun_v (r, c.1)) (hb (r, c.1))).fn c.2 = (fk (bun_v (r', c'.1)) (hb (r', c'.1))).fn c'.2 := by
      have := hE r c false; rw [heq, hE] at this; exact this.symm
    have hp : (r, c.1) = (r', c'.1) := hb_inj (Classical.byContradiction fun hne =>
      (hdisj _ (hb (r, c.1)) _ (hb (r', c'.1)) hne c.2 c'.2).1 hveq)
    obtain ⟨rfl, hφ⟩ := Prod.mk.inj hp
    have h2 : c.2 = c'.2 := (fk (bun_v (r, c.1)) (hb (r, c.1))).inj (by
      have hc : c.1 = c'.1 := hφ
      cases c with | mk φ₁ a₁ => cases c' with | mk φ₂ a₂ => dsimp only at hc hveq; subst hc; exact hveq)
    exact ⟨rfl, Prod.ext hφ h2⟩
  refine ⟨cu_fn, hC, hcu2, fun r e => ?_, fun r r' c c' hup => ?_⟩
  · have hadj : G.Adj ((fk (bun_v (r, e.1)) (hb (r, e.1))).fn (fe1_1 e.2))
        ((fk (bun_v (r, e.1)) (hb (r, e.1))).fn (fe2_1 e.2)) := (fk (bun_v (r, e.1)) (hb (r, e.1))).adj e.2
    have h1 := fe1_eq e.1 e.2
    have h2 := fe2_eq e.1 e.2
    have hne : cu_fn r (fe1 e) ≠ cu_fn r (fe2 e) := fun eq => by
      have hc := (hcu2 r r _ _ eq).2
      rw [h1, h2] at hc
      exact hadj.ne (congrArg _ (congrArg Prod.snd hc))
    have hm1 : (fk (bun_v (r, e.1)) (hb (r, e.1))).fn (fe1_1 e.2) ∈ U.C (cu_fn r (fe1 e)) := by
      rw [h1]; exact hmem r (e.1, fe1_1 e.2)
    have hm2 : (fk (bun_v (r, e.1)) (hb (r, e.1))).fn (fe2_1 e.2) ∈ U.C (cu_fn r (fe2 e)) := by
      rw [h2]; exact hmem r (e.1, fe2_1 e.2)
    exact U.edge_between hG R hz hcl hm1 hm2 hne hadj
  · have hadj : G.Adj ((fk (bun_v (r', c'.1)) (hb (r', c'.1))).fn c'.2)
        ((fk (bun_v (r, c.1)) (hb (r, c.1))).fn c.2) := by
      have := U.lkX _ _ hup; rwa [hE, hE] at this
    have hp : (r, c.1) = (r', c'.1) := hb_inj (Classical.byContradiction fun hne =>
      (hdisj _ (hb (r', c'.1)) _ (hb (r, c.1)) (Ne.symm hne) c'.2 c.2).2 hadj)
    obtain ⟨rfl, hφ⟩ := Prod.mk.inj hp
    cases c with | mk φ₁ a₁ =>
    cases c' with | mk φ₂ a₂ =>
    dsimp only at hφ hadj
    subst hφ
    obtain ⟨e₁, he₁⟩ := (fk (bun_v (r, φ₁)) (hb (r, φ₁))).adj_iff hG hadj.symm
    exact ⟨rfl, (φ₁, e₁), by rw [fe1_eq, fe2_eq]; rcases he₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]⟩

end LargeTrees.LongChains
