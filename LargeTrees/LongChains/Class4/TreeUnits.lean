import LargeTrees.LongChains.Class4.UnitsAsRows
import LargeTrees.LongChains.Class4.UnitsAtBigVertices
import LargeTrees.LongChains.Tree.UnitFacts

/-!
# Class 4: the units of a tree with a start

`far`: the first site is the vertex `x` of the start (large degree); otherwise it is a unit. `Xx`: the exceptional vertices of Class 4, `D₀`: smallest degree that counts as high.
**`tree_in`**: a tree with a start splits into units with everything that `rows4` and `roles4` ask for: spikes, units `Xs` of high degree, the seed of the cut, reserved branches `res` of `x`, a leaf `x₁`, and the counts.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Units under the first site `x` of the start, without the spikes. -/
def Att4 {A : Finset (Fin n)} {ι : Type} [Fintype ι] (U : USplit G A ι) (x : Fin n) (far : Bool) {U₁ : ℕ} (su : Fin U₁ → ι) (i : ι) : Prop := far = true ∧ U.up i = .inl x ∧ ∀ j, i ≠ su j

/-- The units of a tree with a start. -/
structure TIn {A : Finset (Fin n)} {ι : Type} [Fintype ι] (U : USplit G A ι) (a₀ x : Fin n) (far : Bool) {U₁ : ℕ} (y sp : Fin U₁ → Fin n) (T W : ℕ) (x₀ x₁ y₁ : ι) (su : Fin U₁ → ι) (Xs seed res : Finset ι) : Prop where
  len : ∀ i, (U.C i).length = 1 ∨ (∃ d, 12 ≤ d ∧ 64*d ≤ W ∧ d % 8 = 4 ∧ (U.C i).length = 2*(2*d+1)) ∨ (T*(2*W+1) ≤ (U.C i).length ∧ (U.C i).length ≤ 3*(T*(2*W+1)))
  one : ∀ i, (U.C i).length ≠ 1 → ∃ y, U.up y = .inr i ∧ ∀ y', U.up y' = .inr i → y' = y
  tip : U.up x₀ = .inl a₀ ∧ T*(2*W+1) ≤ (U.C x₀).length ∧ ∀ i, U.up i = .inl a₀ → i = x₀
  spk : ∀ j, U.C (su j) = [sp j] ∧ U.up (su j) = .inl (y j)
  att : ∀ i, Att4 U x far su i → (U.C i).length = 1
  xs : ∀ i ∈ Xs, (U.C i).length = 1 ∧ (∀ j, U.up j = .inr i → (U.C j).length = 1) ∧ ∀ p, U.up i = .inr p → (U.C p).length = 1 ∧ (∀ j, U.up j = .inr p → (U.C j).length = 1) ∧ ∀ p', U.up p = .inr p' → (U.C p').length = 1
  xsu : ∀ i ∈ Xs, ∀ j, i ≠ su j
  near : far = false → ∀ i ∈ Xs, (∀ a, U.up i ≠ .inl a) ∧ ∀ j, U.up i ≠ .inr (su j)
  leaf : (U.C x₁).length = 1 ∧ (∀ i, U.up i ≠ .inr x₁) ∧ U.up x₁ = .inr y₁ ∧ x₁ ∉ seed ∧ x₁ ∉ res
  sd : x₀ ∈ seed ∧ (∀ j, su j ∈ seed) ∧ (∀ i j, U.up i = .inr (su j) → i ∈ seed) ∧ (∀ i a, U.up i = .inl a → ¬ Att4 U x far su i → i ∈ seed) ∧ Xs ⊆ seed
  br : Disjoint seed res ∧ ∀ i j, uPar U i = some j → (i ∈ res ↔ j ∈ res)

section first_parent
open RandomTree.Prune
variable {A : Finset (Fin n)} {ι : Type} [Fintype ι]

private theorem last_parent_mem (R : Rooted G z) (L : List (Fin n)) {v p w : Fin n}
    (hp : R.p v = p) (hn : (p :: v :: L).Nodup) (hPath : (v :: L).Chain' G.Adj)
    (hLast : (v :: L).getLast? = some w) : R.p w ∈ p :: v :: L := by
  induction L generalizing p v with
  | nil =>
    have h : v = w := by simpa using hLast
    simp [← h, hp]
  | cons u L ih =>
    obtain ⟨hu, hTail⟩ := List.chain'_cons.1 hPath
    have hpu : R.p u = v := (R.all hu).resolve_left fun h =>
      (List.nodup_cons.1 hn).1 (by simp [hp.symm.trans h])
    rw [List.getLast?_cons_cons] at hLast
    exact List.mem_cons_of_mem p (ih hpu (List.nodup_cons.1 hn).2 hTail hLast)

/-- A unit's link points to the actual rooted parent of its first vertex.
In particular a reserved branch forced to be a singleton has a contact
link to its supplying site, whether that site is in the start or in a unit. -/
theorem USplit.first_parent {z : Fin n} (R : Rooted G z) (hz : z ∈ A)
    (hClosed : ∀ v ∈ A, v ≠ z → R.p v ∈ A) (U : USplit G A ι) (x : ι) :
    R.p (U.e x false) = (U.up x).elim id (fun y => U.e y true) := by
  let before (y : ι) := (U.up y).elim id (fun w => U.e w true)
  have hNodup (y : ι) : (U.C y).Nodup := by
    have h : (∑ i, (U.C i : Multiset (Fin n)) + A.val).Nodup := U.verts ▸ univ.nodup
    have h := (Multiset.nodup_add.1 h).1
    rw [sum_eq_add_sum_diff_singleton (mem_univ y)] at h
    exact (Multiset.nodup_add.1 h).1
  have hParentNotMem (y : ι) : before y ∉ U.C y := by
    cases hy : U.up y with
    | inl v =>
      simpa only [before, hy, Sum.elim_inl, id_eq] using
        (fun hv => U.out hv (U.lkA y v hy).1 : v ∉ U.C y)
    | inr w =>
      have hne : w ≠ y := fun h => (ne_of_lt (U.dec y w hy)) (congrArg U.rk h)
      simpa only [before, hy, Sum.elim_inr] using
        (fun hv => U.disj_C hne (U.last_mem w) hv : U.e w true ∉ U.C y)
  have result (k : ℕ) : ∀ y, U.rk y = k → R.p (U.e y false) = before y := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro y hk
      cases hy : U.up y with
      | inl v =>
        rw [show before y = v by simp [before, hy]]
        obtain ⟨hvA, ha⟩ := U.lkA y v hy
        refine (R.all ha.symm).resolve_right ?_
        intro he
        have hvp : R.p v ∈ A := by
          by_cases hvz : v = z
          · simpa [hvz, R.top] using hz
          · exact hClosed v hvA hvz
        exact U.out (U.first_mem y) (he ▸ hvp)
      | inr w =>
        rw [show before y = U.e w true by simp [before, hy]]
        have hwy := U.dec y w hy
        have hw := ih (U.rk w) (hk ▸ hwy) w rfl
        have hLast : R.p (U.e w true) ∈ before w :: U.C w := by
          obtain ⟨L, hFirst⟩ := U.xf w
          obtain ⟨P, hEnd⟩ := U.xl w
          rw [hFirst]
          refine last_parent_mem R L hw ?_ ?_ ?_
          · rw [← hFirst]
            exact List.nodup_cons.2 ⟨hParentNotMem w, hNodup w⟩
          · rw [← hFirst]
            exact U.path w
          · rw [← hFirst, hEnd]
            simp
        refine (R.all (U.lkX y w hy).symm).resolve_right ?_
        intro he
        rw [he] at hLast
        rcases List.mem_cons.1 hLast with hb | hm
        · cases hwup : U.up w with
          | inl v =>
            have hv : U.e y false = v := by simpa [before, hwup] using hb
            exact U.out (U.first_mem y) (hv ▸ (U.lkA w v hwup).1)
          | inr a =>
            have ha : U.e y false = U.e a true := by simpa [before, hwup] using hb
            have hne : y ≠ a := fun h => (ne_of_gt ((U.dec w a hwup).trans hwy)) (congrArg U.rk h)
            exact U.disj_C hne (U.first_mem y) (ha ▸ U.last_mem a)
        · exact U.disj_C (fun h => (ne_of_gt hwy) (congrArg U.rk h)) (U.first_mem y) hm
  exact result (U.rk x) x rfl
end first_parent

section counts
variable {A : Finset (Fin n)} {ι : Type} [Fintype ι] (U : USplit G A ι)

/-- Units attached to a vertex of the start. -/
theorem USplit.kidsA_le (a : Fin n) : (univ.filter fun i => U.up i = .inl a).card ≤ G.degree a := by
  rw [← G.card_neighborFinset_eq_degree]
  exact card_le_card_of_injOn (fun i => U.e i false) (fun i hi => mem_coe.2 ((G.mem_neighborFinset _ _).2 (U.lkA i a (mem_filter.1 (mem_coe.1 hi)).2).2)) fun i _ j _ h =>
    by_contra fun hne => U.disj_C hne (U.first_mem i) (show U.e i false ∈ U.C j from (show U.e i false = U.e j false from h) ▸ U.first_mem j)

theorem USplit.eq_of_mem {i j : ι} {v : Fin n} (h : v ∈ U.C i) (h' : v ∈ U.C j) : i = j := by_contra fun hne => U.disj_C hne h h'

theorem USplit.last_sing {i : ι} {v : Fin n} (h : U.C i = [v]) : U.e i true = v := mem_singleton.1 (by simpa [h] using U.last_mem i)
theorem USplit.first_sing {i : ι} {v : Fin n} (h : U.C i = [v]) : U.e i false = v := mem_singleton.1 (by simpa [h] using U.first_mem i)
end counts

set_option maxHeartbeats 1600000 in
/-- **From a tree with a start to the input of `roles4`.** `τ`: tail of the degrees outside `Xx`. -/
theorem tree_in {T : ℕ} (hT : 1 ≤ T) : ∃ C₀ W₀ : ℕ, ∀ W ≥ W₀, ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, G.IsTree → ∀ {z : Fin n} (R : Prune.Rooted G z) {A Xx : Finset (Fin n)} {x a₀ : Fin n} {far : Bool} {U₁ N₁ Δ d D₀ J B L : ℕ} {y sp : Fin U₁ → Fin n} {w : ℕ → Fin n}, z ∈ A → (∀ v ∈ A, v ≠ z → R.p v ∈ A) → a₀ ∈ A →
    0 < U₁ → Function.Injective sp → (∀ i, y i ∈ A ∧ y i ≠ a₀ ∧ sp i ∉ A ∧ G.Adj (y i) (sp i)) → (A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u).card ≤ N₁ →
    ∑ v ∈ A.filter (fun v => v ≠ x ∧ G.degree v ≠ 2), G.degree v + ∑ i, G.degree (sp i) ≤ Δ → (far = true → ∀ i, y i = x) →
    (far = false → (∀ v ∈ A, G.degree v ≤ d) ∧ (∀ v ∈ A, ∀ u, G.Adj v u → G.degree u ≤ d) ∧ ∀ i u, G.Adj (sp i) u → G.degree u ≤ d) →
    w 0 = a₀ → Set.InjOn w (Set.Iic L) → (∀ k < L, G.Adj (w k) (w (k+1)) ∧ w (k+1) ∉ A ∧ G.degree (w (k+1)) = 2 ∧ G.degree (w k) = 2) → T*(2*W+1) + 5 ≤ L →
    3 ≤ D₀ → d < D₀ → 2 ≤ J → (far = true → U₁ + N₁ + 1 + B ≤ G.degree x) →
    ∃ (ι : Type) (_ : Fintype ι) (U : USplit G A ι) (x₀ x₁ y₁ : ι) (su : Fin U₁ → ι) (Xs seed res : Finset ι), TIn U a₀ x far y sp T W x₀ x₁ y₁ su Xs seed res ∧
      (univ.filter fun i => (U.C i).length < T*(2*W+1)).card ≤ C₀*(8*m G + 2*N₁ + 15*Xx.card + 3*U₁ + 6) ∧
      (far = true → B ≤ (res.filter (Att4 U x far su)).card) ∧
      seed.card ≤ U₁ + Δ + 2*N₁ + d + Xx.card ∧
      (far = true → res.card*(G.degree x - (U₁ + N₁ + 1 + B)) ≤ B*Fintype.card ι) ∧ (far = false → res = ∅) ∧
      (∀ i ∉ Xs, (univ.filter fun j => uPar U j = some i).card ≤ res.card + D₀ + Δ + J + tailMass G Xx J) ∧
      ∑ v ∈ Xx, G.degree v ≤ (univ.filter fun i => Att4 U x far su i ∨ ∃ j ∈ Xs, uPar U i = some j).card + (res.card + (D₀+1)*Xx.card + Δ + N₁ + U₁ + 1 + d) := by
  obtain ⟨C₀, W₀, h⟩ := units4 hT
  refine ⟨C₀, max W₀ 1, fun W hW1 {n G} hG {z} R {A Xx x a₀ far U₁ N₁ Δ d D₀ J B L y sp w} hz hcl ha hU hsp hy hK hΔ hfar hnear w0 inj path hL hD₀ hd hJ hB => ?_⟩
  have hW := (le_max_left _ _).trans hW1
  have hW1 := (le_max_right _ _).trans hW1
  obtain ⟨K, hKd⟩ : ∃ K, K = A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u := ⟨_, rfl⟩
  obtain ⟨Sp, hSp⟩ : ∃ Sp, Sp = univ.image sp := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Xx.filter fun v => D₀ ≤ G.degree v ∧ v ∉ A ∧ v ∉ Sp := ⟨_, rfl⟩
  have mY : ∀ v, v ∈ Y ↔ v ∈ Xx ∧ D₀ ≤ G.degree v ∧ v ∉ A ∧ v ∉ Sp := fun v => by rw [hYd, mem_filter]
  have mSp : ∀ j, sp j ∈ Sp := fun j => hSp ▸ mem_image_of_mem _ (mem_univ _)
  rw [← hKd] at hK
  obtain ⟨j₀, -⟩ : ∃ j₀ : Fin U₁, j₀.1 = 0 := ⟨⟨0, hU⟩, rfl⟩
  obtain ⟨ι, fι, U, u1, u2, u3, u4, -, x₀, u6, -, u7, u8⟩ := h W hW hG R (A := A) (K := K) (Y := Y) (Sp := Sp) (x := y j₀) (a₀ := a₀) (L := L) (w := w) hz hcl
    (fun v hv hp => by rw [hKd]; exact mem_filter.2 ⟨hp, .inr ⟨v, hv, (R.step v fun e => hv (e ▸ hz)).symm⟩⟩) ha (hy j₀).1 (hy j₀).2.1 (fun v hv => ((mY v).1 hv).2.2.1) (fun v hv => hD₀.trans ((mY v).1 hv).2.1)
    (fun s hs => by rw [hSp] at hs; obtain ⟨i, -, rfl⟩ := mem_image.1 hs; exact ⟨y i, (hy i).1, (hy i).2.1, (hy i).2.2.2⟩) w0 inj path hL
  have sg : ∀ i v, v ∈ U.C i → v ∈ Phi4 R A Y Sp (y j₀) → (U.C i).length = 1 := fun i v hv hp => by
    obtain ⟨i', h'⟩ := u3 v hp
    rw [U.eq_of_mem hv (show v ∈ U.C i' by simp [h']), h']; rfl
  have fA : far = true → x ∈ A ∧ x ≠ a₀ := fun h => hfar h j₀ ▸ ⟨(hy j₀).1, (hy j₀).2.1⟩
  -- spikes
  have hsu : ∀ j, ∃ i, U.C i = [sp j] := fun j => u3 _ (mem_phi4.2 ⟨.inr (.inl (mSp j)), (hy j).2.2.1⟩)
  choose su s1 using hsu
  have s2 : ∀ j, U.up (su j) = .inl (y j) := fun j => U.up_of_sing_adj_A hG R hz hcl (v := sp j) (by simp [s1 j]) (hy j).1 (hy j).2.2.2
  -- the forest
  have hr : ∀ i j, uPar U i = some j → U.rk j < U.rk i := fun i j h => U.dec i j (uPar_some.1 h)
  obtain ⟨t, t1, t2⟩ := top_ex (uPar U) U.rk hr ∅
  obtain ⟨att, hatt⟩ : ∃ att : ι → Prop, att = Att4 U x far su := ⟨_, rfl⟩
  have a0 : ∀ i, att i ↔ far = true ∧ U.up i = .inl x ∧ ∀ j, i ≠ su j := fun i => by rw [hatt]; rfl
  have a1 : ∀ i, att i → uPar U i = none := fun i h => uPar_none.2 ⟨_, ((a0 i).1 h).2.1⟩
  have dA : far = true → G.degree x ≤ (univ.filter att).card + U₁ + N₁ + 1 := fun hf => by
    have hx := (fA hf).1
    have e1 := U.kidsA_ge hG R hz hcl hx fun u hu hxu => u3 u (mem_phi4.2 ⟨.inr (.inr (.inl (by rw [hfar hf j₀]; exact hxu))), hu⟩)
    have e2 := deg_in_start hG R hcl hx
    rw [← hKd] at e2
    have e3 : (univ.filter fun i => U.up i = .inl x) ⊆ univ.filter att ∪ univ.image su := fun i hi => by
      by_cases h : ∃ j, i = su j
      · obtain ⟨j, rfl⟩ := h; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      · push_neg at h; exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, (a0 i).2 ⟨hf, (mem_filter.1 hi).2, h⟩⟩)
    have e4 := (card_le_card e3).trans (card_union_le _ _)
    have e5 : (univ.image su).card ≤ U₁ := card_image_le.trans (by simp)
    omega
  -- the reserved branches
  obtain ⟨res, r1, r2, r3, r4, r5⟩ : ∃ res : Finset ι, (∀ i j, uPar U i = some j → (i ∈ res ↔ j ∈ res)) ∧ (∀ i ∈ res, uPar U i = none → att i) ∧ (far = true → B ≤ (res.filter att).card) ∧
      (far = true → res.card*(G.degree x - (U₁ + N₁ + 1 + B)) ≤ B*Fintype.card ι) ∧ (far = false → res = ∅) := by
    cases hf : far
    · refine ⟨∅, fun _ _ _ => by simp, fun i h => absurd h (not_mem_empty i), fun h => absurd h (by simp), fun h => absurd h (by simp), fun _ => rfl⟩
    · have e1 := dA hf
      have e2 := hB hf
      have e : (univ.filter fun i => att i ∧ i ∉ (∅ : Finset ι)) = univ.filter att := filter_congr fun i _ => by simp
      obtain ⟨res, q1, q2, q3, q4⟩ := light_branches hr a1 ∅ (B := B) (by rw [e]; omega)
      rw [e] at q4
      exact ⟨res, q1, fun i hi hp => (q2 i hi hp).1, fun _ => q3, fun _ => le_trans (Nat.mul_le_mul_left _ (by omega)) q4, fun h => absurd h (by simp)⟩
  -- the seed
  obtain ⟨Xs, hXs⟩ : ∃ Xs, Xs = (univ.filter fun i => ∃ v ∈ Y, U.C i = [v]) \ res := ⟨_, rfl⟩
  have mX : ∀ i, i ∈ Xs ↔ (∃ v ∈ Y, U.C i = [v]) ∧ i ∉ res := fun i => by rw [hXs, mem_sdiff, mem_filter]; simp
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = univ.filter fun i => ∃ a, U.up i = .inl a ∧ (a ≠ x ∨ far = false) := ⟨_, rfl⟩
  have mS : ∀ i, i ∈ S₁ ↔ ∃ a, U.up i = .inl a ∧ (a ≠ x ∨ far = false) := fun i => by rw [hS₁, mem_filter]; simp
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = univ.biUnion fun j => univ.filter fun i => U.up i = .inr (su j) := ⟨_, rfl⟩
  have mS2 : ∀ i, i ∈ S₂ ↔ ∃ j, U.up i = .inr (su j) := fun i => by rw [hS₂, mem_biUnion]; simp
  obtain ⟨seed, hseed⟩ : ∃ seed, seed = univ.image su ∪ S₂ ∪ S₁ ∪ Xs := ⟨_, rfl⟩
  have mD : ∀ i, i ∈ seed ↔ (∃ j, su j = i) ∨ (∃ j, U.up i = .inr (su j)) ∨ (∃ a, U.up i = .inl a ∧ (a ≠ x ∨ far = false)) ∨ i ∈ Xs := fun i => by
    rw [hseed, mem_union, mem_union, mem_union, mem_image, mS2, mS]; simp [or_assoc]
  have nsu : ∀ j, su j ∉ res := fun j h => ((a0 _).1 (r2 _ h (uPar_none.2 ⟨_, s2 j⟩))).2.2 j rfl
  have x0S : ∃ a, U.up x₀ = .inl a ∧ (a ≠ x ∨ far = false) := ⟨a₀, u6, by
    cases hf : far
    · exact .inr rfl
    · exact .inl (fA hf).2.symm⟩
  have nS1 : ∀ i, (∃ a, U.up i = .inl a ∧ (a ≠ x ∨ far = false)) → i ∉ res := by
    rintro i ⟨a, h1, h2⟩ h
    obtain ⟨k1, k2, -⟩ := (a0 _).1 (r2 _ h (uPar_none.2 ⟨_, h1⟩))
    rcases h2 with h2 | h2
    · exact h2 (Sum.inl.inj (h1.symm.trans k2))
    · rw [k1] at h2; cases h2
  -- a leaf
  obtain ⟨y₀, hy₀, -⟩ := u2 x₀ (by
    have : 1*(2*1+1) ≤ T*(2*W+1) := Nat.mul_le_mul hT (by omega)
    omega)
  obtain ⟨x₁, y₁, l1, l2, l3, l4⟩ := unit_leaf_below hr (uPar_some.2 hy₀)
  have x1s : x₁ ∉ seed := fun h => by
    rcases (mD _).1 h with ⟨j, h⟩ | ⟨j, h⟩ | ⟨a, h, -⟩ | h
    · have := uPar_none.2 ⟨_, s2 j⟩; rw [h, l1] at this; cases this
    · have e1 := (l4 (univ.filter fun i => t i = x₀) fun i i' hi => by simp only [mem_filter, mem_univ, true_and]; rw [t2 i i' hi (not_mem_empty _)]).2
        (mem_filter.2 ⟨mem_univ _, t1 _ fun i hi => by rw [uPar_none.2 ⟨_, u6⟩] at hi; cases hi⟩)
      have e2 := t2 x₁ _ (uPar_some.2 h) (not_mem_empty _)
      rw [(mem_filter.1 e1).2, t1 (su j) fun i hi => by rw [uPar_none.2 ⟨_, s2 j⟩] at hi; cases hi] at e2
      exact (hy j).2.1 (Sum.inl.inj ((s2 j).symm.trans (e2 ▸ u6)))
    · rw [uPar_none.2 ⟨_, h⟩] at l1; cases l1
    · obtain ⟨v, hv, hC⟩ := ((mX _).1 h).1
      have e1 := U.kids_ge hG R hz hcl hC
      rw [filter_eq_empty_iff.2 fun i _ hi => l2 i (uPar_some.2 hi), card_empty] at e1
      have := ((mY v).1 hv).2.1; omega
  have x1r : x₁ ∉ res := fun h => nS1 x₀ x0S ((l4 res r1).1 h)
  -- units of high degree
  have xv : ∀ i v, U.C i = [v] → (∀ j, U.up j = .inr i → G.Adj v (U.e j false)) ∧ ∀ p, U.up i = .inr p → R.p v = U.e p true ∧ G.Adj (U.e p true) v := fun i v hC => by
    refine ⟨fun j h => U.last_sing hC ▸ U.lkX j i h, fun p h => ?_⟩
    have e1 := U.first_parent R hz hcl i
    rw [h, U.first_sing hC] at e1
    exact ⟨e1, U.first_sing hC ▸ U.lkX i p h⟩
  have T0 : TIn U a₀ x far y sp T W x₀ x₁ y₁ su Xs seed res := by
    refine ⟨u1, u2, ⟨u6, u7, u8⟩, fun j => ⟨s1 j, s2 j⟩, fun i h => ?_, fun i h => ?_, fun i h j e => ?_, fun hf i h => ?_, ⟨?_, fun i hi => l2 i (uPar_some.2 hi), uPar_some.1 l1, x1s, x1r⟩,
      ⟨(mD _).2 (.inr (.inr (.inl x0S))), fun j => (mD _).2 (.inl ⟨j, rfl⟩), fun i j h => (mD _).2 (.inr (.inl ⟨j, h⟩)), fun i a h h' => ?_, fun i h => (mD _).2 (.inr (.inr (.inr h)))⟩, ?_, r1⟩
    · exact sg i _ (U.first_mem i) (mem_phi4.2 ⟨.inr (.inr (.inl (by rw [hfar h.1 j₀]; exact (U.lkA i x h.2.1).2))), U.out (U.first_mem i)⟩)
    · obtain ⟨v, hv, hC⟩ := ((mX _).1 h).1
      refine ⟨by rw [hC]; rfl, fun j hj => sg j _ (U.first_mem j) (mem_phi4.2 ⟨.inr (.inr (.inr (.inl ⟨v, hv, (xv i v hC).1 j hj⟩))), U.out (U.first_mem j)⟩), fun p hp => ?_⟩
      obtain ⟨e1, e2⟩ := (xv i v hC).2 p hp
      have e3 := U.out (U.last_mem p)
      have lp : (U.C p).length = 1 := sg p _ (U.last_mem p) (mem_phi4.2 ⟨.inr (.inr (.inr (.inl ⟨v, hv, e2.symm⟩))), e3⟩)
      have hp' : U.C p = [U.e p true] := by
        obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 lp
        rw [U.last_sing hc]; exact hc
      refine ⟨lp, fun j hj => sg j _ (U.first_mem j) (mem_phi4.2 ⟨.inr (.inr (.inr (.inr ⟨v, hv, by rw [e1]; exact e3, by rw [e1]; exact U.lkX j p hj⟩))), U.out (U.first_mem j)⟩), fun p' hp'' => ?_⟩
      exact sg p' _ (U.last_mem p') (mem_phi4.2 ⟨.inr (.inr (.inr (.inr ⟨v, hv, by rw [e1]; exact e3, by rw [e1]; exact ((xv p _ hp').2 p' hp'').2.symm⟩))), U.out (U.last_mem p')⟩)
    · obtain ⟨v, hv, hC⟩ := ((mX _).1 h).1
      have := s1 j; rw [← e, hC] at this
      exact ((mY v).1 hv).2.2.2 ((List.singleton_inj.1 this).symm ▸ mSp j)
    · obtain ⟨v, hv, hC⟩ := ((mX _).1 h).1
      obtain ⟨-, n2, n3⟩ := hnear hf
      have e1 := ((mY v).1 hv).2.1
      refine ⟨fun a hi => ?_, fun j hj => ?_⟩
      · obtain ⟨e2, e3⟩ := U.lkA i a hi
        have := n2 a e2 _ e3; rw [U.first_sing hC] at this; omega
      · have := n3 j v (by have := ((xv i v hC).2 _ hj).2; rwa [U.last_sing (s1 j)] at this); omega
    · by_contra hne
      obtain ⟨i, hi, -⟩ := u2 x₁ hne
      exact l2 i (uPar_some.2 hi)
    · by_cases h1 : a ≠ x ∨ far = false
      · exact (mD _).2 (.inr (.inr (.inl ⟨a, h, h1⟩)))
      · push_neg at h1
        have h2 : ¬ ∀ j, i ≠ su j := fun h2 => h' ⟨by simpa using h1.2, h1.1 ▸ h, h2⟩
        push_neg at h2
        obtain ⟨j, rfl⟩ := h2; exact (mD _).2 (.inl ⟨j, rfl⟩)
    · refine disjoint_left.2 fun i h h' => ?_
      rcases (mD _).1 h with ⟨j, rfl⟩ | ⟨j, h⟩ | h | h
      · exact nsu j h'
      · exact nsu j ((r1 i _ (uPar_some.2 h)).1 h')
      · exact nS1 i h h'
      · exact ((mX _).1 h).2 h'
  -- counts
  have cXs : (univ.filter fun i => ∃ v ∈ Y, U.C i = [v]).card ≤ Y.card := card_le_card_of_injOn (fun i => U.e i true) (fun i hi => by
    obtain ⟨v, hv, hC⟩ := (mem_filter.1 (mem_coe.1 hi)).2; exact mem_coe.2 (show U.e i true ∈ Y from U.last_sing hC ▸ hv)) fun i _ j _ h => U.e_true_inj h
  have cY : Y.card ≤ Xx.card := hYd ▸ card_filter_le _ _
  have cSp : Sp.card ≤ U₁ := hSp ▸ card_image_le.trans (by simp)
  have hKx : ∑ a ∈ K.filter (· ≠ x), G.degree a ≤ ∑ v ∈ A.filter (fun v => v ≠ x ∧ G.degree v ≠ 2), G.degree v + 2*N₁ := by
    rw [← sum_filter_add_sum_filter_not (K.filter (· ≠ x)) (fun a => G.degree a ≠ 2)]
    refine Nat.add_le_add (sum_le_sum_of_subset fun v hv => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hv; obtain ⟨h1, h3⟩ := mem_filter.1 h1
      exact mem_filter.2 ⟨(mem_filter.1 (hKd ▸ h1)).1, h3, h2⟩
    · refine (sum_le_card_nsmul _ _ 2 fun v hv => (not_not.1 (mem_filter.1 hv).2).le).trans ?_
      rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (((card_filter_le _ _).trans (card_filter_le _ _)).trans hK)
  have cS1 : S₁.card ≤ ∑ v ∈ A.filter (fun v => v ≠ x ∧ G.degree v ≠ 2), G.degree v + 2*N₁ + d := by
    have e1 : S₁ ⊆ (K.filter fun a => a ≠ x ∨ far = false).biUnion fun a => univ.filter fun i => U.up i = .inl a := fun i hi => by
      obtain ⟨a, h1, h2⟩ := (mS i).1 hi
      obtain ⟨h3, h4⟩ := U.lkA i a h1
      exact mem_biUnion.2 ⟨a, mem_filter.2 ⟨hKd ▸ mem_filter.2 ⟨h3, .inr ⟨_, U.out (U.first_mem i), h4⟩⟩, h2⟩, mem_filter.2 ⟨mem_univ _, h1⟩⟩
    refine (card_le_card e1).trans (card_biUnion_le.trans ((sum_le_sum fun a _ => U.kidsA_le a).trans ?_))
    cases hf : far
    · rw [filter_true_of_mem fun _ _ => .inr rfl, ← sum_filter_add_sum_filter_not K (· ≠ x)]
      refine Nat.add_le_add hKx ?_
      have e2 : (K.filter fun a => ¬ a ≠ x) ⊆ {x} := fun a ha => mem_singleton.2 (not_not.1 (mem_filter.1 ha).2)
      rcases subset_singleton_iff.1 e2 with e2 | e2
      · rw [e2]; simp
      · rw [e2, sum_singleton]
        have : x ∈ K.filter fun a => ¬ a ≠ x := e2 ▸ mem_singleton_self x
        exact (hnear hf).1 x (mem_filter.1 (hKd ▸ (mem_filter.1 this).1)).1
    · simp only [Bool.true_eq_false, or_false]; omega
  have cS2 : S₂.card ≤ ∑ j, G.degree (sp j) := by
    rw [hS₂]
    exact card_biUnion_le.trans (sum_le_sum fun j _ => (U.parent_deg (su j)).trans (by rw [U.last_sing (s1 j)]))
  refine ⟨ι, fι, U, x₀, x₁, y₁, su, Xs, seed, res, T0, u4.trans (Nat.mul_le_mul_left _ (by omega)), by rw [← hatt]; exact r3, ?_, r4, r5, fun i hi => ?_, ?_⟩
  · have e1 : Xs.card ≤ Y.card := by rw [hXs]; exact (card_le_card sdiff_subset).trans cXs
    have e2 : (univ.image su).card ≤ U₁ := card_image_le.trans (by simp)
    have e3 := card_union_le (univ.image su ∪ S₂ ∪ S₁) Xs
    have e4 := card_union_le (univ.image su ∪ S₂) S₁
    have e5 := card_union_le (univ.image su) S₂
    rw [hseed]
    linarith only [e1, e2, e3, e4, e5, cS1, cS2, cY, hΔ]
  · by_cases hir : i ∈ res
    · have := card_le_card (s := univ.filter fun j => uPar U j = some i) (t := res) fun j hj => (r1 j i (mem_filter.1 hj).2).2 hir
      omega
    · have e1 : (univ.filter fun j => uPar U j = some i).card ≤ G.degree (U.e i true) := by
        rw [filter_congr fun j _ => uPar_some]; exact U.parent_deg i
      have e2 := U.out (U.last_mem i)
      refine e1.trans ?_
      by_cases h1 : U.e i true ∈ Xx
      · by_cases h2 : D₀ ≤ G.degree (U.e i true)
        · by_cases h3 : U.e i true ∈ Sp
          · obtain ⟨j, -, h4⟩ := mem_image.1 (hSp ▸ h3)
            have h5 : G.degree (sp j) ≤ ∑ j, G.degree (sp j) := single_le_sum (f := fun j => G.degree (sp j)) (fun _ _ => Nat.zero_le _) (mem_univ j)
            rw [h4] at h5
            have h6 := (Nat.le_add_left _ _).trans hΔ
            exact h5.trans (h6.trans (by omega))
          · exfalso
            have h4 : U.e i true ∈ Y := (mY _).2 ⟨h1, h2, e2, h3⟩
            obtain ⟨i', h5⟩ := u3 _ (mem_phi4.2 ⟨.inl h4, e2⟩)
            have h6 : i = i' := U.eq_of_mem (U.last_mem i) (by rw [h5]; simp)
            exact hi ((mX i).2 ⟨⟨_, h4, h6 ▸ h5⟩, hir⟩)
        · omega
      · by_cases h2 : G.degree (U.e i true) ≤ J
        · omega
        · have := single_le_sum (f := fun v => G.degree v) (fun _ _ => Nat.zero_le _) (show U.e i true ∈ univ.filter fun v => v ∉ Xx ∧ G.degree v ≠ 2 ∧ J < G.degree v from mem_filter.2 ⟨mem_univ _, h1, by omega, by omega⟩)
          unfold tailMass
          have : G.degree (U.e i true) ≤ ∑ v ∈ univ.filter (fun v => v ∉ Xx ∧ G.degree v ≠ 2 ∧ J < G.degree v), G.degree v := this
          omega
  · have su2 : ∀ s s' : Finset (Fin n), ∑ v ∈ s ∪ s', G.degree v ≤ ∑ v ∈ s, G.degree v + ∑ v ∈ s', G.degree v := fun s s' => by rw [← sum_union_inter]; exact Nat.le_add_right _ _
    -- the vertices that give no unit in `Xs`
    have e1 : Xx ⊆ Y ∪ ((Xx.filter fun v => G.degree v < D₀) ∪ (A.filter (fun v => v ≠ x ∧ G.degree v ≠ 2) ∪ (({x} : Finset (Fin n)).filter (· ∈ A) ∪ Sp))) := fun v hv => by
      simp only [mem_union, mem_filter, mem_singleton, mY]
      by_cases h1 : G.degree v < D₀
      · exact .inr (.inl ⟨hv, h1⟩)
      by_cases h2 : v ∈ Sp
      · exact .inr (.inr (.inr (.inr h2)))
      by_cases h3 : v ∈ A
      · by_cases h4 : v = x
        · exact .inr (.inr (.inr (.inl ⟨h4, h3⟩)))
        · exact .inr (.inr (.inl ⟨h3, h4, by omega⟩))
      · exact .inl ⟨hv, by omega, h3, h2⟩
    have e2 := (sum_le_sum_of_subset (f := fun v => G.degree v) e1).trans ((su2 _ _).trans (Nat.add_le_add_left ((su2 _ _).trans (Nat.add_le_add_left ((su2 _ _).trans (Nat.add_le_add_left (su2 _ _) _)) _)) _))
    have e3 : ∑ v ∈ Xx.filter (fun v => G.degree v < D₀), G.degree v ≤ D₀*Xx.card := by
      refine (sum_le_card_nsmul _ _ D₀ fun v hv => (mem_filter.1 hv).2.le).trans ?_
      rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (card_filter_le _ _)
    have e4 : ∑ v ∈ ({x} : Finset (Fin n)).filter (· ∈ A), G.degree v ≤ (univ.filter att).card + U₁ + N₁ + 1 + d := by
      rw [filter_singleton]; split_ifs with h1
      · rw [sum_singleton]
        cases hf : far
        · have := (hnear hf).1 x h1; omega
        · have := dA hf; omega
      · simp
    have e5 : ∑ v ∈ Sp, G.degree v = ∑ j, G.degree (sp j) := by rw [hSp]; exact sum_image fun i _ j _ h => hsp h
    -- the units of high degree
    obtain ⟨X', hX'⟩ : ∃ X' : Finset ι, X' = univ.filter fun i => ∃ v ∈ Y, U.C i = [v] := ⟨_, rfl⟩
    have e6 : ∑ v ∈ Y, G.degree v ≤ ∑ i ∈ X', ((univ.filter fun j => U.up j = .inr i).card + 1) := by
      have h1 : Y = X'.image fun i => U.e i true := by
        ext v; rw [mem_image]; constructor
        · intro hv
          obtain ⟨i, hi⟩ := u3 v (mem_phi4.2 ⟨.inl hv, ((mY v).1 hv).2.2.1⟩)
          exact ⟨i, hX' ▸ mem_filter.2 ⟨mem_univ _, v, hv, hi⟩, U.last_sing hi⟩
        · rintro ⟨i, hi, rfl⟩
          obtain ⟨v, hv, hC⟩ := (mem_filter.1 (hX' ▸ hi)).2
          rw [U.last_sing hC]; exact hv
      rw [h1, sum_image fun i _ j _ h => U.e_true_inj h]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨v, hv, hC⟩ := (mem_filter.1 (hX' ▸ hi)).2
      rw [U.last_sing hC]; exact U.kids_ge hG R hz hcl hC
    have e7 : ∑ i ∈ X', (univ.filter fun j => U.up j = .inr i).card = (X'.biUnion fun i => univ.filter fun j => U.up j = .inr i).card :=
      (card_biUnion fun i _ i' _ hne => disjoint_left.2 fun j h h' => hne (Sum.inr.inj ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2))).symm
    have e8 : (X'.biUnion fun i => univ.filter fun j => U.up j = .inr i) ⊆ (univ.filter fun i => ∃ j ∈ Xs, uPar U i = some j) ∪ res := fun j hj => by
      obtain ⟨i, h1, h2⟩ := mem_biUnion.1 hj
      have h2 := uPar_some.2 (mem_filter.1 h2).2
      by_cases h3 : i ∈ res
      · exact mem_union_right _ ((r1 j i h2).2 h3)
      · rw [hX'] at h1; exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, i, (mX i).2 ⟨(mem_filter.1 h1).2, h3⟩, h2⟩)
    have e9 := (card_le_card e8).trans (card_union_le _ _)
    have e10 : (univ.filter att).card + (univ.filter fun i => ∃ j ∈ Xs, uPar U i = some j).card = (univ.filter fun i => att i ∨ ∃ j ∈ Xs, uPar U i = some j).card := by
      rw [filter_or, card_union_of_disjoint]
      exact disjoint_left.2 fun i h h' => by
        obtain ⟨j, -, h2⟩ := (mem_filter.1 h').2
        rw [a1 i (mem_filter.1 h).2] at h2; cases h2
    rw [sum_add_distrib, e7, sum_const, smul_eq_mul, mul_one] at e6
    have e11 : X'.card ≤ Xx.card := by rw [hX']; exact cXs.trans cY
    have e12 : (D₀+1)*Xx.card = D₀*Xx.card + Xx.card := by ring
    rw [← hatt, e12]
    omega

end LargeTrees.LongChains
