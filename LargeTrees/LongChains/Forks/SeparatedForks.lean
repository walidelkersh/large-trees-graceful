import LargeTrees.LongChains.Boundary.ForkBundle
import LargeTrees.LongChains.Forks.InTree
import LargeTrees.LongChains.Tree.SeparatedCentres
import LargeTrees.LongChains.Tree.Units

/-!
# Class 3: well-separated 66-vertex forks in the tree

From `spread_supply` and `exists_fork`, we extract vertices `Y` at skeleton distance `> R` (`R ≥ 140`) with degree `≤ Δ` on their `R`-balls, each carrying an induced 66-vertex fork `ForkAt` indexed by `Fk1 = Fin 33 ⊕ (Fin 32 ⊕ Unit)` matching `fkb`.
- `fork_drop_A65`: at most `A.card` elements of `Y` lie within graph distance `65` of `A`.
- `ForkAt.avoid_path65`: a fork at distance `> 65` from `w' 0` avoids a degree-2 path `w'` (with 33 steps of slack).
- `fork_hit_units`: at most `2 * S.card` elements of `Y` have a fork vertex or neighbour in a unit of `S`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph
open scoped Classical

abbrev Fk1 : Type := Fin 33 ⊕ (Fin 32 ⊕ Unit)
abbrev FkE1 : Type := Fin 32 ⊕ (Fin 32 ⊕ Unit)

/-- Second arm index in one fork. -/
def armB1 (i : ℕ) (h : i ≤ 32) : Fk1 :=
  if i = 0 then .inl 0 else .inr (.inl ⟨i - 1, by omega⟩)

/-- Endpoints of edges in one 66-vertex fork. -/
def fe1_1 : FkE1 → Fk1
  | .inl i => .inl i.castSucc
  | .inr (.inl i) => armB1 i i.2.le
  | .inr (.inr _) => .inl 0

def fe2_1 : FkE1 → Fk1
  | .inl i => .inl i.succ
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr _) => .inr (.inr ())

theorem fe1_eq (φ : Fin 8) (e : FkE1) : fe1 (φ, e) = (φ, fe1_1 e) := by
  rcases e with i | i | ⟨⟩
  · rfl
  · simp only [fe1, fe1_1, armB, armB1]
    split_ifs <;> rfl
  · rfl

theorem fe2_eq (φ : Fin 8) (e : FkE1) : fe2 (φ, e) = (φ, fe2_1 e) := by
  rcases e with i | i | ⟨⟩ <;> rfl

/-- Graph walk along an `Arm` (up to `i ≤ r`). -/
def armToWalk {n : ℕ} {G : SimpleGraph (Fin n)} (f : ℕ → Fin n) :
    ∀ k : ℕ, (∀ i < k, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f k)
  | 0, _ => .nil
  | k + 1, h => (armToWalk f k (fun i hi => h i (Nat.lt_succ_of_lt hi))).concat (h k (Nat.lt_succ_self k))

theorem armToWalk_len {n : ℕ} {G : SimpleGraph (Fin n)} (f : ℕ → Fin n) :
    ∀ k (h : ∀ i < k, G.Adj (f i) (f (i + 1))), (armToWalk f k h).length = k
  | 0, _ => rfl
  | k + 1, h => by
    change ((armToWalk f k _).concat _).length = k + 1
    rw [Walk.length_concat, armToWalk_len]

/-- A 66-vertex fork at `v` inside `G`. -/
structure ForkAt {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) where
  fn : Fk1 → Fin n
  root : fn (.inl 0) = v
  inj : Function.Injective fn
  adj : ∀ e : FkE1, G.Adj (fn (fe1_1 e)) (fn (fe2_1 e))
  dist : ∀ c : Fk1, ∃ p : G.Walk v (fn c), p.length ≤ 32

/-- Any edge between two vertices of a `ForkAt` inside a tree is one of the 65 fork edges. -/
theorem ForkAt.adj_iff {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {v : Fin n}
    (fk : ForkAt G v) {c c' : Fk1} (h : G.Adj (fk.fn c) (fk.fn c')) :
    ∃ e : FkE1, (fe1_1 e = c ∧ fe2_1 e = c') ∨ (fe1_1 e = c' ∧ fe2_1 e = c) := by
  let hasE : Fk1 → Fk1 → Prop := fun a b =>
    ∃ e : FkE1, (fe1_1 e = a ∧ fe2_1 e = b) ∨ (fe1_1 e = b ∧ fe2_1 e = a)
  let par1 : Fk1 → Option Fk1 := fun a => match a with
    | .inl ⟨0, _⟩ => none
    | .inl ⟨i + 1, hi⟩ => some (.inl ⟨i, by omega⟩)
    | .inr (.inl ⟨0, _⟩) => some (.inl 0)
    | .inr (.inl ⟨i + 1, hi⟩) => some (.inr (.inl ⟨i, by omega⟩))
    | .inr (.inr ()) => some (.inl 0)
  have parE : ∀ a b, par1 a = some b → hasE b a := fun a b h => by
    rcases a with ⟨_ | i, hi⟩ | ⟨⟨_ | i, hi⟩ | ⟨⟩⟩
    · cases h
    · cases h; exact ⟨.inl ⟨i, by omega⟩, .inl ⟨rfl, rfl⟩⟩
    · cases h; exact ⟨.inr (.inl ⟨0, by norm_num⟩), .inl ⟨rfl, rfl⟩⟩
    · cases h; refine ⟨.inr (.inl ⟨i + 1, by omega⟩), .inl ⟨?_, rfl⟩⟩
      unfold fe1_1 armB1; simp
    · cases h; exact ⟨.inr (.inr ()), .inl ⟨rfl, rfl⟩⟩
  let d1 : Fk1 → ℕ := fun a => match a with
    | .inl i => i.1
    | .inr (.inl i) => i.1 + 1
    | .inr (.inr ()) => 1
  have dlt : ∀ a b, par1 a = some b → d1 b < d1 a := fun a b h => by
    rcases a with ⟨_ | i, hi⟩ | ⟨⟨_ | i, hi⟩ | ⟨⟩⟩
    · cases h
    · cases h; show i < i + 1; omega
    · cases h; show 0 < 1; omega
    · cases h; show i + 1 < i + 2; omega
    · cases h; show 0 < 1; omega
  let H : SimpleGraph Fk1 :=
    { Adj := hasE
      symm := fun a b ⟨e, he⟩ => ⟨e, he.symm⟩
      loopless := fun a ⟨e, he⟩ => by
        have ne : fe1_1 e ≠ fe2_1 e := by
          rcases e with i | ⟨_ | i, hi⟩ | ⟨⟩
          · intro h1; simp only [fe1_1, fe2_1, Sum.inl.injEq, Fin.ext_iff] at h1; change i.1 = i.1 + 1 at h1; omega
          · intro h1; simp [fe1_1, fe2_1, armB1] at h1
          · intro h1; simp only [fe1_1, fe2_1, armB1, Nat.succ_ne_zero, if_false, Sum.inr.injEq,
              Sum.inl.injEq, Fin.ext_iff] at h1; omega
          · intro h1; simp [fe1_1, fe2_1] at h1
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ne (h1.trans h2.symm) }
  have hconn : H.Connected := by
    have reach : ∀ k a, d1 a ≤ k → H.Reachable a (.inl 0) := by
      intro k
      induction k with
      | zero =>
        intro a ha
        rcases a with ⟨_ | i, hi⟩ | ⟨i | ⟨⟩⟩ <;> simp [d1] at ha
        exact .refl _
      | succ k ih =>
        intro a ha
        rcases hp : par1 a with _ | b
        · rcases a with ⟨_ | i, hi⟩ | ⟨⟨_ | i, hi⟩ | ⟨⟩⟩ <;> simp [par1] at hp
          exact .refl _
        · have h1 : H.Adj a b := by
            obtain ⟨e, he⟩ := parE a b hp
            exact ⟨e, he.symm⟩
          exact (Walk.cons h1 .nil).reachable.trans (ih b (by have := dlt a b hp; omega))
    exact ⟨fun a b => (reach (d1 a) a le_rfl).trans (reach (d1 b) b le_rfl).symm⟩
  obtain ⟨p, hp⟩ := (hconn c c').exists_isPath
  have hmap : ∀ {a b : Fk1}, H.Adj a b → G.Adj (fk.fn a) (fk.fn b) := fun ⟨e, he⟩ => by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fk.adj e
    · exact (fk.adj e).symm
  let q : G.Walk (fk.fn c) (fk.fn c') := p.map ⟨fk.fn, hmap⟩
  have hqp : q.IsPath := by
    rw [Walk.isPath_def]
    show (p.map ⟨fk.fn, hmap⟩).support.Nodup
    rw [Walk.support_map]
    exact hp.support_nodup.map fk.inj
  have heq : q = Walk.cons h .nil :=
    Subtype.ext_iff.1 (hG.IsAcyclic.path_unique ⟨q, hqp⟩ ⟨Walk.cons h .nil, Walk.IsPath.of_adj h⟩)
  have hlen : p.length = 1 := by
    have := congrArg Walk.length heq
    rw [Walk.length_map] at this
    exact this
  cases p with
  | nil => simp at hlen
  | cons hadj rest =>
    cases rest with
    | nil => exact hadj
    | cons _ _ => simp at hlen

/-- Build a `ForkAt G v` from `IsFork G 32 v f g t`. -/
def forkOf {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {v : Fin n}
    {f g : ℕ → Fin n} {t : Fin n} (fk : IsFork G 32 v f g t) : ForkAt G v where
  fn := fun
    | .inl i => f i.1
    | .inr (.inl i) => g (i.1 + 1)
    | .inr (.inr ()) => t
  root := fk.f0
  inj := by
    rintro (i | i | ⟨⟩) (j | j | ⟨⟩) h <;> dsimp only at h
    · exact congrArg Sum.inl (Fin.ext (Arm.inj hG fk.armf i.1 (by omega) j.1 (by omega) h))
    · have := fk.sep i.1 (by omega) (j.1 + 1) (by omega) h; omega
    · exact absurd h (fk.tf i.1 (by omega))
    · have := fk.sep j.1 (by omega) (i.1 + 1) (by omega) h.symm; omega
    · have := Arm.inj hG fk.armg (i.1 + 1) (by omega) (j.1 + 1) (by omega) h
      exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
    · exact absurd h (fk.tg (i.1 + 1) (by omega))
    · exact absurd h.symm (fk.tf j.1 (by omega))
    · exact absurd h.symm (fk.tg (j.1 + 1) (by omega))
    · rfl
  adj := by
    rintro (i | i | ⟨⟩) <;> dsimp only [fe1_1, fe2_1, armB1]
    · exact fk.armf.1 i.1 (by omega)
    · split_ifs with h0
      · have h := fk.armg.1 0 (by omega)
        rw [fk.g0, ← fk.f0] at h
        simpa [h0] using h
      · have h := fk.armg.1 i.1 (by omega)
        show G.Adj (g (i.1 - 1 + 1)) (g (i.1 + 1))
        rwa [show i.1 - 1 + 1 = i.1 by omega]
    · show G.Adj (f 0) t; rw [fk.f0]; exact fk.adj
  dist := by
    rintro (i | i | ⟨⟩)
    · refine ⟨(armToWalk f i.1 (fun j hj => fk.armf.1 j (by omega))).copy fk.f0 rfl, ?_⟩
      rw [Walk.length_copy, armToWalk_len]; omega
    · refine ⟨(armToWalk g (i.1 + 1) (fun j hj => fk.armg.1 j (by omega))).copy fk.g0 rfl, ?_⟩
      rw [Walk.length_copy, armToWalk_len]; omega
    · exact ⟨Walk.cons fk.adj .nil, by norm_num⟩

/-- Every neighbour of a vertex of a `ForkAt` has degree `≤ Δ` when the `R`-ball (`33 ≤ R`) around `v` has degree `≤ Δ`. -/
theorem ForkAt.nbr_deg {n Δ R : ℕ} (hR : 33 ≤ R) {G : SimpleGraph (Fin n)} {v : Fin n}
    (hΔ : 2 ≤ Δ) (hb : ∀ u ∈ ball G R {v}, G.degree u ≤ Δ)
    (fk : ForkAt G v) (c : Fk1) (u : Fin n) (hu : G.Adj (fk.fn c) u) : G.degree u ≤ Δ := by
  by_cases h2 : G.degree u = 2
  · omega
  · obtain ⟨p, hp⟩ := fk.dist c
    exact hb u (walk_ball h2 (p.concat hu) (by rw [Walk.length_concat]; omega))

/-- Every vertex of a `ForkAt` itself has degree `≤ Δ`. -/
theorem ForkAt.deg {n Δ R : ℕ} (hR : 32 ≤ R) {G : SimpleGraph (Fin n)} {v : Fin n}
    (hΔ : 2 ≤ Δ) (hb : ∀ u ∈ ball G R {v}, G.degree u ≤ Δ)
    (fk : ForkAt G v) (c : Fk1) : G.degree (fk.fn c) ≤ Δ := by
  by_cases h2 : G.degree (fk.fn c) = 2
  · omega
  · obtain ⟨p, hp⟩ := fk.dist c
    exact hb (fk.fn c) (walk_ball h2 p (by omega))

/-- Distinct `R`-separated (`65 ≤ R`) vertices have disjoint, non-adjacent forks. -/
theorem ForkAt.sep {n R : ℕ} (hR : 65 ≤ R) {G : SimpleGraph (Fin n)} {v v' : Fin n}
    (hv' : G.degree v' ≠ 2) (hsep : v' ∉ ball G R {v})
    (fk : ForkAt G v) (fk' : ForkAt G v') (c c' : Fk1) :
    fk.fn c ≠ fk'.fn c' ∧ ¬ G.Adj (fk.fn c) (fk'.fn c') := by
  obtain ⟨p, hp⟩ := fk.dist c
  obtain ⟨q, hq⟩ := fk'.dist c'
  constructor
  · intro heq
    exact hsep (walk_ball hv' (p.append (q.copy rfl heq.symm).reverse) (by
      rw [Walk.length_append, Walk.length_reverse, Walk.length_copy]; omega))
  · intro hadj
    exact hsep (walk_ball hv' ((p.concat hadj).append q.reverse) (by
      rw [Walk.length_append, Walk.length_concat, Walk.length_reverse]; omega))

/-- A fork at distance `> 65` from `A` avoids `A` and all neighbours of `A`. -/
theorem ForkAt.avoid_A {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} {A : Finset (Fin n)}
    (hfar : ∀ a ∈ A, ∀ p : G.Walk v a, 65 < p.length) (fk : ForkAt G v) :
    (∀ c, fk.fn c ∉ A) ∧ (∀ c u, G.Adj (fk.fn c) u → u ∉ A) := by
  constructor
  · intro c hA
    obtain ⟨p, hp⟩ := fk.dist c
    exact absurd (hfar _ hA p) (by omega)
  · intro c u hu hA
    obtain ⟨p, hp⟩ := fk.dist c
    exact absurd (hfar _ hA (p.concat hu)) (by rw [Walk.length_concat]; omega)

/-- Avoiding a bare degree-2 path `w'` when `dist(v, w' 0) > 65`. -/
theorem ForkAt.avoid_path65 {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (hv : G.degree v ≠ 2) {w' : ℕ → Fin n} {L₁ : ℕ}
    (hinj : Set.InjOn w' (Set.Iic L₁))
    (hpath : ∀ k < L₁, G.Adj (w' k) (w' (k + 1)) ∧ G.degree (w' k) = 2)
    (fk : ForkAt G v) (hfar : ∀ p : G.Walk v (w' 0), 65 < p.length)
    {c : Fk1} {k : ℕ} (hk : k + 33 ≤ L₁) : fk.fn c ≠ w' k := by
  intro heq
  obtain ⟨p, hp⟩ := fk.dist c
  let q : G.Walk (w' k) v := (p.copy rfl heq).reverse
  have hql : q.length ≤ 32 := by rw [Walk.length_reverse, Walk.length_copy]; exact hp
  by_cases hkj : 33 ≤ k
  · have aux : ∀ {a b : Fin n} (r : G.Walk a b) (j : ℕ),
        a = w' j → r.length < j → j + r.length < L₁ → G.degree b = 2 := by
      intro a b r
      induction r with
      | nil => intro j ha _ hj; subst ha; exact (hpath j hj).2
      | @cons a x b hax rest ih =>
        intro j ha h1 h2
        subst ha
        rw [Walk.length_cons] at h1 h2
        have hdeg := (hpath j (by omega)).2
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have ha1 : G.Adj (w' (j' + 1)) (w' (j' + 2)) := (hpath (j' + 1) (by omega)).1
        have ha2 : G.Adj (w' (j' + 1)) (w' j') := (hpath j' (by omega)).1.symm
        have hne : w' (j' + 2) ≠ w' j' := fun e => by
          have := hinj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) e; omega
        have hxy : x = w' (j' + 2) ∨ x = w' j' := by
          by_contra hc
          push_neg at hc
          have hsub : ({x, w' (j' + 2), w' j'} : Finset (Fin n)) ⊆ G.neighborFinset (w' (j' + 1)) := by
            intro z hz
            rcases mem_insert.1 hz with rfl | hz
            · exact (G.mem_neighborFinset _ _).2 hax
            rcases mem_insert.1 hz with rfl | hz
            · exact (G.mem_neighborFinset _ _).2 ha1
            · rw [mem_singleton.1 hz]; exact (G.mem_neighborFinset _ _).2 ha2
          have hcard := card_le_card hsub
          rw [card_insert_of_not_mem (by simp [hc.1, hc.2]), card_pair hne,
            card_neighborFinset_eq_degree, hdeg] at hcard
          omega
        rcases hxy with rfl | rfl
        · exact ih (j' + 2) rfl (by omega) (by omega)
        · exact ih j' rfl (by omega) (by omega)
    exact hv (aux q k rfl (by omega) (by omega))
  · have downWalk : ∀ m ≤ L₁, ∃ r : G.Walk (w' m) (w' 0), r.length = m := by
      intro m
      induction m with
      | zero => intro _; exact ⟨.nil, rfl⟩
      | succ m ih =>
        intro hm
        obtain ⟨r, hr⟩ := ih (by omega)
        exact ⟨Walk.cons (hpath m (by omega)).1.symm r, by rw [Walk.length_cons, hr]⟩
    obtain ⟨r, hr⟩ := downWalk k (by omega)
    exact absurd (hfar (q.reverse.append r)) (by rw [Walk.length_append, Walk.length_reverse, hr]; omega)

/-- Drop elements of an `R`-separated (`130 ≤ R`) set within distance `65` of `A`. -/
theorem fork_drop_A65 {n R : ℕ} (hR : 130 ≤ R) {G : SimpleGraph (Fin n)}
    {Y A : Finset (Fin n)} (hY : ∀ v ∈ Y, G.degree v ≠ 2)
    (hsep : ∀ v ∈ Y, ∀ u ∈ Y, u ≠ v → u ∉ ball G R {v}) :
    (Y.filter fun v => ∃ a ∈ A, ∃ p : G.Walk v a, p.length ≤ 65).card ≤ A.card := by
  refine card_le_card_of_forall_subsingleton (fun v a => ∃ p : G.Walk v a, p.length ≤ 65)
    (fun v hv => (mem_filter.1 hv).2) fun a _ v₁ hv₁ v₂ hv₂ => ?_
  by_contra hne
  have h1Y : v₁ ∈ Y := (mem_filter.1 hv₁.1).1
  have h2Y : v₂ ∈ Y := (mem_filter.1 hv₂.1).1
  obtain ⟨p₁, hp₁⟩ := hv₁.2
  obtain ⟨p₂, hp₂⟩ := hv₂.2
  exact hsep v₁ h1Y v₂ h2Y (Ne.symm hne) (walk_ball (hY v₂ h2Y)
    (p₁.append p₂.reverse) (by rw [Walk.length_append, Walk.length_reverse]; omega))

/-- At most `2 * S.card` elements of an `R`-separated (`66 ≤ R`) set have a fork vertex or neighbour inside a unit of `S`. -/
theorem fork_hit_units {n R : ℕ} (hR : 66 ≤ R) {G : SimpleGraph (Fin n)}
    {A : Finset (Fin n)} {X : Type} [Fintype X] (U : USplit G A X)
    (hint : ∀ x u, u ∈ U.C x → u ≠ U.e x false → u ≠ U.e x true → ∀ w ∉ A, G.Adj u w → w ∈ U.C x)
    {Y : Finset (Fin n)} (hY : ∀ v ∈ Y, G.degree v ≠ 2)
    (hsep : ∀ v ∈ Y, ∀ u ∈ Y, u ≠ v → u ∉ ball G R {v})
    (fk : ∀ v ∈ Y, ForkAt G v)
    (hsing : ∀ v (hv : v ∈ Y) c, ∃ x, U.C x = [(fk v hv).fn c])
    (S : Finset X) :
    (Y.filter fun v => ∃ hv : v ∈ Y, ∃ x ∈ S, ∃ c, (fk v hv).fn c ∈ U.C x ∨ ∃ u ∈ U.C x, G.Adj ((fk v hv).fn c) u).card ≤ 2 * S.card := by
  have endHit : ∀ (v : Fin n) (hv : v ∈ Y) (x : X) (c : Fk1),
      ((fk v hv).fn c ∈ U.C x ∨ ∃ u ∈ U.C x, G.Adj ((fk v hv).fn c) u) →
      ∃ σ : Bool, U.e x σ = (fk v hv).fn c ∨ G.Adj ((fk v hv).fn c) (U.e x σ) := by
    intro v hv x c h
    obtain ⟨xf, hxf⟩ := hsing v hv c
    have disj : ∀ {y z : X} {w : Fin n}, y ≠ z → w ∈ U.C y → w ∈ U.C z → False := fun {y z w} hne hy hz => by
      have hnd : (∑ i, (U.C i : Multiset (Fin n)) + A.val).Nodup := U.verts ▸ univ.nodup
      have hsum : (∑ i, (U.C i : Multiset (Fin n))).Nodup := (Multiset.nodup_add.1 hnd).1
      rw [sum_eq_add_sum_diff_singleton (mem_univ y)] at hsum
      exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 hsum).2.2 (Multiset.mem_coe.2 hy)
        ((Finset.mem_sum _ _).2 ⟨z, mem_sdiff.2 ⟨mem_univ _, by simp [hne.symm]⟩, Multiset.mem_coe.2 hz⟩)
    rcases h with hmem | ⟨u, hu, hadj⟩
    · have hxxf : x = xf := by_contra fun hne => disj hne hmem (by rw [hxf]; simp)
      subst hxxf
      obtain ⟨l, hl⟩ := U.xf x; rw [hxf] at hl
      exact ⟨false, .inl (List.cons.inj hl).1.symm⟩
    · have hout : (fk v hv).fn c ∉ U.C x := fun hmem => by
        have hne : x ≠ xf := fun e => by
          subst e; rw [hxf, List.mem_singleton] at hu; rw [hu] at hadj; exact G.loopless _ hadj
        exact disj hne hmem (by rw [hxf]; simp)
      by_cases hf : u = U.e x false
      · exact ⟨false, .inr (hf ▸ hadj)⟩
      by_cases ht : u = U.e x true
      · exact ⟨true, .inr (ht ▸ hadj)⟩
      · exfalso
        have hfA : (fk v hv).fn c ∉ A := fun hA => by
          have hnd : (∑ i, (U.C i : Multiset (Fin n)) + A.val).Nodup := U.verts ▸ univ.nodup
          exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 hnd).2.2
            ((Finset.mem_sum _ _).2 ⟨xf, mem_univ _, Multiset.mem_coe.2 (by rw [hxf]; simp)⟩) hA
        exact hout (hint x u hu hf ht _ hfA hadj.symm)
  have twoCard : 2 * S.card = (S ×ˢ (univ : Finset Bool)).card := by
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  rw [twoCard]
  refine card_le_card_of_forall_subsingleton
    (fun v p => if hv : v ∈ Y then ∃ c, U.e p.1 p.2 = (fk v hv).fn c ∨ G.Adj ((fk v hv).fn c) (U.e p.1 p.2) else False)
    (fun v hv => by
      obtain ⟨hvY, x, hxS, c, hc⟩ := (mem_filter.1 hv).2
      obtain ⟨σ, hσ⟩ := endHit v hvY x c hc
      exact ⟨(x, σ), mem_product.2 ⟨hxS, mem_univ _⟩, by dsimp only; rw [dif_pos hvY]; exact ⟨c, hσ⟩⟩)
    fun p _ v₁ hv₁ v₂ hv₂ => by
      refine Classical.byContradiction fun hne => ?_
      have hv₁Y : v₁ ∈ Y := (mem_filter.1 hv₁.1).1
      have hv₂Y : v₂ ∈ Y := (mem_filter.1 hv₂.1).1
      have h1' : ∃ c, U.e p.1 p.2 = (fk v₁ hv₁Y).fn c ∨ G.Adj ((fk v₁ hv₁Y).fn c) (U.e p.1 p.2) := by
        simpa [dif_pos hv₁Y] using hv₁.2
      have h2' : ∃ c, U.e p.1 p.2 = (fk v₂ hv₂Y).fn c ∨ G.Adj ((fk v₂ hv₂Y).fn c) (U.e p.1 p.2) := by
        simpa [dif_pos hv₂Y] using hv₂.2
      obtain ⟨c₁, h₁⟩ := h1'
      obtain ⟨c₂, h₂⟩ := h2'
      obtain ⟨p₁, hp₁⟩ := (fk v₁ hv₁Y).dist c₁
      obtain ⟨p₂, hp₂⟩ := (fk v₂ hv₂Y).dist c₂
      have w₁ : ∃ r : G.Walk v₁ (U.e p.1 p.2), r.length ≤ 33 := by
        rcases h₁ with h | h
        · exact ⟨p₁.copy rfl h.symm, by rw [Walk.length_copy]; omega⟩
        · exact ⟨p₁.concat h, by rw [Walk.length_concat]; omega⟩
      have w₂ : ∃ r : G.Walk v₂ (U.e p.1 p.2), r.length ≤ 33 := by
        rcases h₂ with h | h
        · exact ⟨p₂.copy rfl h.symm, by rw [Walk.length_copy]; omega⟩
        · exact ⟨p₂.concat h, by rw [Walk.length_concat]; omega⟩
      obtain ⟨r₁, hr₁⟩ := w₁
      obtain ⟨r₂, hr₂⟩ := w₂
      exact hsep v₁ hv₁Y v₂ hv₂Y (Ne.symm hne) (walk_ball (hY v₂ hv₂Y)
        (r₁.append r₂.reverse) (by rw [Walk.length_append, Walk.length_reverse]; omega))

/-- From `Class3`, extract `Δ ≥ 2`, `c > 0`, and eventually `c * m` 140-separated vertices in `skel G` carrying `ForkAt` with degree `≤ Δ` on every fork vertex and neighbour. -/
theorem fork_supply {S : TreeSeq} (hT : ∀ j, (S.G j).IsTree) (hg : Growing S) (hu : UnifInt S fun _ => ∅) :
    ∃ Δ R : ℕ, 2 ≤ Δ ∧ 140 ≤ R ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in Filter.atTop,
      ∃ Y : Finset (Fin (S.N j)), c * m (S.G j) ≤ (Y.card : ℝ) ∧
        (∀ v ∈ Y, (S.G j).degree v ≠ 2) ∧
        (∀ v ∈ Y, ∀ u ∈ ball (S.G j) R {v}, (S.G j).degree u ≤ Δ) ∧
        (∀ v ∈ Y, ∀ u ∈ Y, u ≠ v → u ∉ ball (S.G j) R {v}) ∧
        ∀ v ∈ Y, ∃ fk : ForkAt (S.G j) v,
          (∀ x, (S.G j).degree (fk.fn x) ≤ Δ) ∧
          ∀ x u, (S.G j).Adj (fk.fn x) u → (S.G j).degree u ≤ Δ := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = 140 := ⟨140, rfl⟩
  obtain ⟨Δ₀, c, hc, hev⟩ := spread_supply hT hg hu 32 R
  refine ⟨max Δ₀ 2, R, le_max_right _ _, by omega, c, hc, ?_⟩
  filter_upwards [hev] with j ⟨Y, hYsub, hYcard, hYdeg, hYsep⟩
  have hskel : ∀ v ∈ Y, (S.G j).degree v ≠ 2 := fun v hv =>
    (mem_filter.1 ((strip_iter (hT j) 32).1 (hYsub hv))).2
  have hdeg' : ∀ v ∈ Y, ∀ u ∈ ball (S.G j) R {v}, (S.G j).degree u ≤ max Δ₀ 2 := fun v hv u hu =>
    (hYdeg v hv u hu).trans (le_max_left _ _)
  refine ⟨Y, hYcard, hskel, hdeg', hYsep, fun v hv => ?_⟩
  obtain ⟨f, g, t, hfk⟩ := exists_fork (hT j) (by norm_num : 1 ≤ 32) (hYsub hv)
  let fk := forkOf (hT j) hfk
  exact ⟨fk, fun x => fk.deg (by omega) (le_max_right _ _) (hdeg' v hv) x,
    fun x u hu => fk.nbr_deg (by omega) (le_max_right _ _) (hdeg' v hv) x u hu⟩

end LargeTrees.LongChains
