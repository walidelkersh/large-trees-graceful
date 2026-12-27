import LargeTrees.LongChains.Tree.RepeatedStripping

/-! Many well separated centres of bounded degree. -/

noncomputable section

namespace LargeTrees.LongChains
open Finset Filter
open scoped Classical

/-- Membership in a filter, for any decidability instance. -/
private theorem filt {α : Type} {T : Finset α} {p : α → Prop} {inst : DecidablePred p} {y : α} (h : y ∈ @Finset.filter α p inst T) : p y := (mem_filter.1 h).2

theorem exists_spread {α : Type} (T : Finset α) (R : α → α → Prop) (hr : ∀ x ∈ T, R x x) (hs : ∀ x ∈ T, ∀ y ∈ T, R x y → R y x) {K : ℕ}
    (hK : ∀ x ∈ T, (T.filter (R x)).card ≤ K) : ∃ Y ⊆ T, (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ R x y) ∧ T.card ≤ K * Y.card := by
  let F : Finset (Finset α) := T.powerset.filter fun Y => ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ R x y
  have hF : F.Nonempty := ⟨∅, mem_filter.2 ⟨empty_mem_powerset T, fun _ h => absurd h (not_mem_empty _)⟩⟩
  obtain ⟨Y, hYF, hYmax⟩ := exists_max_image F Finset.card hF
  have hYT : Y ⊆ T := mem_powerset.1 (mem_filter.1 hYF).1
  have hYind : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ R x y := (mem_filter.1 hYF).2
  refine ⟨Y, hYT, hYind, ?_⟩
  have hcov : T ⊆ Y.biUnion fun x => T.filter (R x) := by
    intro z hz
    by_cases hR : ∃ x ∈ Y, R x z
    · obtain ⟨x, hxY, hRxz⟩ := hR
      exact mem_biUnion.2 ⟨x, hxY, mem_filter.2 ⟨hz, hRxz⟩⟩
    · by_cases hzY : z ∈ Y
      · exact absurd ⟨z, hzY, hr z hz⟩ hR
      · exfalso
        have hins : insert z Y ∈ F := by
          refine mem_filter.2 ⟨mem_powerset.2 (insert_subset_iff.2 ⟨hz, hYT⟩), ?_⟩
          intro a ha b hb hab
          rcases mem_insert.1 ha with ha_eq | haY <;> rcases mem_insert.1 hb with hb_eq | hbY
          · exact absurd (ha_eq.trans hb_eq.symm) hab
          · rw [ha_eq]
            exact fun h => hR ⟨b, hbY, hs z hz b (hYT hbY) h⟩
          · rw [hb_eq]
            exact fun h => hR ⟨a, haY, h⟩
          · exact hYind a haY b hbY hab
        have hle := hYmax (insert z Y) hins
        rw [card_insert_of_not_mem hzY] at hle
        omega
  calc
    T.card ≤ (Y.biUnion fun x => T.filter (R x)).card := card_le_card hcov
    _ ≤ Y.card * K := card_biUnion_le_card_mul Y (fun x => T.filter (R x)) K fun x hx => hK x (hYT hx)
    _ = K * Y.card := Nat.mul_comm _ _

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private lemma grow_mono {Y Z : Finset (Fin n)} (hYZ : Y ⊆ Z) : grow G Y ⊆ grow G Z := by
  intro x hx
  unfold grow at hx ⊢
  rcases mem_union.1 hx with h | h
  · exact mem_union_left _ (hYZ h)
  · obtain ⟨y, hy, hxy⟩ := mem_biUnion.1 h
    exact mem_union_right _ (mem_biUnion.2 ⟨y, hYZ hy, hxy⟩)

private lemma ball_mono {r : ℕ} {Y Z : Finset (Fin n)} (hYZ : Y ⊆ Z) : ball G r Y ⊆ ball G r Z := by
  induction r with
  | zero =>
    unfold ball
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    exact hYZ
  | succ r ih =>
    rw [ball_succ, ball_succ]
    exact grow_mono ih

private lemma mem_ball_self {r : ℕ} {v : Fin n} : v ∈ ball G r {v} := by
  induction r with
  | zero =>
    unfold ball
    rw [Function.iterate_zero_apply]
    exact mem_singleton_self v
  | succ r ih =>
    rw [ball_succ]
    unfold grow
    exact mem_union_left _ ih

theorem spread_ball_card {Δ r : ℕ} {v : Fin n} (h : ∀ u ∈ ball G r {v}, G.degree u ≤ Δ) : (ball G r {v}).card ≤ (Δ+1)^r := by
  induction r with
  | zero =>
    unfold ball
    rw [Function.iterate_zero_apply, card_singleton, pow_zero]
  | succ r ih =>
    have hsub : ball G r {v} ⊆ ball G (r + 1) {v} := by
      rw [ball_succ]
      unfold grow
      exact subset_union_left
    have hih : (ball G r {v}).card ≤ (Δ + 1) ^ r := ih fun u hu => h u (hsub hu)
    have hgrow : (ball G (r + 1) {v}).card ≤ (ball G r {v}).card + ∑ u ∈ ball G r {v}, G.degree u := by
      rw [ball_succ]
      exact grow_card _
    have hsum : ∑ u ∈ ball G r {v}, G.degree u ≤ (ball G r {v}).card * Δ := by
      calc
        ∑ u ∈ ball G r {v}, G.degree u ≤ ∑ _u ∈ ball G r {v}, Δ :=
          sum_le_sum fun u hu => h u (hsub hu)
        _ = (ball G r {v}).card * Δ := by rw [sum_const, smul_eq_mul]
    calc
      (ball G (r + 1) {v}).card ≤ (ball G r {v}).card + (ball G r {v}).card * Δ :=
        hgrow.trans (Nat.add_le_add_left hsum _)
      _ = (ball G r {v}).card * (Δ + 1) := by ring
      _ ≤ (Δ + 1) ^ r * (Δ + 1) := mul_le_mul_of_nonneg_right hih (Nat.zero_le _)
      _ = (Δ + 1) ^ (r + 1) := (pow_succ (Δ + 1) r).symm

private lemma walk_path_run {b u : Fin n} (p : G.Walk b u) :
    ∀ a : Fin n, p.IsPath → a ∉ p.support → G.Adj a b → G.degree u ≠ 2 →
      ∃ (x : Fin n) (q : G.Walk x u), q.IsPath ∧ Run G a b x ∧ q.length ≤ p.length := by
  induction p with
  | nil =>
    intro a _ _ _ hu
    exact ⟨_, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, Run.here (a := a) hu, le_rfl⟩
  | @cons b c u hbc p' ih =>
    intro a hp ha hab hu
    by_cases hb : G.degree b = 2
    · rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at ha
      have hca : c ≠ a := fun h => ha.2 (h ▸ SimpleGraph.Walk.start_mem_support p')
      obtain ⟨x, q, hq, hrun, hlen⟩ := ih b hp.1 hp.2 hbc hu
      refine ⟨x, q, hq, Run.next hb hbc hca hrun, ?_⟩
      rw [SimpleGraph.Walk.length_cons]
      exact hlen.trans (Nat.le_succ _)
    · exact ⟨b, SimpleGraph.Walk.cons hbc p', hp, Run.here (a := a) hb, le_rfl⟩

theorem walk_ball {u v : Fin n} (hu : G.degree u ≠ 2) {r : ℕ} (p : G.Walk v u) (hp : p.length ≤ r) : u ∈ ball G r {v} := by
  have aux : ∀ (k : ℕ) (v : Fin n) (q : G.Walk v u), q.IsPath → q.length ≤ k → u ∈ ball G k {v} := by
    intro k
    induction k with
    | zero =>
      intro v q _ hlen
      have hvu : v = u := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hvu
      exact mem_ball_self
    | succ k ih =>
      intro v q hq hlen
      by_cases hvu : v = u
      · subst hvu
        exact mem_ball_self
      · obtain ⟨b, hvb, q', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hvu q
        rw [SimpleGraph.Walk.cons_isPath_iff] at hq
        obtain ⟨x, q'', hq'', hrun, hqlen⟩ := walk_path_run q' v hq.1 hq.2 hvb hu
        have hx_nbs : x ∈ nbs G v := mem_nbs.2 ⟨b, hvb, hrun⟩
        have hx_grow : ({x} : Finset (Fin n)) ⊆ grow G {v} := by
          refine singleton_subset_iff.2 ?_
          unfold grow
          exact mem_union_right _ (mem_biUnion.2 ⟨v, mem_singleton_self v, hx_nbs⟩)
        rw [SimpleGraph.Walk.length_cons] at hlen
        have hux : u ∈ ball G k {x} := ih x q'' hq'' (by omega)
        rw [ball_succ']
        exact ball_mono hx_grow hux
  exact aux r v p.bypass p.bypass_isPath (p.length_bypass_le.trans hp)

theorem spread_supply {S : TreeSeq} (hT : ∀ j, (S.G j).IsTree) (hg : Growing S) (h : UnifInt S fun _ => ∅) (r R : ℕ) :
    ∃ Δ : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∃ Y ⊆ (strip (S.G j))^[r] (skel (S.G j)), c * m (S.G j) ≤ (Y.card : ℝ) ∧
      (∀ v ∈ Y, ∀ u ∈ ball (S.G j) R {v}, (S.G j).degree u ≤ Δ) ∧ ∀ v ∈ Y, ∀ u ∈ Y, u ≠ v → u ∉ ball (S.G j) R {v} := by
  obtain ⟨c₁, hc₁, hstrip⟩ := strip_many hT hg h r
  obtain ⟨Δ, hbdd⟩ := bounded_balls h R (half_pos hc₁)
  let K : ℕ := (Δ + 1) ^ R
  have hKpos_nat : 0 < (Δ + 1) ^ R := by positivity
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hKpos_nat
  refine ⟨Δ, c₁ / (2 * (K : ℝ)), div_pos hc₁ (mul_pos (by norm_num) hKpos), ?_⟩
  filter_upwards [hstrip, hbdd] with j hj_strip hj_bdd
  let A : Finset (Fin (S.N j)) := (strip (S.G j))^[r] (skel (S.G j))
  let T : Finset (Fin (S.N j)) := A.filter fun v => ∀ u ∈ ball (S.G j) R {v}, (S.G j).degree u ≤ Δ
  let B : Finset (Fin (S.N j)) := (skel (S.G j)).filter fun v => ∃ u ∈ ball (S.G j) R {v}, Δ < (S.G j).degree u
  have hAsub : A ⊆ skel (S.G j) := (strip_iter (hT j) r).1
  have hcov : A ⊆ T ∪ B := by
    intro v hvA
    by_cases hv : ∃ u ∈ ball (S.G j) R {v}, Δ < (S.G j).degree u
    · exact mem_union_right _ (mem_filter.2 ⟨hAsub hvA, hv⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hvA, fun u hu => not_lt.1 fun hlt => hv ⟨u, hu, hlt⟩⟩)
  have hA_le : A.card ≤ T.card + B.card := (card_le_card hcov).trans (card_union_le T B)
  have hA_leR : (A.card : ℝ) ≤ (T.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hA_le
  have hT_card : (c₁ / 2) * m (S.G j) ≤ (T.card : ℝ) := by
    have hstripj : c₁ * m (S.G j) ≤ (A.card : ℝ) := hj_strip
    have hbddj : (B.card : ℝ) ≤ (c₁ / 2) * m (S.G j) := hj_bdd
    linarith
  obtain ⟨Y, hYT, hYind, hYcard⟩ := exists_spread T (fun x y => y ∈ ball (S.G j) R {x})
    (fun x _ => mem_ball_self)
    (fun x hx y _ hxy => mem_ball_of_meet (mem_filter.1 (hAsub (filter_subset _ A hx))).2 R hxy (mem_singleton_self y))
    (fun x hx => by
      refine (card_le_card (t := ball (S.G j) R {x}) fun y hy => ?_).trans (spread_ball_card (mem_filter.1 hx).2)
      exact filt hy)
  refine ⟨Y, hYT.trans (filter_subset _ A), ?_, (fun v hv => (mem_filter.1 (hYT hv)).2),
    (fun v hv u hu huv => hYind v hv u hu huv.symm)⟩
  have h1 : (c₁ / 2) * m (S.G j) ≤ (K : ℝ) * (Y.card : ℝ) :=
    hT_card.trans (by exact_mod_cast hYcard)
  have h2 : c₁ / (2 * (K : ℝ)) * (m (S.G j) : ℝ) = (c₁ / 2) * (m (S.G j) : ℝ) / (K : ℝ) := by
    have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
    have h2K0 : (2 * (K : ℝ)) ≠ 0 := (mul_pos (by norm_num) hKpos).ne'
    field_simp [hK0, h2K0]
  rw [h2, div_le_iff₀ hKpos, mul_comm (Y.card : ℝ) (K : ℝ)]
  exact h1

end LargeTrees.LongChains
