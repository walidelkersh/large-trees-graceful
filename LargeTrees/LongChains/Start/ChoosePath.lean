import LargeTrees.BoundedSkeleton.RootedTrees
import LargeTrees.LongChains.Tree.SkeletonBalls

/-!
# Classes 3/4: choosing the starting path (Younso, `unrestricted_quotient_start.tex` §2)

`sg R v`: the next skeleton vertex above `v` when the tree is rooted. `chn_up`: a chain of the skeleton keeps its length when the root is changed.
`start_path`: if all degrees near long chains are at most `d`, the tree has a root and a skeleton vertex `w` whose chain has at least mean
length, such that the next `t` chains towards the root have bounded relative length and only vertices of degree at most `d`.
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open LargeTrees.BoundedSkeleton (upLen upLen_spec unique_child sum_upLen rank_iter_lt)
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n}

theorem skel_two : ∀ v, v ∉ skel G → G.degree v = 2 := fun v hv => by simpa [skel] using hv
theorem mem_skel {v : Fin n} : v ∈ skel G ↔ G.degree v ≠ 2 := by simp [skel]

/-- The next skeleton vertex towards the root. -/
def sg (R : Prune.Rooted G z) (v : Fin n) : Fin n := R.p^[upLen R (skel G) v] v

theorem sg_mem (R : Prune.Rooted G z) (hz : z ∈ skel G) (v : Fin n) : sg R v ∈ skel G := (upLen_spec R hz v).2.1

theorem sg_top (R : Prune.Rooted G z) : sg R z = z := Function.iterate_fixed R.top _

theorem sg_rank (R : Prune.Rooted G z) (hz : z ∈ skel G) {v : Fin n} (hv : v ≠ z) : Prune.rank G z (sg R v) < Prune.rank G z v := by
  have h := (upLen_spec R hz v).1
  obtain ⟨t, ht⟩ : ∃ t, upLen R (skel G) v = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  rw [sg, ht]; exact rank_iter_lt R hv t

theorem run_iter (R : Prune.Rooted G z) (hz : z ∈ skel G) {v : Fin n} (hv : v ≠ z) : ∀ j k, k + 1 + j = upLen R (skel G) v → Run G (R.p^[k] v) (R.p^[k+1] v) (sg R v) := by
  obtain ⟨h1, h2, h3⟩ := upLen_spec R hz v
  have hne : ∀ k < upLen R (skel G) v, R.p^[k] v ≠ z := fun k hk h => by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact hv h
    · exact h3 k h0 hk (by rw [h]; exact hz)
  intro j
  induction j with
  | zero => intro k hk; rw [sg, ← hk]; exact .here (mem_skel.1 (by rw [← hk] at h2; exact h2))
  | succ j ih =>
    intro k hk
    have h4 := hne (k+1) (by omega)
    refine .next (skel_two _ (h3 (k+1) (by omega) (by omega))) (c := R.p^[k+1+1] v) ?_ ?_ (ih (k+1) (by omega))
    · rw [Function.iterate_succ_apply' _ (k+1)]; exact R.step _ h4
    · intro h
      have h5 := rank_iter_lt R (hne k (by omega)) 1
      rw [← Function.iterate_add_apply, show 1+1+k = k+1+1 by ring, h] at h5; omega

theorem sg_nbs (R : Prune.Rooted G z) (hz : z ∈ skel G) {v : Fin n} (hv : v ≠ z) : sg R v ∈ nbs G v := by
  have h := (upLen_spec R hz v).1
  exact mem_nbs.2 ⟨R.p v, R.step v hv, run_iter R hz hv (upLen R (skel G) v - 1) 0 (by omega)⟩

theorem upLen_eq (R : Prune.Rooted G z) (hz : z ∈ skel G) {v : Fin n} {L : ℕ} (h1 : 1 ≤ L) (h2 : R.p^[L] v ∈ skel G) (h3 : ∀ t, 1 ≤ t → t < L → R.p^[t] v ∉ skel G) : upLen R (skel G) v = L := by
  obtain ⟨g1, g2, g3⟩ := upLen_spec R hz v
  rcases lt_trichotomy (upLen R (skel G) v) L with h | h | h
  · exact absurd g2 (h3 _ g1 h)
  · exact h
  · exact absurd h2 (g3 _ h1 h)

/-- **A chain keeps its length under every rooting.** -/
theorem chn_up (R : Prune.Rooted G z) (hz : z ∈ skel G) {c : ℕ → Fin n} {L : ℕ} (hL : 1 ≤ L) (hadj : ∀ k < L, G.Adj (c k) (c (k+1))) (hin : ∀ k, 1 ≤ k → k < L → c k ∉ skel G)
    (hne : ∀ k, k + 2 ≤ L → c k ≠ c (k+2)) (h0 : c 0 ∈ skel G) (h1 : c L ∈ skel G) :
    (c 0 ≠ z ∧ upLen R (skel G) (c 0) = L ∧ sg R (c 0) = c L) ∨ (c L ≠ z ∧ upLen R (skel G) (c L) = L ∧ sg R (c L) = c 0) := by
  have hz' : ∀ {a b : Fin n}, G.Adj a b → R.p a = b → a ≠ z := fun hab h h2 => by subst h2; exact hab.ne (R.top.symm.trans h)
  rcases R.all (hadj 0 hL) with h | h
  · left
    have h2 : ∀ k < L, R.p (c k) = c (k+1) := fun k => by
      induction k with
      | zero => exact fun _ => h
      | succ k ih =>
        intro hk
        have h3 := ih (by omega)
        refine (R.all (hadj (k+1) hk)).resolve_right fun h4 => hne k (by omega) ?_
        exact unique_child R skel_two hz (hin (k+1) (by omega) hk) h3 h4 (hz' (hadj k (by omega)) h3) (hz' (hadj (k+1) hk).symm h4)
    have h3 : ∀ k ≤ L, R.p^[k] (c 0) = c k := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => intro hk; rw [Function.iterate_succ_apply', ih (by omega), h2 k (by omega)]
    have h4 : upLen R (skel G) (c 0) = L := upLen_eq R hz hL (by rw [h3 L le_rfl]; exact h1) fun t t1 t2 => by rw [h3 t t2.le]; exact hin t t1 t2
    exact ⟨hz' (hadj 0 hL) h, h4, by rw [sg, h4, h3 L le_rfl]⟩
  · right
    have h2 : ∀ k < L, R.p (c (k+1)) = c k := fun k => by
      induction k with
      | zero => exact fun _ => h
      | succ k ih => intro hk; exact (R.all (hadj (k+1) hk)).resolve_left fun h4 => hne k (by omega) ((ih (by omega)).symm.trans h4)
    have h3 : ∀ k ≤ L, R.p^[k] (c L) = c (L-k) := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro hk; rw [Function.iterate_succ_apply', ih (by omega)]
        have := h2 (L-(k+1)) (by omega); rwa [show L-(k+1)+1 = L-k by omega] at this
    have h4 : upLen R (skel G) (c L) = L := upLen_eq R hz hL (by rw [h3 L le_rfl, Nat.sub_self]; exact h0) fun t t1 t2 => by rw [h3 t t2.le]; exact hin _ (by omega) (by omega)
    obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L-1, by omega⟩
    exact ⟨hz' (hadj M (by omega)).symm (h2 M (by omega)), h4, by rw [sg, h4, h3 _ le_rfl, Nat.sub_self]⟩

theorem reroot {z₀ : Fin n} (R₀ : Prune.Rooted G z₀) (hz₀ : z₀ ∈ skel G) (R : Prune.Rooted G z) (hz : z ∈ skel G) {v : Fin n} (hv : v ∈ skel G) (hvz : v ≠ z₀) :
    ∃ v', v' ≠ z ∧ upLen R (skel G) v' = upLen R₀ (skel G) v ∧ (v' = v ∧ sg R v' = sg R₀ v ∨ v' = sg R₀ v ∧ sg R v' = v) := by
  obtain ⟨h1, h2, h3⟩ := upLen_spec R₀ hz₀ v
  have hne : ∀ k < upLen R₀ (skel G) v, R₀.p^[k] v ≠ z₀ := fun k hk h => by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact hvz h
    · exact h3 k h0 hk (by rw [h]; exact hz₀)
  rcases chn_up R hz (c := fun k => R₀.p^[k] v) h1 (fun k hk => by show G.Adj _ (R₀.p^[k+1] v); rw [Function.iterate_succ_apply']; exact R₀.step _ (hne k hk)) h3 (fun k hk h => by
      have h5 := rank_iter_lt R₀ (hne k (by omega)) 1
      have h6 : R₀.p^[k] v = R₀.p^[k+2] v := h
      rw [← Function.iterate_add_apply, show 1+1+k = k+2 by ring, ← h6] at h5; omega) hv h2 with h | h
  · exact ⟨_, h.1, h.2.1, .inl ⟨rfl, h.2.2⟩⟩
  · exact ⟨_, h.1, h.2.1, .inr ⟨rfl, h.2.2⟩⟩

/-! ### Balls -/

theorem ball_sub {r s : ℕ} (h : r ≤ s) (Y : Finset (Fin n)) : ball G r Y ⊆ ball G s Y := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (by rw [ball_succ]; exact subset_union_left)

theorem mem_ball_iff {r : ℕ} {Y : Finset (Fin n)} {x : Fin n} : x ∈ ball G r Y ↔ ∃ y ∈ Y, x ∈ ball G r {y} := by
  induction r generalizing x with
  | zero => exact ⟨fun h => ⟨x, h, mem_singleton_self x⟩, fun ⟨y, hy, h⟩ => by rw [mem_singleton.1 (show x ∈ ({y} : Finset _) from h)]; exact hy⟩
  | succ r ih =>
    simp only [ball_succ, grow, mem_union, mem_biUnion]
    constructor
    · rintro (h | ⟨u, hu, h⟩)
      · obtain ⟨y, hy, h1⟩ := ih.1 h; exact ⟨y, hy, .inl h1⟩
      · obtain ⟨y, hy, h1⟩ := ih.1 hu; exact ⟨y, hy, .inr ⟨u, h1, h⟩⟩
    · rintro ⟨y, hy, h | ⟨u, hu, h⟩⟩
      · exact .inl (ih.2 ⟨y, hy, h⟩)
      · exact .inr ⟨u, ih.2 ⟨y, hy, hu⟩, h⟩

theorem ball_card {d r : ℕ} {Y : Finset (Fin n)} (hd : ∀ x ∈ ball G r Y, G.degree x ≤ d) : (ball G r Y).card ≤ (1+d)^r*Y.card := by
  induction r with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ r ih =>
    have hs := ball_sub (G := G) (Nat.le_succ r) Y
    have h1 := ih fun x hx => hd x (hs hx)
    rw [ball_succ]
    calc _ ≤ (ball G r Y).card + ∑ v ∈ ball G r Y, G.degree v := grow_card _
      _ ≤ (ball G r Y).card + ∑ v ∈ ball G r Y, d := Nat.add_le_add_left (sum_le_sum fun v hv => hd v (hs hv)) _
      _ = (1+d)*(ball G r Y).card := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ (1+d)*((1+d)^r*Y.card) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring

theorem sg_ball (R : Prune.Rooted G z) (hz : z ∈ skel G) (v : Fin n) : ∀ i, (sg R)^[i] v ∈ ball G i {v}
  | 0 => mem_singleton_self v
  | i + 1 => by
    have ih := sg_ball R hz v i
    rw [Function.iterate_succ_apply']
    by_cases h : (sg R)^[i] v = z
    · rw [h, sg_top, ← h]; exact ball_sub (Nat.le_succ i) _ ih
    · rw [ball_succ]; exact mem_union_right _ (mem_biUnion.2 ⟨_, ih, sg_nbs R hz h⟩)

/-! ### The path -/

theorem start_path (hG : G.IsTree) {d t : ℕ} (hd : ∀ z (R : Prune.Rooted G z), z ∈ skel G → ∀ v ∈ skel G, v ≠ z → n - 1 ≤ upLen R (skel G) v*m G → ∀ x ∈ ball G (t+2) {v}, G.degree x ≤ d)
    (hd2 : 2 ≤ d) (hm : 2*(1+d)^t ≤ m G) (hn : 2 ≤ n) : ∃ z, z ∈ skel G ∧ ∃ R : Prune.Rooted G z, ∃ w ∈ skel G, n - 1 ≤ upLen R (skel G) w*m G ∧
      (∀ i ≤ t, (sg R)^[i] w ≠ z ∧ (sg R)^[i] w ∈ skel G ∧ G.degree ((sg R)^[i] w) ≤ d ∧ (∀ u, G.Adj ((sg R)^[i] w) u → G.degree u ≤ d) ∧ ∀ u v, G.Adj ((sg R)^[i] w) u → G.Adj u v → G.degree v ≤ d) ∧ ∀ i, 1 ≤ i → i ≤ t → upLen R (skel G) ((sg R)^[i] w)*m G ≤ 4*(1+d)^t*(n-1) := by
  have hd' := hd
  replace hd : ∀ z (R : Prune.Rooted G z), z ∈ skel G → ∀ v ∈ skel G, v ≠ z → n - 1 ≤ upLen R (skel G) v*m G → ∀ x ∈ ball G (t+1) {v}, G.degree x ≤ d := fun z R a v b c e x hx => hd' z R a v b c e x (ball_sub (Nat.le_succ _) _ hx)
  obtain ⟨P, hP⟩ : ∃ P, P = (1+d)^t := ⟨_, rfl⟩
  have P0 : 1 ≤ P := by rw [hP]; exact Nat.one_le_pow _ _ (by omega)
  rw [← hP] at hm ⊢
  have hcard : (skel G).card = m G + 1 := by unfold m at hm ⊢; omega
  obtain ⟨z₀, hz₀⟩ : (skel G).Nonempty := card_pos.1 (by omega)
  obtain ⟨R₀⟩ := Prune.rooted hG z₀
  have hsum := sum_upLen R₀ skel_two hz₀
  have hc : ((skel G).erase z₀).card = m G := by rw [card_erase_of_mem hz₀, hcard]; rfl
  have hsub : ∀ {z} (R : Prune.Rooted G z), z ∈ skel G → ∀ v, v ≠ z → ball G t {sg R v} ⊆ ball G (t+1) {v} := fun R hz v hv x hx => by
    rw [ball_succ']; exact mem_ball_iff.2 ⟨_, mem_union_right _ (mem_biUnion.2 ⟨v, mem_singleton_self v, sg_nbs R hz hv⟩), hx⟩
  -- the set `Y` of ends of the longest chains
  obtain ⟨Y, y1, y2, y3⟩ : ∃ Y : Finset (Fin n), P*Y.card < (skel G).card ∧ (∀ x ∈ ball G t Y, G.degree x ≤ d) ∧ ∀ z (R : Prune.Rooted G z), z ∈ skel G → ∃ w ∈ skel G, w ≠ z ∧ w ∈ Y ∧
      n - 1 ≤ upLen R (skel G) w*m G ∧ ∀ v ∈ skel G, v ≠ z → Prune.rank G z v < Prune.rank G z w → upLen R (skel G) v*m G ≤ 4*P*(n-1) := by
    obtain ⟨B, hB⟩ : ∃ B, B = ((skel G).erase z₀).filter fun v => 4*P*(n-1) < upLen R₀ (skel G) v*m G := ⟨_, rfl⟩
    have hmB : ∀ v, v ∈ B ↔ (v ≠ z₀ ∧ v ∈ skel G) ∧ 4*P*(n-1) < upLen R₀ (skel G) v*m G := fun v => by rw [hB, mem_filter, mem_erase]
    have hdeg : ∀ v ∈ skel G, v ≠ z₀ → n - 1 ≤ upLen R₀ (skel G) v*m G → ∀ y, y = v ∨ y = sg R₀ v → ∀ x ∈ ball G t {y}, G.degree x ≤ d := fun v hv hvz hL y hy x hx => by
      refine hd z₀ R₀ hz₀ v hv hvz hL x ?_
      rcases hy with rfl | rfl
      · exact ball_sub (Nat.le_succ t) _ hx
      · exact hsub R₀ hz₀ v hvz hx
    rcases B.eq_empty_or_nonempty with hBe | ⟨b, hb⟩
    · -- all chains are short: take any chain of at least mean length
      have hle : ∀ z (R : Prune.Rooted G z), z ∈ skel G → ∀ v ∈ skel G, v ≠ z → upLen R (skel G) v*m G ≤ 4*P*(n-1) := fun z R hz v hv hvz => by
        obtain ⟨v', h1, h2, h3⟩ := reroot R hz R₀ hz₀ hv hvz
        have hv' : v' ∈ skel G := by rcases h3 with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [hv, sg_mem R hz v]
        rw [← h2]
        exact not_lt.1 fun h => (hBe ▸ not_mem_empty v') ((hmB v').2 ⟨⟨h1, hv'⟩, h⟩)
      obtain ⟨v, hv, hL⟩ := exists_le_of_sum_le (card_pos.1 (by omega : 0 < ((skel G).erase z₀).card)) (f := fun _ => n - 1) (g := fun w => upLen R₀ (skel G) w*m G)
        (le_of_eq (by rw [sum_const, smul_eq_mul, ← sum_mul, hsum, hc, mul_comm]))
      obtain ⟨hvz, hvs⟩ := mem_erase.1 hv
      refine ⟨{v, sg R₀ v}, ?_, fun x hx => ?_, fun z R hz => ?_⟩
      · have := Nat.mul_le_mul_left P (card_le_two (a := v) (b := sg R₀ v)); omega
      · obtain ⟨y, hy, hx⟩ := mem_ball_iff.1 hx
        exact hdeg v hvs hvz hL y (by simpa using hy) x hx
      · obtain ⟨w, h1, h2, h3⟩ := reroot R₀ hz₀ R hz hvs hvz
        refine ⟨w, by rcases h3 with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [hvs, sg_mem R₀ hz₀ v], h1, by rcases h3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp, by rw [h2]; exact hL, fun u hu huz _ => hle z R hz u hu huz⟩
    · refine ⟨B ∪ B.image (sg R₀), ?_, fun x hx => ?_, fun z R hz => ?_⟩
      · have h1 : B.card*(4*P*(n-1)) ≤ m G*(n-1) := by
          calc B.card*(4*P*(n-1)) = ∑ v ∈ B, 4*P*(n-1) := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ v ∈ B, upLen R₀ (skel G) v*m G := sum_le_sum fun v hv => ((hmB v).1 hv).2.le
            _ ≤ ∑ v ∈ (skel G).erase z₀, upLen R₀ (skel G) v*m G := sum_le_sum_of_subset (hB ▸ filter_subset _ _)
            _ = _ := by rw [← sum_mul, hsum, mul_comm]
        have h2 : B.card*(4*P) ≤ m G := Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; exact h1) (by omega : 0 < n-1)
        have h3 := Nat.mul_le_mul_left P ((card_union_le B (B.image (sg R₀))).trans (Nat.add_le_add_left card_image_le _))
        have h4 : P*(B.card + B.card)*2 = B.card*(4*P) := by ring
        omega
      · obtain ⟨y, hy, hx⟩ := mem_ball_iff.1 hx
        have key : ∀ v ∈ B, y = v ∨ y = sg R₀ v → G.degree x ≤ d := fun v hv h => by
          obtain ⟨⟨h1, h2⟩, h3⟩ := (hmB v).1 hv
          exact hdeg v h2 h1 ((Nat.le_mul_of_pos_left _ (by omega)).trans h3.le) y h x hx
        rcases mem_union.1 hy with h | h
        · exact key y h (.inl rfl)
        · obtain ⟨v, hv, rfl⟩ := mem_image.1 h; exact key v hv (.inr rfl)
      · obtain ⟨B', hB'⟩ : ∃ B', B' = ((skel G).erase z).filter fun v => 4*P*(n-1) < upLen R (skel G) v*m G := ⟨_, rfl⟩
        have hmB' : ∀ v, v ∈ B' ↔ (v ≠ z ∧ v ∈ skel G) ∧ 4*P*(n-1) < upLen R (skel G) v*m G := fun v => by rw [hB', mem_filter, mem_erase]
        have hne : B'.Nonempty := by
          obtain ⟨⟨h1, h2⟩, h3⟩ := (hmB b).1 hb
          obtain ⟨w, g1, g2, g3⟩ := reroot R₀ hz₀ R hz h2 h1
          exact ⟨w, (hmB' w).2 ⟨⟨g1, by rcases g3 with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [h2, sg_mem R₀ hz₀ b]⟩, by rw [g2]; exact h3⟩⟩
        obtain ⟨w, hw, hmin⟩ := exists_min_image B' (Prune.rank G z) hne
        obtain ⟨⟨h1, h2⟩, h3⟩ := (hmB' w).1 hw
        refine ⟨w, h2, h1, ?_, (Nat.le_mul_of_pos_left _ (by omega)).trans h3.le, fun v hv hvz hr => not_lt.1 fun h => absurd (hmin v ((hmB' v).2 ⟨⟨hvz, hv⟩, h⟩)) (by omega)⟩
        obtain ⟨u, g1, g2, g3⟩ := reroot R hz R₀ hz₀ h2 h1
        have hu : u ∈ B := (hmB u).2 ⟨⟨g1, by rcases g3 with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [h2, sg_mem R hz w]⟩, by rw [g2]; exact h3⟩
        rcases g3 with ⟨rfl, -⟩ | ⟨-, g4⟩
        · exact mem_union_left _ hu
        · exact mem_union_right _ (mem_image.2 ⟨u, hu, g4⟩)
  -- a skeleton vertex far away from `Y`
  obtain ⟨y, hy, hyY⟩ := exists_mem_not_mem_of_card_lt_card (lt_of_le_of_lt ((ball_card y2).trans (by rw [← hP])) y1)
  obtain ⟨R⟩ := Prune.rooted hG y
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := y3 y R hy
  have hne : ∀ i ≤ t, (sg R)^[i] w ≠ y := fun i hi h => hyY (mem_ball_iff.2 ⟨w, w3, ball_sub hi _ (h ▸ sg_ball R hy w i)⟩)
  have hsk : ∀ i, (sg R)^[i] w ∈ skel G := fun i => by
    cases i with
    | zero => exact w1
    | succ i => rw [Function.iterate_succ_apply']; exact sg_mem R hy _
  have hrk : ∀ i, 1 ≤ i → i ≤ t + 1 → Prune.rank G y ((sg R)^[i] w) < Prune.rank G y w := fun i => by
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro _ hi
      rw [Function.iterate_succ_apply']
      have h1 := sg_rank R hy (hne i (by omega))
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact h1
      · exact h1.trans (ih h0 (by omega))
  exact ⟨y, hy, R, w, w1, w4, fun i hi => ⟨hne i hi, hsk i, hd y R hy w w1 w2 w4 _ (ball_sub (by omega) _ (sg_ball R hy w i)), fun u hu => by
    by_cases h2 : G.degree u = 2
    · rw [h2]; exact hd2
    · refine hd y R hy w w1 w2 w4 _ (ball_sub (Nat.succ_le_succ hi) _ ?_)
      rw [ball_succ]; exact mem_union_right _ (mem_biUnion.2 ⟨_, sg_ball R hy w i, mem_nbs.2 ⟨u, hu, .here h2⟩⟩), fun u v hu hv => by
    by_cases h2 : G.degree v = 2
    · rw [h2]; exact hd2
    by_cases h3 : v = (sg R)^[i] w
    · rw [h3]; exact hd y R hy w w1 w2 w4 _ (ball_sub (by omega) _ (sg_ball R hy w i))
    refine hd' y R hy w w1 w2 w4 _ (ball_sub (Nat.succ_le_succ (Nat.succ_le_succ hi)) _ ?_)
    by_cases h4 : G.degree u = 2
    · refine ball_sub (Nat.le_succ _) _ ?_
      rw [ball_succ]; exact mem_union_right _ (mem_biUnion.2 ⟨_, sg_ball R hy w i, mem_nbs.2 ⟨u, hu, .next h4 hv h3 (.here h2)⟩⟩)
    · rw [ball_succ]; refine mem_union_right _ (mem_biUnion.2 ⟨u, ?_, mem_nbs.2 ⟨v, hv, .here h2⟩⟩)
      rw [ball_succ]; exact mem_union_right _ (mem_biUnion.2 ⟨_, sg_ball R hy w i, mem_nbs.2 ⟨u, hu, .here h4⟩⟩)⟩, fun i h1 h2 => w5 _ (hsk i) (hne i h2) (hrk i h1 (by omega))⟩

/-! ### Roads -/

/-- A path of `G` with its skeleton vertices at the positions `s 0 = 0 < s 1 < … < s (t+1)`; degrees at distance at most two from the first `t+1` of them are at most `d`. -/
structure Road (G : SimpleGraph (Fin n)) (P : ℕ → Fin n) (s : ℕ → ℕ) (t d : ℕ) : Prop where
  s0 : s 0 = 0
  mono : ∀ i ≤ t, s i < s (i+1)
  adj : ∀ k < s (t+1), G.Adj (P k) (P (k+1))
  inj : Set.InjOn P (Set.Iic (s (t+1)))
  two : ∀ i ≤ t, ∀ k, s i < k → k < s (i+1) → G.degree (P k) = 2
  skel : ∀ i ≤ t, G.degree (P (s i)) ≠ 2 ∧ G.degree (P (s i)) ≤ d
  near : ∀ i ≤ t, ∀ u, G.Adj (P (s i)) u → G.degree u ≤ d
  near2 : ∀ i ≤ t, ∀ u v, G.Adj (P (s i)) u → G.Adj u v → G.degree v ≤ d

/-- The path towards the root, with the chain lengths. -/
theorem road_of (R : Prune.Rooted G z) (hz : z ∈ skel G) {w : Fin n} {t d : ℕ}
    (h : ∀ i ≤ t, (sg R)^[i] w ≠ z ∧ (sg R)^[i] w ∈ skel G ∧ G.degree ((sg R)^[i] w) ≤ d ∧ (∀ u, G.Adj ((sg R)^[i] w) u → G.degree u ≤ d) ∧ ∀ u v, G.Adj ((sg R)^[i] w) u → G.Adj u v → G.degree v ≤ d) :
    Road G (fun k => R.p^[k] w) (fun i => ∑ j ∈ range i, upLen R (skel G) ((sg R)^[j] w)) t d := by
  have hs : ∀ i, R.p^[∑ j ∈ range i, upLen R (skel G) ((sg R)^[j] w)] w = (sg R)^[i] w := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [sum_range_succ, add_comm, Function.iterate_add_apply, ih, Function.iterate_succ_apply']; rfl
  have hin : ∀ i ≤ t, ∀ k, k < upLen R (skel G) ((sg R)^[i] w) → R.p^[(∑ j ∈ range i, upLen R (skel G) ((sg R)^[j] w)) + k] w ≠ z ∧
      (1 ≤ k → R.p^[(∑ j ∈ range i, upLen R (skel G) ((sg R)^[j] w)) + k] w ∉ skel G) := fun i hi k hk => by
    rw [add_comm, Function.iterate_add_apply, hs]
    have h1 := (upLen_spec R hz ((sg R)^[i] w)).2.2 k
    refine ⟨fun h2 => ?_, fun h0 => h1 h0 hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact (h i hi).1 h2
    · exact h1 h0 hk (by rw [h2]; exact hz)
  have hne : ∀ i ≤ t + 1, ∀ k < ∑ j ∈ range i, upLen R (skel G) ((sg R)^[j] w), R.p^[k] w ≠ z := fun i => by
    induction i with
    | zero => intro _ k hk; simp at hk
    | succ i ih =>
      intro hi k hk
      rcases Nat.lt_or_ge k (∑ j ∈ range i, upLen R (skel G) ((sg R)^[j] w)) with h1 | h1
      · exact ih (by omega) k h1
      · rw [sum_range_succ] at hk
        have := (hin i (by omega) (k - ∑ j ∈ range i, upLen R (skel G) ((sg R)^[j] w)) (by omega)).1
        rwa [Nat.add_sub_cancel' h1] at this
  have hinj : ∀ a b, a < b → b ≤ ∑ j ∈ range (t+1), upLen R (skel G) ((sg R)^[j] w) → R.p^[a] w ≠ R.p^[b] w := fun a b hab hb he => by
    have h1 := rank_iter_lt R (hne (t+1) le_rfl a (by omega)) (b-a-1)
    rw [← Function.iterate_add_apply, show b-a-1+1+a = b by omega, ← he] at h1; omega
  refine ⟨rfl, fun i _ => ?_, fun k hk => ?_, fun a ha b hb he => ?_, fun i hi k h1 h2 => ?_, fun i hi => ?_, fun i hi u hu => ?_, fun i hi u v hu hv => ?_⟩
  · show ∑ j ∈ range i, _ < ∑ j ∈ range (i+1), _
    rw [sum_range_succ]; have := (upLen_spec R hz ((sg R)^[i] w)).1; omega
  · show G.Adj (R.p^[k] w) (R.p^[k+1] w)
    rw [Function.iterate_succ_apply']; exact R.step _ (hne (t+1) le_rfl k hk)
  · rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd he (hinj a b h1 hb)
    · exact h1
    · exact absurd he.symm (hinj b a h1 ha)
  · have h2 : k < ∑ j ∈ range (i+1), upLen R (skel G) ((sg R)^[j] w) := h2
    have h1 : ∑ j ∈ range i, upLen R (skel G) ((sg R)^[j] w) < k := h1
    rw [sum_range_succ] at h2
    have := (hin i hi (k - ∑ j ∈ range i, upLen R (skel G) ((sg R)^[j] w)) (by omega)).2 (by omega)
    rw [Nat.add_sub_cancel' h1.le] at this; exact skel_two _ this
  · show G.degree (R.p^[_] w) ≠ 2 ∧ G.degree (R.p^[_] w) ≤ d
    rw [hs]; exact ⟨mem_skel.1 (h i hi).2.1, (h i hi).2.2.1⟩
  · have hu : G.Adj (R.p^[_] w) u := hu
    rw [hs] at hu; exact (h i hi).2.2.2.1 u hu
  · have hu : G.Adj (R.p^[_] w) u := hu
    rw [hs] at hu; exact (h i hi).2.2.2.2 u v hu hv

namespace Road
variable {P : ℕ → Fin n} {s : ℕ → ℕ} {t d : ℕ} (h : Road G P s t d)
include h

theorem s_lt {i j : ℕ} (hij : i < j) (hj : j ≤ t + 1) : s i < s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := h.mono j (by omega)
    rcases Nat.lt_or_ge i j with h2 | h2
    · exact (ih h2 (by omega)).trans h1
    · rwa [show i = j by omega]

theorem s_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ t + 1) : s i ≤ s j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | h1
  · exact le_rfl
  · exact (h.s_lt h1 hj).le

theorem pi {i j : ℕ} (hi : i ≤ s (t+1)) (hj : j ≤ s (t+1)) (e : P i = P j) : i = j := h.inj (Set.mem_Iic.2 hi) (Set.mem_Iic.2 hj) e

/-- Every position lies in a chain. -/
theorem loc {k : ℕ} : ∀ {j : ℕ}, j ≤ t + 1 → k < s j → ∃ i < j, s i ≤ k ∧ k < s (i+1)
  | 0, _, hk => by rw [h.s0] at hk; omega
  | j + 1, hj, hk => by
    rcases Nat.lt_or_ge k (s j) with h1 | h1
    · obtain ⟨i, h2, h3⟩ := loc (by omega) h1; exact ⟨i, by omega, h3⟩
    · exact ⟨j, by omega, h1, hk⟩

/-- Neighbours of a path vertex of degree two. -/
theorem nb {k : ℕ} (h1 : 1 ≤ k) (h2 : k < s (t+1)) (hk : G.degree (P k) = 2) {u : Fin n} (hu : G.Adj (P k) u) : u = P (k-1) ∨ u = P (k+1) := by
  have h4 : ({P (k-1), P (k+1)} : Finset (Fin n)) = G.neighborFinset (P k) := by
    refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · rw [mem_neighborFinset]
      rcases mem_insert.1 hw with rfl | hw
      · have := h.adj (k-1) (by omega); rw [show k-1+1 = k by omega] at this; exact this.symm
      · rw [mem_singleton.1 hw]; exact h.adj k h2
    · rw [card_neighborFinset_eq_degree, hk, card_pair fun e => by have := h.pi (by omega) h2 e; omega]
  have h5 : u ∈ G.neighborFinset (P k) := (G.mem_neighborFinset _ _).2 hu
  rw [← h4] at h5
  simpa using h5

/-- An inner skeleton vertex of the road has a neighbour off the road. -/
theorem side {k : ℕ} (h1 : 1 ≤ k) (h2 : k < s (t+1)) (hk : G.degree (P k) ≠ 2) : ∃ u, G.Adj (P k) u ∧ u ≠ P (k-1) ∧ u ≠ P (k+1) := by
  by_contra hc
  push_neg at hc
  have h4 : ({P (k-1), P (k+1)} : Finset (Fin n)) = G.neighborFinset (P k) := by
    ext u; rw [mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · have := h.adj (k-1) (by omega); rw [show k-1+1 = k by omega] at this; exact this.symm
      · exact h.adj k h2
    · intro hu; exact Classical.or_iff_not_imp_left.2 (hc u hu)
  apply hk
  rw [← card_neighborFinset_eq_degree, ← h4, card_pair fun e => by have := h.pi (by omega) h2 e; omega]

end Road

end LargeTrees.LongChains
