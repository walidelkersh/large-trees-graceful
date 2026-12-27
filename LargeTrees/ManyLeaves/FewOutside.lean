import LargeTrees.ManyLeaves.FewLeaves
import LargeTrees.ManyLeaves.Orbits
import LargeTrees.ManyLeaves.Sections

/-!
# Trees whose leaves are nearly all at one vertex (`degree.tex`, case `D = o(N)`)

All parameters are constants depending on the share of the largest pile; the few other leaves stay in
the core.
-/

open Finset RandomTree

namespace LargeTrees.ManyLeaves

open Anchor

theorem sum_enum {M : Type*} [AddCommMonoid M] (A : Finset ℕ) {a idx : ℕ → ℕ}
    (h1 : ∀ i < A.card, a i ∈ A ∧ idx (a i) = i) (h2 : ∀ v ∈ A, idx v < A.card ∧ a (idx v) = v)
    (φ : ℕ → M) : ∑ i ∈ range A.card, φ (a i) = ∑ x ∈ A, φ x :=
  sum_bij' (fun i _ => a i) (fun x _ => idx x) (fun i hi => (h1 i (mem_range.1 hi)).1)
    (fun x hx => mem_range.2 (h2 x hx).1) (fun i hi => (h1 i (mem_range.1 hi)).2)
    (fun x hx => (h2 x hx).2) fun _ _ => rfl

open scoped Classical in
/-- Case (b) with only arithmetic conditions left. `c` is the core, `q` bounds the number of
sections. -/
theorem graceful_of_params {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree) (z : Fin n)
    (E : Finset (Fin n)) (hE : ∀ v ∈ E, G.Adj z v ∧ G.degree v = 1)
    {L H M w p s q c D : ℕ} (hL : 0 < L) (hLH : L ∣ H) (hHM : H ∣ M) (hM : Odd M) (hM0 : 0 < M)
    (hw : Even w) (hw5 : 5 ≤ w) (hp : 0 < p) (hpH : (2 : ZMod H) ^ p = 1)
    (R : Finset (ZMod L)) (h0R : 0 ∉ R) (hR2 : ∀ x ∈ R, 2 * x ∈ R) (hRn : ∀ x ∈ R, -x ∈ R)
    (hR : ∀ V S : ZMod L, ∃ Y : ZMod L,
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R)
    (hc : c = n - E.card) (hD : D = leafCount G - E.card) (hq : q = c / (2 * w + 50))
    (hqM : 2 * q ≤ M / L * (L - (R.card + 1)))
    (hs : 43 * q + (2 * w + 50) * (p * (M / H) + 2 * D + 1) ≤ s) (hsc : s < c)
    (F A g : ℤ) (hF : kap * (3 * (s : ℤ) + 1) ≤ F) (hA : 4097 * F ≤ A)
    (hB : 3 ^ 21 * (4 * (s : ℤ) + 8) + s ≤ F) (hg : (L : ℤ) * (400 * (q + 1)) ≤ g)
    (hU : ((w : ℤ) + 9) * M + g ≤ 2 * L * (A - 901 * F))
    (hcc : 2 * L * (61 * F) + g ≤ ((w : ℤ) + 1) * M) (hN : 2 * L * A < n) : Graceful G := by
  have hLM : L ∣ M := hLH.trans hHM
  obtain ⟨T⟩ := Prune.rooted ht z
  obtain ⟨N, y, hyN, hyE, hyinj, hch, hbare⟩ := exists_sections ht T E hE (ℓ := 2 * w + 50) (by omega)
  obtain ⟨S, hSX, hScl, hS1, hS2⟩ := exists_orbits hL hLH hHM hM hM0 hp hpH (insert 0 R)
    (mem_insert_self _ _)
    (fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      · rw [mul_zero]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hR2 x hx))
    (fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      · rw [neg_zero]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hRn x hx))
    (min N q) (by rw [card_insert_of_not_mem h0R]; exact (by omega : 2 * min N q ≤ 2 * q).trans hqM)
  obtain ⟨a, idx, ha1, ha2, -⟩ := BoundedSkeleton.enum 0 S id Function.injective_id.injOn
  have : NeZero L := ⟨hL.ne'⟩
  have hSN : S.card ≤ N := hS1.trans (min_le_left _ _)
  have hSq : S.card ≤ q := hS1.trans (min_le_right _ _)
  -- doubling is a permutation modulo `L`, of order dividing `p`
  have hpL : (2 : ZMod L) ^ p = 1 := by
    have := congrArg (ZMod.castHom hLH (ZMod L)) hpH
    rwa [map_pow, map_ofNat, map_one] at this
  have hpow : ∀ j : ℕ, ∀ x ∈ R, 2 ^ j * x ∈ R := fun j => by
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ', mul_assoc]; exact hR2 _ (ih x hx)
  have hhalf : ∀ x : ZMod L, 2 * x ∈ R → x ∈ R := fun x hx => by
    have := hpow (p - 1) _ hx
    rwa [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, hpL, one_mul] at this
  have hhalf0 : ∀ x : ZMod L, 2 * x = 0 → x = 0 := fun x hx => by
    have : (2 : ZMod L) ^ (p - 1) * (2 * x) = 0 := by rw [hx, mul_zero]
    rwa [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, hpL, one_mul] at this
  have hzE : z ∉ E := fun h => G.loopless z (hE z h).1
  have only : ∀ v ∈ E, ∀ u, G.Adj v u → u = z := fun v hv u hu => by
    obtain ⟨x, hx⟩ := card_eq_one.1 ((G.card_neighborFinset_eq_degree v).trans (hE v hv).2)
    have h1 : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).2 hu
    have h2 : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).2 (hE v hv).1.symm
    rw [hx, mem_singleton] at h1 h2
    rw [h1, h2]
  -- enough sections
  have hcs : c ≤ s + S.card * (2 * w + 7) := by
    have h1 : c ≤ (2 * w + 50) * min N q + (2 * w + 50) * (2 * D + 1) := by
      rcases le_total N q with h | h
      · rw [min_eq_left h, ← hD] at *
        have e : (2 * w + 50) * (2 * D + 1) = (2 * w + 50) * (2 * D) + (2 * w + 50) := by ring
        omega
      · rw [min_eq_right h, hq]
        have h2 := Nat.lt_mul_div_succ c (show 0 < 2 * w + 50 by omega)
        rw [Nat.mul_add, Nat.mul_one] at h2
        have e : (2 * w + 50) * (2 * D + 1) = (2 * w + 50) * (2 * D) + (2 * w + 50) := by ring
        omega
    have h2 := Nat.mul_le_mul_left (2 * w + 50) hS2
    have e1 : (2 * w + 50) * (S.card + p * (M / H)) =
        S.card * (2 * w + 7) + 43 * S.card + (2 * w + 50) * (p * (M / H)) := by ring
    have e2 : (2 * w + 50) * (p * (M / H) + 2 * D + 1) =
        (2 * w + 50) * (p * (M / H)) + (2 * w + 50) * (2 * D + 1) := by ring
    omega
  have hr : 1 ≤ S.card := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h] at hcs; omega
    · exact h
  have hbal := cls_balance w M hM S (fun x hx => ⟨(hSX x hx).1, (hSX x hx).2.1⟩) hScl
  refine graceful_few_leaves T Eᶜ ∅ (mem_compl.2 hzE) (disjoint_empty_right _) (fun v hv => ?_)
    (fun v hv => absurd hv (not_mem_empty v))
    (fun v hv _ => T.first (hE v (by simpa using hv)).1) (fun c => by simp)
    hL hLM hM hw hw5 hr R (univ \ insert 0 R) hR
    (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (mem_insert_of_mem hx))
    (fun x hx => ?_) (fun x hx => ?_) h0R (fun h => (mem_sdiff.1 h).2 (mem_insert_self _ _))
    a (fun i hi => ?_) (fun i hi i' hi' e => ?_) ?_ y
    (fun i hi k hk => ⟨mem_compl.2 (hyE i (by omega) k hk).1, (hyE i (by omega) k hk).2⟩)
    (fun i hi k hk i' hi' k' hk' => hyinj i (by omega) k hk i' (by omega) k' hk')
    (fun i hi k hk => hch i (by omega) k hk) (fun i hi k hk => hbare i (by omega) k hk)
    (fun i hi v hv => absurd hv (not_mem_empty v)) F A (4 * (s : ℤ) + 8) g s ?_ hF hA hB
    (by simp) (by simp) ?_ hU hcc hN
  · by_cases hvz : v = z
    · rw [hvz, T.top]; exact mem_compl.2 hzE
    · exact mem_compl.2 fun h' => hvz (only _ h' v (T.step v hvz).symm)
  · refine mem_sdiff.2 ⟨mem_univ _, fun h => (mem_sdiff.1 hx).2 ?_⟩
    rcases mem_insert.1 h with h | h
    · rw [hhalf0 x h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (hhalf x h)
  · refine mem_sdiff.2 ⟨mem_univ _, fun h => (mem_sdiff.1 hx).2 ?_⟩
    rcases mem_insert.1 h with h | h
    · rw [neg_eq_zero.1 h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (neg_neg x ▸ hRn _ h)
  · obtain ⟨h1, h2, h3⟩ := hSX _ (ha1 i hi).1
    exact ⟨h1, h2, mem_sdiff.2 ⟨mem_univ _, h3⟩⟩
  · rw [← (ha1 i hi).2, ← (ha1 i' hi').2, e]
  · rw [sum_enum S ha1 ha2 fun x : ℕ => cls w M x,
      sum_enum S ha1 ha2 fun x : ℕ => cls w M (2 * (x : ℤ))]
    exact hbal.symm
  · rwa [card_compl, Fintype.card_fin, ← hc]
  · refine le_trans ?_ hg
    have : (S.card : ℤ) ≤ q := by exact_mod_cast hSq
    have hL0 : (0 : ℤ) ≤ L := by positivity
    nlinarith

end LargeTrees.ManyLeaves
