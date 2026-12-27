import LargeTrees.ManyLeaves.FewOutside
import LargeTrees.ManyLeaves.PortCases
import LargeTrees.ManyLeaves.Prepare

/-!
# Trees with two large piles of leaves (`degree.tex`, case `D = Ω(N)`, second pile linear)

`graceful_of_piles` leaves only arithmetic conditions, in terms of the core size `c` and the number `k`
of leaf parents.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

namespace LargeTrees.ManyLeaves

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Parameters for a core of `c` vertices in a tree with `k` leaf parents. -/
structure PileParams {L : ℕ} (n c k M H w p q P W s J : ℕ) (R Z : Finset (ZMod L)) : Prop where
  hL : 0 < L
  hLH : L ∣ H
  hHM : H ∣ M
  hM : Odd M
  hM0 : 0 < M
  hw : Even w
  hw5 : 5 ≤ w
  hp : 0 < p
  hpH : (2 : ZMod H) ^ p = 1
  hR : ∀ V S : ZMod L, ∃ Y : ZMod L,
    Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R
  hRZ : Disjoint R Z
  hRn : ∀ z ∈ R, -z ∈ R
  hZ2 : ∀ z ∈ Z, 2 * z ∈ Z
  hZn : ∀ z ∈ Z, -z ∈ Z
  h0R : 0 ∉ R
  h0Z : 0 ∉ Z
  hq : q = c / (2 * w + 20)
  hqZ : 2 * q ≤ M / L * Z.card
  hs : 2 * q + (2 * w + 20) * (p * (M / H) + 4 * k + 7) ≤ s
  hPL : 4 * L ∣ P
  hW : L * (1000 * (s + 6 * q + 1)) ≤ W
  hWs : 16 * L * (256 * s + 1032) ≤ W
  hWP : 8 * W < P
  hU : (w + 9) * M + L * (400 * (q + 1)) + 2 * W ≤ P
  hc : 2 * W + L * (400 * (q + 1)) ≤ (w + 1) * M
  hPn : P + 2 * W < n
  hJ : 1 ≤ J

/-- Conditions on the pile `a` at the vertex labelled `0` and the pile `b` at the vertex labelled `P`. -/
def PileSlack {L : ℕ} (n c q P s J : ℕ) (R Z : Finset (ZMod L)) (a b : ℕ) : Prop :=
  n + J * (2 * (s + 6 * q) + 1) ≤ J * b ∧
    n - c - a + 20 * (J + 1) ^ 3 * (4 * L * (256 * s + 1032) + (3 * (s + 6 * q) + 4) + L) ≤
      (L - R.card - Z.card) * (P / L)

/-- Vertices with a child lie in the core. -/
theorem parent_mem {v : Fin n} (T₀ : Prune.Rooted G v) {C : Finset (Fin n)} (hv : v ∈ C)
    (hC1 : ∀ x, x ∉ C → G.degree x = 1) (x : Fin n) : T₀.p x ∈ C := by
  by_contra h1
  by_cases hxv : x = v
  · rw [hxv, T₀.top] at h1; exact h1 hv
  have hpv : T₀.p x ≠ v := fun e => h1 (by rw [e]; exact hv)
  have h2 := leaf_unique (hC1 _ h1) (T₀.step x hxv).symm (T₀.step _ hpv)
  have h3 := T₀.decrease x hxv
  have h4 := T₀.decrease _ hpv
  rw [← h2] at h4; omega
set_option maxHeartbeats 1000000 in
theorem graceful_of_rooted_piles (ht : G.IsTree) (hn : 2 ≤ n) {v : Fin n} (T₀ : Prune.Rooted G v)
    (u : Fin n) (huv : u ≠ v) (C X : Finset (Fin n)) (hu : u ∈ C) (hv : v ∈ C)
    (hC1 : ∀ x, x ∉ C → G.degree x = 1)
    (hCu : (univ.filter fun y => y ∉ C ∧ G.Adj u y).card = pile G u)
    (hCv : (univ.filter fun y => y ∉ C ∧ G.Adj v y).card = pile G v)
    (heven : ∀ x, x ≠ u → x ≠ v → Even (univ.filter fun y => y ∉ C ∧ G.Adj x y).card)
    (hCc : C.card + leafCount G ≤ n + 2 * (leafParents G).card)
    (hXc : X.card ≤ 5) (huX : u ∈ X) (hwX : T₀.p u ∈ X) (hzX : T₀.p (T₀.p u) ∈ X)
    (hcase : T₀.p u = v ∨ T₀.p (T₀.p u) ≠ v ∨ (∃ x ∈ C, x ∈ X ∧ x ≠ u ∧ T₀.p x = T₀.p u) ∨
      ((∀ x ∈ C, T₀.p x = T₀.p u → x = u) ∧
        ∃ x y₀, y₀ ∈ C ∧ x ∈ X ∧ y₀ ∈ X ∧ x ≠ v ∧ y₀ ≠ v ∧ T₀.p x = u ∧ T₀.p y₀ = x))
    {L M H w p q P W s J : ℕ} {R Z : Finset (ZMod L)}
    (h : PileParams n C.card (leafParents G).card M H w p q P W s J R Z)
    (hsl : PileSlack n C.card q P s J R Z (pile G u) (pile G v)) : Graceful G := by
  have : NeZero L := ⟨h.hL.ne'⟩
  have hLM : L ∣ M := h.hLH.trans h.hHM
  have hcl := parent_mem T₀ hv hC1
  have hdem : ∀ x, demand T₀.p C x = (univ.filter fun y => y ∉ C ∧ G.Adj x y).card := fun x => by
    unfold demand
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun hz => ?_
    have hzv : z ≠ v := fun e => hz (e ▸ hv)
    exact ⟨fun e => by rw [← e]; exact (T₀.step z hzv).symm, fun e => leaf_unique (hC1 z hz) (T₀.step z hzv) e.symm⟩
  have hsum : ∑ x ∈ C.erase u, demand T₀.p C x = n - C.card - pile G u := by
    have h1 := card_eq_sum_card_fiberwise (s := Cᶜ) (f := T₀.p) (t := C) fun x _ => hcl x
    rw [card_compl, Fintype.card_fin] at h1
    have h2 : ∀ x, (Cᶜ.filter fun z => T₀.p z = x).card = demand T₀.p C x := fun x => by
      unfold demand; congr 1; ext z; simp
    simp only [h2] at h1
    rw [← add_sum_erase _ _ hu, hdem u, hCu] at h1
    omega
  obtain ⟨N, y, hyN, hy1, hyinj, hch, hbare⟩ :=
    exists_bare_sections ht hn T₀ X (ℓ := 2 * w + 20) (by omega)
  obtain ⟨A, A1, A2, A3, A4⟩ := exists_orbits h.hL h.hLH h.hHM h.hM h.hM0 h.hp h.hpH (univ \ Z)
    (mem_sdiff.2 ⟨mem_univ _, h.h0Z⟩)
    (fun x hx => mem_sdiff.2 ⟨mem_univ _, fun h1 => (mem_sdiff.1 hx).2 (by
      -- `Z` is closed under doubling, a permutation, hence under halving
      have h2 : Z.image (fun z => 2 * z) = Z := by
        refine eq_of_subset_of_card_le (image_subset_iff.2 h.hZ2) (card_image_of_injOn ?_).ge
        intro a _ b _ e
        have h3 : IsUnit (2 : ZMod L) := by
          have := (ZMod.isUnit_iff_coprime 2 L).2 (Nat.coprime_two_left.2 (h.hM.of_dvd_nat hLM))
          simpa using this
        exact h3.mul_left_cancel e
      rw [← h2] at h1
      obtain ⟨z, hz, e⟩ := mem_image.1 h1
      have h3 : IsUnit (2 : ZMod L) := by
        have := (ZMod.isUnit_iff_coprime 2 L).2 (Nat.coprime_two_left.2 (h.hM.of_dvd_nat hLM))
        simpa using this
      rwa [← h3.mul_left_cancel e])⟩)
    (fun x hx => mem_sdiff.2 ⟨mem_univ _, fun h1 => (mem_sdiff.1 hx).2
      (neg_neg x ▸ h.hZn _ h1)⟩)
    (min N q) (by
      rw [card_sdiff (subset_univ _), card_univ, ZMod.card]
      have h1 : Z.card ≤ L := (card_le_univ Z).trans (ZMod.card L).le
      rw [show L - (L - Z.card) = Z.card by omega]
      exact le_trans (by omega) h.hqZ)
  obtain ⟨a, idx, a1, a2, -⟩ := BoundedSkeleton.enum 0 A id Function.injective_id.injOn
  have hAN : A.card ≤ N := A3.trans (min_le_left _ _)
  have hAq : A.card ≤ q := A3.trans (min_le_right _ _)
  have hcls := cls_balance w M h.hM A (fun x hx => ⟨(A1 x hx).1, (A1 x hx).2.1⟩) A2
  have hLm : ∀ c, L * (400 * (A.card + 1)) + c ≤ L * (400 * (q + 1)) + c := fun c =>
    Nat.add_le_add_right (Nat.mul_le_mul_left L (by omega)) c
  have hP : PortParams n M w A.card P W s R Z a :=
    { hL := h.hL, hLM := hLM, hM := h.hM, hw := h.hw, hw5 := h.hw5, hR := h.hR, hRZ := h.hRZ,
      hRn := h.hRn, hZ2 := h.hZ2, hZn := h.hZn, h0R := h.h0R, h0Z := h.h0Z
      ha := fun i hi => by
        obtain ⟨h1, h2, h3⟩ := A1 _ (a1 i hi).1
        exact ⟨h1, h2, by simpa using h3⟩
      hainj := fun i hi i' hi' e => by rw [← (a1 i hi).2, ← (a1 i' hi').2, e]
      hcls := by
        rw [sum_enum A a1 a2 fun x : ℕ => cls w M x, sum_enum A a1 a2 fun x : ℕ => cls w M (2 * (x : ℤ))]
        exact hcls.symm
      hPL := h.hPL
      hW := (Nat.mul_le_mul_left L (by omega)).trans h.hW
      hWs := h.hWs, hWP := h.hWP
      hU := by have := hLm 0; have := h.hU; omega
      hc := by have := hLm 0; have := h.hc; omega
      hPn := h.hPn }
  obtain ⟨hb, hslk⟩ := hsl
  have hle : 2 * (s + 6 * A.card) + 1 ≤ 2 * (s + 6 * q) + 1 := by omega
  refine graceful_of_sections T₀ u huv C X hu hv hcl (fun x _ h1 h2 => by rw [hdem]; exact heven x h1 h2)
    huX hwX hzX hcase hP y (fun i hi k hk => ?_)
    (fun i hi k hk i' hi' k' hk' => hyinj i (by omega) k hk i' (by omega) k' hk')
    (fun i hi k hk => hch i (by omega) k hk) (fun i hi k hk => hbare i (by omega) k hk) ?_ h.hJ
    ?_ ?_ ?_
  · obtain ⟨h1, h2, h3, h4⟩ := hy1 i (by omega) k hk
    refine ⟨by_contra fun h5 => by rw [hC1 _ h5] at h4; omega, h1, h3, ?_⟩
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ h5 => h2 (mem_filter.2 ⟨mem_univ _, z, ?_, hC1 z h5.1⟩))
    rw [← h5.2]; exact (T₀.step z fun e => h5.1 (e ▸ hv)).symm
  · have h1 : C.card < (2 * w + 20) * (q + 1) := by
      rw [h.hq]; exact Nat.lt_mul_div_succ _ (by omega)
    have h2 : (2 * w + 20) * min N q ≤ (2 * w + 20) * A.card + (2 * w + 20) * (p * (M / H)) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ A4
    have h3 := h.hs
    have h4 := Nat.mul_le_mul_left (2 * w + 20) (Nat.add_le_add_right hXc (3 * (leafParents G).card))
    have e1 : (2 * w + 20) * (p * (M / H) + 4 * (leafParents G).card + 7) =
        (2 * w + 20) * (p * (M / H)) + (2 * w + 20) * (5 + 3 * (leafParents G).card) +
          ((2 * w + 20) * (leafParents G).card + (2 * w + 20) * 2) := by ring
    have e2 : (2 * w + 20) * A.card = A.card * (2 * w + 18) + 2 * A.card := by ring
    have e3 : (2 * w + 20) * (q + 1) = (2 * w + 20) * q + (2 * w + 20) := by ring
    have e4 : 2 * (leafParents G).card ≤ (2 * w + 20) * (leafParents G).card :=
      Nat.mul_le_mul_right _ (by omega)
    rcases le_total N q with h5 | h5
    · rw [min_eq_left h5] at h2; omega
    · rw [min_eq_right h5] at h2; omega
  · rw [hsum, hdem v, hCv]
    have := Nat.mul_le_mul_left J hle
    omega
  · rw [hdem v, hCv]
    refine hle.trans (Nat.le_of_mul_le_mul_left ?_ h.hJ)
    omega
  · rw [hsum]
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _) hslk
    omega

end LargeTrees.ManyLeaves
