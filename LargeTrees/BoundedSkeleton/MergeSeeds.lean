import LargeTrees.BoundedSkeleton.Seeds

/-!
# Orienting and merging seeds (Younso, `alpha_tail_merge.tex`, "The exchange")

AT.4 `Seed.orient`: any prescribed sides for a core vertex and the tip, at order at most `6n`.
AT.5 `Seed.merge`: seeds on disjoint cores joined by one target edge `uw` give a seed of the union at the
first root, of order at most `2048 (n_F + n_B)`. The bookkeeping is in `Seed.join` (block join of `F`
into `B` linking `u` to `w`, then the first edge of the `B` tail is exchanged for the edge from the `F`
tip to the end of the `B` tail, of equal length).
-/

namespace LargeTrees.BoundedSkeleton

open Multiset
open scoped Classical

/-- Exchange one edge for another of the same length that also crosses the cut. -/
theorem IsAlpha.swap {L : Multiset ℕ} {e₁ e₂ : Sym2 ℕ} {R : Multiset (Sym2 ℕ)} {n a : ℕ}
    (h : IsAlpha L (e₁ ::ₘ R) n a) (hl : len e₂ = len e₁)
    (hc : ∃ x y, e₂ = s(x, y) ∧ x < a ∧ a ≤ y ∧ y < n) : IsAlpha L (e₂ ::ₘ R) n a where
  labels := h.labels
  lengths := by rw [Multiset.map_cons, hl, ← Multiset.map_cons]; exact h.lengths
  cross := fun e he => (mem_cons.1 he).elim (fun h' => h' ▸ hc)
    fun he => h.cross e (mem_cons_of_mem he)
  cut_le := h.cut_le

theorem map_range_rev {β : Type*} (N : ℕ) (F : ℕ → β) :
    (range N).map (fun j => F (N - 1 - j)) = (range N).map F := by
  rw [show (fun j => F (N - 1 - j)) = F ∘ (fun j => N - 1 - j) from rfl, ← map_map,
    map_range_self (fun x hx => by omega) (fun x hx y hy h => by omega)]

theorem pathE_succ (M : ℕ) (ρ : ℕ → ℕ) (hM : 1 ≤ M) :
    pathE (M + 1) ρ = s(ρ 0, ρ 1) ::ₘ (range (M - 1)).map fun k => s(ρ (k + 1), ρ (k + 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  unfold pathE
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, add_comm k 1, range_add, Multiset.map_add, map_map,
    show range 1 = {0} from rfl, map_singleton, singleton_add]
  congr 1
  exact map_congr rfl fun j _ => by
    show s(ρ (1 + j), ρ (1 + j + 1)) = s(ρ (j + 1), ρ (j + 2))
    rw [show 1 + j = j + 1 by omega]

section Seeds

variable {V : Type*} {T : SimpleGraph V}

theorem map_inner_congr {C : Finset V} {f f' : V → ℕ} (h : ∀ v ∈ C, f' v = f v) :
    (inner T C).val.map (Sym2.map f') = (inner T C).val.map (Sym2.map f) :=
  map_congr rfl fun e he => by
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hx, hy, -⟩ := mem_inner.1 (by simpa using he)
      rw [Sym2.map_pair_eq, Sym2.map_pair_eq, h x hx, h y hy]

/-- The first tail edge has a length in `1..n-1`. -/
theorem Seed.first_len {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) : 1 ≤ len s(ρ 0, ρ 1) ∧ len s(ρ 0, ρ 1) < n := by
  have he : s(ρ 0, ρ 1) ∈ seedE T C f t ρ := by
    rw [seedE, pathE_succ _ _ S.tail_pos]
    exact mem_add.2 (Or.inr (mem_cons_self _ _))
  have := mem_map_of_mem len he
  rw [S.alpha.lengths, mem_lens] at this
  exact this

/-- **Join with exchange.** Block join of `F` (inner, low port `u`) into `B` (outer, cut `b`,
high port `w` at offset `f u`), then exchange the first edge of the `B` tail for the edge from the
`F` tip to the end of the `B` tail. The new tail runs through the `F` tail, then back along the
`B` tail. -/
theorem Seed.join {CF CB : Finset V} {rF rB u w : V} {f g : V → ℕ} {t s : ℕ} {ρ σ : ℕ → ℕ}
    {n a m b : ℕ} (F : Seed T CF rF f t ρ n a) (B : Seed T CB rB g s σ m b) (hu : u ∈ CF)
    (hw : w ∈ CB) (hd : Disjoint CF CB)
    (hcut : (inner T (CF.disjUnion CB hd)).val =
      s(u, w) ::ₘ ((inner T CF).val + (inner T CB).val))
    (hul : f u < a) (hwh : g w = b + f u) (hy : ρ t < a) (hend : b ≤ σ s)
    (hlen : σ s - ρ t - b = len s(σ 0, σ 1)) :
    Seed T (CF.disjUnion CB hd) rF (fun z => if z ∈ CF then f z + b else raise b n (g z)) (t + s)
      (tcat t ((· + b) ∘ ρ) id fun j => raise b n (σ (s - j))) (n + m) (b + a) where
  root := Finset.mem_disjUnion.2 (Or.inl F.root)
  base := by rw [tcat_le (Nat.zero_le _)]; simp [F.base, F.root]
  tail_pos := by have := F.tail_pos; omega
  alpha := by
    have hs := B.tail_pos
    have hwm := B.f_lt hw
    have hσs := B.ρ_lt (le_refl s)
    have hρt := F.ρ_lt (le_refl t)
    have hl1 := B.first_len.1
    have ha := F.alpha.cut_le
    have hJ := F.alpha.blockJoin B.alpha hul (by omega)
    obtain ⟨R, hR⟩ : ∃ R : Multiset (Sym2 ℕ), R = s(f u + b, b + f u + n) ::ₘ
        (((inner T CF).val.map (Sym2.map ((· + b) ∘ f)) + pathE (t + 1) ((· + b) ∘ ρ)) +
          ((inner T CB).val.map (Sym2.map (raise b n ∘ g)) +
            (range (s - 1)).map fun k => s((raise b n ∘ σ) (k + 1), (raise b n ∘ σ) (k + 2)))) :=
      ⟨_, rfl⟩
    have hE : s(f u + b, b + f u + n) ::ₘ ((seedE T CF f t ρ).map (Sym2.map (· + b)) +
        (seedE T CB g s σ).map (Sym2.map (raise b n))) =
        s((raise b n ∘ σ) 0, (raise b n ∘ σ) 1) ::ₘ R := by
      rw [← seedE_comp, ← seedE_comp, seedE, seedE, pathE_succ _ _ hs, hR]
      simp only [← singleton_add]
      abel
    rw [hE] at hJ
    -- the exchanged edges have equal lengths
    obtain ⟨x₀, y₀, hxy, hx0, hy0, hy0m⟩ := B.alpha.cross _
      (mem_add.2 (Or.inr (by rw [pathE_succ _ _ hs]; exact mem_cons_self _ _)))
    have hdel : len s((raise b n ∘ σ) 0, (raise b n ∘ σ) 1) = len s(σ 0, σ 1) + n := by
      rw [show s((raise b n ∘ σ) 0, (raise b n ∘ σ) 1) = Sym2.map (raise b n) s(σ 0, σ 1) from rfl,
        hxy, Sym2.map_pair_eq, raise, raise, if_pos hx0, if_neg (by omega)]
      simp only [len_mk]; omega
    have hJ' := hJ.swap (e₂ := s(((· + b) ∘ ρ) t, (raise b n ∘ σ) s))
      (by
        rw [hdel]
        have h' := hlen
        simp only [Function.comp, len_mk, raise] at h' ⊢
        split_ifs <;> omega)
      ⟨((· + b) ∘ ρ) t, (raise b n ∘ σ) s, rfl, by simp only [Function.comp]; omega,
        by simp only [Function.comp, raise]; split_ifs <;> omega,
        by simp only [Function.comp, raise]; split_ifs <;> omega⟩
    -- identify labels and edges of the new seed
    have hfF : ∀ z ∈ CF, (fun z => if z ∈ CF then f z + b else raise b n (g z)) z =
        ((· + b) ∘ f) z := fun z hz => by simp [hz]
    have hfB : ∀ z ∈ CB, (fun z => if z ∈ CF then f z + b else raise b n (g z)) z =
        (raise b n ∘ g) z := fun z hz => by
      simp [Finset.disjoint_right.1 hd hz]
    have hrev : pathE s (fun j => raise b n (σ (s - j))) =
        (range (s - 1)).map fun k => s((raise b n ∘ σ) (k + 1), (raise b n ∘ σ) (k + 2)) := by
      rw [pathE, ← map_range_rev (s - 1) fun k => s((raise b n ∘ σ) (k + 1), (raise b n ∘ σ) (k + 2))]
      refine map_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      show s(raise b n (σ (s - j)), raise b n (σ (s - (j + 1)))) =
        s(raise b n (σ (s - 1 - 1 - j + 1)), raise b n (σ (s - 1 - 1 - j + 2)))
      rw [show s - 1 - 1 - j + 1 = s - (j + 1) by omega, show s - 1 - 1 - j + 2 = s - j by omega,
        Sym2.eq_swap]
    have hvrev : pathV s (fun j => raise b n (σ (s - j))) =
        (range s).map fun k => (raise b n ∘ σ) (k + 1) := by
      rw [pathV, ← map_range_rev s fun k => (raise b n ∘ σ) (k + 1)]
      refine map_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      show raise b n (σ (s - j)) = raise b n (σ (s - 1 - j + 1))
      rw [show s - 1 - j + 1 = s - j by omega]
    have hL : seedL (CF.disjUnion CB hd) (fun z => if z ∈ CF then f z + b else raise b n (g z))
        (t + s) (tcat t ((· + b) ∘ ρ) id fun j => raise b n (σ (s - j))) =
        (seedL CF f t ρ).map (· + b) + (seedL CB g s σ).map (raise b n) := by
      rw [seedL_tcat, Multiset.map_id, hvrev, ← seedL_comp, ← seedL_comp, seedL, seedL, seedL,
        show (CF.disjUnion CB hd).val = CF.val + CB.val from rfl, Multiset.map_add,
        map_congr rfl hfF, map_congr rfl hfB]
      abel
    have hfu : (if u ∈ CF then f u + b else raise b n (g u)) = f u + b := by simp [hu]
    have hfw : (if w ∈ CF then f w + b else raise b n (g w)) = b + f u + n := by
      rw [if_neg (Finset.disjoint_right.1 hd hw), raise, if_neg (by omega), hwh]
    have htip : id (raise b n (σ (s - 0))) = (raise b n ∘ σ) s := rfl
    have hE' : seedE T (CF.disjUnion CB hd) (fun z => if z ∈ CF then f z + b else raise b n (g z))
        (t + s) (tcat t ((· + b) ∘ ρ) id fun j => raise b n (σ (s - j))) =
        s(((· + b) ∘ ρ) t, (raise b n ∘ σ) s) ::ₘ R := by
      rw [seedE, hcut, pathE_tcat _ _ _ _ _ hs, Sym2.map_id, Multiset.map_id, hrev, Multiset.map_cons,
        Multiset.map_add, map_inner_congr hfF, map_inner_congr hfB, Sym2.map_pair_eq, htip]
      simp only [hfu, hfw]
      rw [hR]
      simp only [← singleton_add]
      abel
    rw [hL, hE']
    exact hJ'
/-! ### AT.4: orienting -/

/-- Flip a low tip to high by an odd append, keeping the sides of the core. -/
theorem Seed.flipTip {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) {u : V} (hu : u ∈ C) :
    ∃ f' t' ρ' n' a', Seed T C r f' t' ρ' n' a' ∧ n' ≤ 5 * n + 1 ∧
      (f' u < a' ↔ f u < a) ∧ (ρ' t' < a' ↔ ¬ ρ t < a) := by
  have ha := S.alpha.cut_le
  have hfu := S.f_lt hu
  have hyt := S.ρ_lt (le_refl t)
  by_cases hy : ρ t < a
  · obtain ⟨ρ', S', h', -⟩ := S.appendOdd hy (v := 2 * n) (by omega)
    refine ⟨_, _, _, _, _, S', by omega, by simp only [Function.comp]; omega, ?_⟩
    rw [h']; constructor <;> intro <;> omega
  · have S1 := S.complement
    have hy1 : (compl n ∘ ρ) t < n - a := by simp only [Function.comp, compl]; omega
    have hb1 := S1.ρ_lt (le_refl t)
    obtain ⟨ρ', S2, h2, -⟩ := S1.appendOdd hy1 (v := 2 * n) (by simp only [Function.comp, compl] at hb1 ⊢; omega)
    have S3 := S2.complement
    have hb3 := S2.ρ_lt (le_refl _)
    refine ⟨_, _, _, _, _, S3, by omega, ?_, ?_⟩
    · simp only [Function.comp, compl]; constructor <;> intro <;> omega
    · simp only [Function.comp, compl, h2] at hb3 ⊢; constructor <;> intro <;> omega

/-- **AT.4.** Any prescribed sides for a core vertex `u` and the tip, at order at most `6n`. -/
theorem Seed.orient {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) {u : V} (hu : u ∈ C) (pu pt : Prop) :
    ∃ f' t' ρ' n' a', Seed T C r f' t' ρ' n' a' ∧ n' ≤ 6 * n ∧
      (f' u < a' ↔ pu) ∧ (ρ' t' < a' ↔ pt) := by
  have hn : 1 ≤ n := by have := S.f_lt hu; omega
  obtain ⟨f₁, t₁, ρ₁, n₁, a₁, S₁, hn₁, hrel⟩ : ∃ f' t' ρ' n' a', Seed T C r f' t' ρ' n' a' ∧
      n' ≤ 6 * n ∧ ((f' u < a' ↔ pu) ↔ (ρ' t' < a' ↔ pt)) := by
    by_cases h : (f u < a ↔ pu) ↔ (ρ t < a ↔ pt)
    · exact ⟨f, t, ρ, n, a, S, by omega, h⟩
    · obtain ⟨f', t', ρ', n', a', S', hn', hu', ht'⟩ := S.flipTip hu
      exact ⟨f', t', ρ', n', a', S', by omega, by rw [hu', ht']; tauto⟩
  by_cases hok : f₁ u < a₁ ↔ pu
  · exact ⟨f₁, t₁, ρ₁, n₁, a₁, S₁, hn₁, hok, hrel.1 hok⟩
  · have hfu := S₁.f_lt hu
    have hyt := S₁.ρ_lt (le_refl t₁)
    have e1 : compl n₁ (f₁ u) < n₁ - a₁ ↔ ¬ f₁ u < a₁ := by
      simp only [compl]; constructor <;> intro <;> omega
    have e2 : compl n₁ (ρ₁ t₁) < n₁ - a₁ ↔ ¬ ρ₁ t₁ < a₁ := by
      simp only [compl]; constructor <;> intro <;> omega
    refine ⟨_, _, _, _, _, S₁.complement, hn₁, ?_, ?_⟩
    · simp only [Function.comp]; rw [e1]; tauto
    · simp only [Function.comp]; rw [e2]; tauto

/-! ### AT.5: the exchange -/

/-- **AT.5.** Seeds on disjoint cores joined by one target edge `uw` (the only target edge between
the cores) give a seed of the union at the first root, of order at most `2048 (n_F + n_B)`. -/
theorem Seed.merge {CF CB : Finset V} {rF rB u w : V} {fF fB : V → ℕ} {tF tB : ℕ}
    {ρF ρB : ℕ → ℕ} {nF aF nB aB : ℕ} (F : Seed T CF rF fF tF ρF nF aF)
    (B : Seed T CB rB fB tB ρB nB aB) (hu : u ∈ CF) (hw : w ∈ CB) (hd : Disjoint CF CB)
    (hcut : (inner T (CF.disjUnion CB hd)).val =
      s(u, w) ::ₘ ((inner T CF).val + (inner T CB).val)) :
    ∃ f t ρ n a, Seed T (CF.disjUnion CB hd) rF f t ρ n a ∧ n ≤ 2048 * (nF + nB) := by
  -- orient: `u` and the `F` tip low; `w` high and the `B` tip low
  obtain ⟨f1, t1, ρ1, n1, a1, F1, hn1, hu1, ht1⟩ := F.orient hu True True
  obtain ⟨g1, s1, σ1, m1, b1, B1, hm1, hw1, hs1⟩ := B.orient hw False True
  simp only [iff_true, iff_false] at hu1 ht1 hw1 hs1
  have hx0 := F1.f_lt hu
  have hy0 := F1.ρ_lt (le_refl t1)
  have hwb := B1.f_lt hw
  have hτ1 := B1.ρ_lt (le_refl s1)
  have ha1 := F1.alpha.cut_le
  have hb1 := B1.alpha.cut_le
  have hs1p := B1.tail_pos
  -- B: inverted even append with `vB = m1 + 2 n1`; `w` gets offset `x ≥ 2 n1`
  obtain ⟨vB, hvB⟩ : ∃ vB, vB = m1 + 2 * n1 := ⟨_, rfl⟩
  obtain ⟨σ2, B2, hs2t, -⟩ := B1.invertAppendEven hs1 (v := vB) (by omega)
  generalize hg2 : (fun z => if g1 z < b1 then g1 z else g1 z + 2 * vB) = g2 at B2
  have hg2w : g2 w = g1 w + 2 * vB := by rw [← hg2]; simp [hw1]
  obtain ⟨x, hx⟩ : ∃ x, x = g1 w + vB - b1 := ⟨_, rfl⟩
  -- F: even append moving `u` to rank `x`
  obtain ⟨ρ2, F2, h2t, -⟩ := F1.appendEven ht1 (v := x - f1 u) (by omega)
  generalize hf2 : ((· + (x - f1 u)) ∘ f1) = f2 at F2
  have hf2u : f2 u = x := by rw [← hf2]; simp only [Function.comp]; omega
  -- F: inverted even append with `vF = n2 + 3 m2`; the tip moves to `y = ρ1 t1 + vF`
  obtain ⟨vF, hvF⟩ : ∃ vF, vF = n1 + 2 * (x - f1 u) + 3 * (m1 + 2 * vB) := ⟨_, rfl⟩
  have hy2 : ρ2 (t1 + 2 * (x - f1 u)) < x - f1 u + a1 := by rw [h2t]; omega
  obtain ⟨ρ3, F3, h3t, -⟩ := F2.invertAppendEven hy2 (v := vF) (by omega)
  generalize hf3 : (fun z => if f2 z < x - f1 u + a1 then f2 z else f2 z + 2 * vF) = f3 at F3
  have hf3u : f3 u = x := by rw [← hf3]; simp only [hf2u]; rw [if_pos (by omega)]
  -- B: extension by the odd path with `p = d + τ - h + y`
  obtain ⟨d, hd'⟩ : ∃ d, d = len s(σ2 0, σ2 1) := ⟨_, rfl⟩
  have hdl := B2.first_len
  rw [← hd'] at hdl
  have hb2 := B2.alpha.cut_le
  obtain ⟨p, hp⟩ : ∃ p, p = d + (σ1 s1 + vB) + (ρ1 t1 + vF) - (m1 + 2 * vB - (vB + b1)) :=
    ⟨_, rfl⟩
  have hτ : σ2 (s1 + 2 * vB) < vB + b1 := by rw [hs2t]; omega
  obtain ⟨wp, hwp⟩ := exists_isEO p 1 (σ2 (s1 + 2 * vB)) le_rfl (by rw [hs2t]; omega)
    (by rw [hs2t]; omega)
  have B3 := B2.extend (hwp.isAlpha le_rfl) (by omega) hτ hwp.rank_first (by rw [hs2t]; omega)
  have hend3 : tcat (s1 + 2 * vB) ((· + p) ∘ σ2) (raise p (m1 + 2 * vB)) (rank p wp)
      (s1 + 2 * vB + (2 * p + 1)) = 2 * p - σ2 (s1 + 2 * vB) + (m1 + 2 * vB) := by
    rw [show s1 + 2 * vB + (2 * p + 1) = s1 + 2 * vB + 1 + 2 * p by omega, tcat_gt]
    have := hwp.rank_last le_rfl (by rw [hs2t]; omega)
    rw [if_neg one_ne_zero, show 2 * p + 1 - 1 = 2 * p by omega] at this
    rw [this, raise, if_neg (by rw [hs2t]; omega)]
  have hfirst : len s(tcat (s1 + 2 * vB) ((· + p) ∘ σ2) (raise p (m1 + 2 * vB)) (rank p wp) 0,
      tcat (s1 + 2 * vB) ((· + p) ∘ σ2) (raise p (m1 + 2 * vB)) (rank p wp) 1) = d := by
    rw [tcat_le (Nat.zero_le _), tcat_le (by omega), hd']
    simp only [Function.comp, len_mk]; omega
  -- join `F3` into `B3` and exchange
  have J := F3.join B3 hu hw hd hcut (by rw [hf3u]; omega)
    (by simp only [Function.comp, hg2w, hf3u]; omega) (by rw [h3t, h2t]; omega)
    (by rw [hend3, hs2t]; omega) (by rw [hend3, h3t, h2t, hfirst, hs2t]; omega)
  exact ⟨_, _, _, _, _, J, by omega⟩

end Seeds

end LargeTrees.BoundedSkeleton
