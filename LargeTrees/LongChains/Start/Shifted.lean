import LargeTrees.LongChains.Start.InsideGraph

/-!
# Classes 3/4: the shifted start (Younso, `integrable_skeleton_degrees.tex` §3)

`shift_start`: at a vertex `x` take `K` single edges, go up to the near end `r` of a long chain and into it. All contacts including `x` and the
arm ends get the common shift `b`; the tip then has the right residue because `D ∣ E - 2e + κ + κ² + 4κb` (`Fork/TipCong`). If `K` has the parity of the order then
`κ = K` and `x` is on the high side; otherwise `κ = 1 - K` and `x` is on the low side.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset SimpleGraph RandomTree
open scoped Classical

/-- Adjacent core vertices lie on different sides. -/
theorem seed_cross {V : Type*} {T : SimpleGraph V} {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ} (S : Seed T C r f t ρ n a) {u v : V} (hu : u ∈ C) (hv : v ∈ C) (h : T.Adj u v) : f u < a ↔ ¬ f v < a := by
  obtain ⟨x, y, hxy, hx, hy, -⟩ := S.alpha.cross (Sym2.map f s(u, v)) (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (mem_def.1 (mem_inner.2 ⟨hu, hv, h⟩)))))
  rw [Sym2.map_pair_eq] at hxy
  rcases Sym2.eq_iff.1 hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega

theorem card_odd : ∀ m : ℕ, ((range m).filter fun i => i % 2 = 1).card = m/2
  | 0 => rfl
  | m + 1 => by
    rw [range_succ, filter_insert]
    split_ifs with h
    · rw [card_insert_of_not_mem (by simp), card_odd m]; omega
    · rw [card_odd m]; omega

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n}

set_option maxHeartbeats 1000000 in
/-- **Shifted start.** -/
theorem shift_start (R : Prune.Rooted G r) {Mk : Set (Fin n)} (hrM : r ∈ Mk) {x : Fin n} {L K c : ℕ} {Z C : Finset (Fin n)} (hL : R.p^[L] x = r) (hLx : ∀ i < L, R.p^[i] x ≠ r)
    (hZ : ∀ z ∈ Z, z ≠ r ∧ R.p z = x) (hZL : ∀ z ∈ Z, z ∈ Mk) (hxM : x ∈ Mk) (hZk : Z.card = K) (hC : C = (range (L+1)).image (fun i => R.p^[i] x) ∪ Z) (hc : (C.filter (· ∈ Mk)).card = c + 1)
    {X n₀ H N D : ℕ} {W e b E κ : ℤ} (hD : (D:ℤ) = 2*W+1) (h8 : (8:ℤ) ∣ W) (he : 0 ≤ e) (hb : 0 ≤ b) (hW : 2*b + 2*e ≤ W) (hcong : (D:ℤ) ∣ E - 2*e + κ + κ^2 + 4*κ*b)
    (hn0 : (κ = K ∧ n₀ % 2 = K % 2) ∨ (κ = 1 - K ∧ ¬ n₀ % 2 = K % 2)) (hn₀ : (7*(6*Kc c)+6*X+6)*(C.card + D) ≤ n₀) (hCX : C.card + 2*D ≤ X*D) (hn : (n:ℤ) = n₀ + (H*(2*W+1) + 2*e)) (hN : (n₀:ℤ) = 2*(N*(2*W+1) - e) + E) (hE : |E| ≤ 2*W+1)
    {w : ℕ → Fin n} (w0 : w 0 = r) (wadj : ∀ k < n₀ - C.card, G.Adj (w k) (w (k+1))) (winj : Set.InjOn w (Set.Iic (n₀ - C.card))) (wC : ∀ k, 1 ≤ k → k ≤ n₀ - C.card → w k ∉ C)
    (hun : ∀ v ∈ C, v ∉ Mk → ∀ u, G.Adj v u → u ∈ C) (hbr : ∀ k, 1 ≤ k → k < n₀ - C.card → ∀ u ∉ C ∪ (range (n₀ - C.card)).image (fun k => w (k+1)), ¬ G.Adj (w k) u) :
    ∃ g EA l q, StartT G H N q W e b l (C ∪ (range (n₀ - C.card)).image fun k => w (k+1)) g EA (w (n₀ - C.card)) ∧ X ≤ q ∧ (q:ℤ)*D ≤ n₀ + D ∧ ∃ γ : ℤ, g x = l + ((2*W+1)*γ + e + W/2 + b) ∧ ((κ = K ∧ H + X ≤ γ) ∨ (κ = 1 - K ∧ γ + X + 1 ≤ 0)) := by
  have hD1 : D % 2 = 1 := by omega
  have hinj := iter_inj R hLx
  have hmC : ∀ v, v ∈ C ↔ (∃ i ≤ L, R.p^[i] x = v) ∨ v ∈ Z := fun v => by rw [hC, mem_union, mem_image]; simp only [mem_range, Nat.lt_succ_iff]
  have hiC : ∀ i ≤ L, R.p^[i] x ∈ C := fun i hi => (hmC _).2 (.inl ⟨i, hi, rfl⟩)
  have hpi : ∀ i, R.p (R.p^[i] x) = R.p^[i+1] x := fun i => (Function.iterate_succ_apply' R.p i x).symm
  have hZx : ∀ z ∈ Z, ∀ i ≤ L, R.p^[i] x ≠ z := fun z hz i hi h => by
    have h1 := (hZ z hz).2
    rw [← h, hpi] at h1
    rcases Nat.lt_or_ge i L with h2 | h2
    · have := hinj (i+1) h2 0 (by omega) h1; omega
    · exact (hZ z hz).1 (by rw [← h, show i = L by omega, hL])
  have hcl : ∀ v ∈ C, v ≠ r → R.p v ∈ C := fun v hv hvr => by
    rcases (hmC v).1 hv with ⟨i, hi, rfl⟩ | h
    · rw [hpi]; exact hiC _ (Nat.lt_of_le_of_ne hi fun h => hvr (by rw [h, hL]))
    · rw [(hZ v h).2]; exact hiC 0 (by omega)
  -- children inside the core
  have hchild : ∀ i, 1 ≤ i → i ≤ L → ∃ u ∈ C, u ≠ r ∧ R.p u = R.p^[i] x ∧ ∀ u' ∈ C, u' ≠ r → R.p u' = R.p^[i] x → u' = u := fun i h1 h2 => by
    refine ⟨R.p^[i-1] x, hiC _ (by omega), hLx _ (by omega), by rw [hpi, show i-1+1 = i by omega], fun u' hu' hr h => ?_⟩
    rcases (hmC u').1 hu' with ⟨j, hj, rfl⟩ | h3
    · rw [hpi] at h
      have hjL : j < L := Nat.lt_of_le_of_ne hj fun h => hr (by rw [h, hL])
      have := hinj _ hjL _ h2 h; rw [show j = i-1 by omega]
    · rw [(hZ u' h3).2] at h; have := hinj 0 (by omega) i h2 h; omega
  have hch : ∀ v ∈ C, v ∉ Mk → ∃ u ∈ C, u ≠ r ∧ R.p u = v ∧ ∀ u' ∈ C, u' ≠ r → R.p u' = v → u' = u := fun v hv hvM => by
    rcases (hmC v).1 hv with ⟨i, hi, rfl⟩ | h
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact absurd hxM hvM
      · exact hchild i h0 hi
    · exact absurd (hZL v h) hvM
  have hrC : r ∈ C := hL ▸ hiC L le_rfl
  obtain ⟨side, hP⟩ := (pieces_of_rooted R hrM c C hrC hcl hch hc).par hD1 n₀
  obtain ⟨f, t, ρ, a, S, h1, h2, h3, h4, h5, h6⟩ := hP.exact (by omega) X (fun v => cres W e b (side v)) rfl hn₀
  obtain ⟨c1, c2⟩ := cut_eq S h1
  have ht : n₀ - C.card = t := by omega
  -- the core as a disjoint union
  have hdis : Disjoint ((range (L+1)).image fun i => R.p^[i] x) Z := disjoint_left.2 fun v hv hz => by
    obtain ⟨i, hi, h⟩ := mem_image.1 hv; exact hZx v hz i (by have := mem_range.1 hi; omega) h
  have hinj' : Set.InjOn (fun i => R.p^[i] x) (range (L+1) : Set ℕ) := fun i hi j hj h => hinj i (by have := mem_range.1 (mem_coe.1 hi); omega) j (by have := mem_range.1 (mem_coe.1 hj); omega) h
  have hCc : C.card = L + 1 + K := by rw [hC, card_union_of_disjoint hdis, card_image_of_injOn hinj', card_range, hZk]
  -- sides alternate; the parity decides the side of `x`
  have halt : ∀ i ≤ L, f (R.p^[i] x) < a ↔ (i % 2 = 0 ↔ f x < a) := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h7 := seed_cross S (hiC i (by omega)) (hiC (i+1) hi) (by rw [← hpi]; exact R.step _ (hLx i (by omega)))
      have h8 := ih (by omega)
      clear * - h7 h8; omega
  have hxh : (κ = K ∧ ¬ f x < a) ∨ (κ = 1 - K ∧ f x < a) := by
    have h7 := halt L le_rfl
    have h8 := tail_side S h1 t le_rfl
    rw [hL] at h7
    rw [Nat.sub_self, S.base] at h8
    rcases hn0 with ⟨k0, hn0⟩ | ⟨k0, hn0⟩
    · refine .inl ⟨k0, ?_⟩
      have h9 : t % 2 = 0 ↔ ¬ L % 2 = 0 := by clear * - c1 hCc hn0; omega
      clear * - h7 h8 h9; omega
    · refine .inr ⟨k0, ?_⟩
      have h9 : t % 2 = 0 ↔ L % 2 = 0 := by clear * - c1 hCc hn0; omega
      clear * - h7 h8 h9; omega
  have hxC : x ∈ C := hiC 0 (by omega)
  have hZC : ∀ z ∈ Z, z ∈ C := fun z hz => (hmC z).2 (.inr hz)
  have hzl : ∀ z ∈ Z, (f z < a ↔ ¬ f x < a) := fun z hz => seed_cross S (hZC z hz) hxC (by have := R.step z (hZ z hz).1; rwa [(hZ z hz).2] at this)
  have ha2 : (2:ℤ)*a - n₀ = κ := by
    rcases hxh with ⟨k0, hxh⟩ | ⟨k0, hxh⟩
    · have hlow : (C.filter fun v => f v < a).card = K + (L+1)/2 := by
        have h7 : (C.filter fun v => f v < a) = ((range (L+1)).filter fun i => i % 2 = 1).image (fun i => R.p^[i] x) ∪ Z := by
          ext v; simp only [mem_filter, hmC, mem_union, mem_image, mem_range]
          constructor
          · rintro ⟨⟨i, hi, rfl⟩ | h, h'⟩
            · refine .inl ⟨i, ⟨by omega, ?_⟩, rfl⟩
              have := (halt i hi).1 h'
              exact Classical.byContradiction fun h => hxh (this.1 (by omega))
            · exact .inr h
          · rintro (⟨i, ⟨hi, h⟩, rfl⟩ | h)
            · exact ⟨.inl ⟨i, by omega, rfl⟩, (halt i (by omega)).2 ⟨fun h' => by omega, fun h' => absurd h' hxh⟩⟩
            · exact ⟨.inr h, (hzl v h).2 hxh⟩
        rw [h7, card_union_of_disjoint (disjoint_of_subset_left (image_subset_image (filter_subset _ _)) hdis), card_image_of_injOn (hinj'.mono (coe_subset.2 (filter_subset _ _))), card_odd, hZk]; ring
      omega
    · have hlow : (C.filter fun v => f v < a).card = (L+2)/2 := by
        have h7 : (C.filter fun v => f v < a) = ((range (L+1)).filter fun i => ¬ i % 2 = 1).image (fun i => R.p^[i] x) := by
          ext v; simp only [mem_filter, hmC, mem_image, mem_range]
          constructor
          · rintro ⟨⟨i, hi, rfl⟩ | h, h'⟩
            · refine ⟨i, ⟨by omega, ?_⟩, rfl⟩
              have := ((halt i hi).1 h').2 hxh; omega
            · exact absurd hxh ((hzl v h).1 h')
          · rintro ⟨i, ⟨hi, h⟩, rfl⟩
            exact ⟨.inl ⟨i, by omega, rfl⟩, (halt i (by omega)).2 ⟨fun _ => hxh, fun _ => by omega⟩⟩
        have h8 := filter_card_add_filter_neg_card_eq_card (s := range (L+1)) (fun i => i % 2 = 1)
        rw [card_odd, card_range] at h8
        rw [h7, card_image_of_injOn (hinj'.mono (coe_subset.2 (filter_subset _ _)))]; omega
      omega
  -- the tip identity
  have hcfx : cf G C r x = K - 1 := by
    have h7 : (C.erase r).filter (fun u => R.p u = x) = Z := by
      ext u; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases (hmC u).1 h2 with ⟨i, hi, rfl⟩ | h
        · rw [hpi] at h3
          have hiL : i < L := Nat.lt_of_le_of_ne hi fun h => h1 (by rw [h, hL])
          have := hinj _ hiL 0 (by omega) h3; omega
        · exact h
      · exact fun h => ⟨⟨(hZ u h).1, hZC u h⟩, (hZ u h).2⟩
    rw [cf_at R hcl, h7, hZk]
    by_cases h : x = r
    · rw [if_neg (fun h' => h'.2 h), if_pos h]; push_cast; ring
    · rw [if_pos ⟨hxC, h⟩, if_neg h]; push_cast; ring
  have hcfz : ∀ z ∈ Z, cf G C r z = -1 := fun z hz => by
    have h7 : (C.erase r).filter (fun u => R.p u = z) = ∅ := filter_eq_empty_iff.2 fun u hu h => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hu
      rcases (hmC u).1 h2 with ⟨i, hi, rfl⟩ | h3
      · rw [hpi] at h
        exact hZx z hz (i+1) (Nat.lt_of_le_of_ne hi fun h => h1 (by rw [h, hL])) h
      · rw [(hZ u h3).2] at h; exact hZx z hz 0 (by omega) h
    rw [cf_at R hcl, h7, card_empty, if_pos ⟨hZC z hz, (hZ z hz).1⟩, if_neg (hZ z hz).1]; rfl
  have hsum : ∑ v ∈ C, cf G C r v*dz a (f v) = (K-1)*dz a (f x) - ∑ z ∈ Z, dz a (f z) := by
    rw [hC, sum_union hdis, ← hC, sum_image fun i hi j hj h => hinj' (mem_coe.2 hi) (mem_coe.2 hj) h, sum_range_succ', sum_eq_zero fun i hi => ?_, zero_add, sum_congr rfl fun z hz => by rw [hcfz z hz]]
    · show cf G C r x*dz a (f x) + _ = _
      rw [hcfx, ← mul_sum]; ring
    · have hi := mem_range.1 hi
      have h7 : cf G C r (R.p^[i+1] x) = 0 := by
        have h8 := hchild (i+1) (by omega) (by omega)
        by_cases h9 : R.p^[i+1] x = r
        · obtain ⟨u, u1, u2, u3, u4⟩ := h8
          have h10 : (C.erase r).filter (fun u => R.p u = R.p^[i+1] x) = {u} := eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_erase.2 ⟨u2, u1⟩, u3⟩, fun u' hu' => by
            obtain ⟨g1, g2⟩ := mem_filter.1 hu'; exact u4 u' (mem_erase.1 g1).2 (mem_erase.1 g1).1 g2⟩
          rw [cf_at R hcl, h10, card_singleton, if_neg (fun h => h.2 h9), if_pos h9]; rfl
        · exact cf_free R hcl (hiC _ (by omega)) h9 h8
      rw [h7, zero_mul]
  have hkap := kap0_eq (n := n₀) (a := a) S.alpha.cut_le (by have : 0 < C.card := card_pos.2 ⟨x, hxC⟩; omega)
  have hσ : (D:ℤ) ∣ dz a (ρ t) - (-1 + e - W/2 - b) := by
    have r0 : (D:ℤ) ∣ ((K-1)*dz a (f x) - ∑ z ∈ Z, dz a (f z)) - (κ + e + (2*κ-1)*(W/2+b)) := by
      rcases hxh with ⟨k0, hxh⟩ | ⟨k0, hxh⟩
      · have r1 : (D:ℤ) ∣ (K-1)*(dz a (f x) - (W/2 + b - e)) := by
          have := h3 x hxC hxM; rw [← propext (h2 x hxC), cres, if_neg hxh] at this; exact this.mul_left _
        have r2 : (D:ℤ) ∣ ∑ z ∈ Z, (dz a (f z) - (-1 - e - W/2 - b)) := dvd_sum fun z hz => by
          have := h3 z (hZC z hz) (hZL z hz); rw [← propext (h2 z (hZC z hz)), cres, if_pos ((hzl z hz).2 hxh)] at this; exact this
        rw [sum_sub_distrib, sum_const, hZk, nsmul_eq_mul] at r2
        convert dvd_sub r1 r2 using 1; rw [k0]; ring
      · have r1 : (D:ℤ) ∣ (K-1)*(dz a (f x) - (-1 - e - W/2 - b)) := by
          have := h3 x hxC hxM; rw [← propext (h2 x hxC), cres, if_pos hxh] at this; exact this.mul_left _
        have r2 : (D:ℤ) ∣ ∑ z ∈ Z, (dz a (f z) - (W/2 + b - e)) := dvd_sum fun z hz => by
          have := h3 z (hZC z hz) (hZL z hz); rw [← propext (h2 z (hZC z hz)), cres, if_neg fun h => (hzl z hz).1 h hxh] at this; exact this
        rw [sum_sub_distrib, sum_const, hZk, nsmul_eq_mul] at r2
        convert dvd_sub r1 r2 using 1; rw [k0]; ring
    have r3 := dvd_add (r0.mul_left 2) (hcong.add (Dvd.intro_left (κ + 2*N) rfl : (D:ℤ) ∣ (κ+2*N)*D))
    have hR : 4*(W/2) = D - 1 := by omega
    rw [ha2] at hkap
    have r4 : (D:ℤ) ∣ 2*(dz a (ρ t) - (-1 + e - W/2 - b)) := by
      rw [tip_eq S, hsum]
      convert r3 using 1; rw [← hD] at hN; linear_combination -hkap + hN + κ*hR
    have r5 := dvd_sub (dvd_mul_right (D:ℤ) (dz a (ρ t) - (-1 + e - W/2 - b))) (r4.mul_left W)
    convert r5 using 1; rw [hD]; ring
  rw [ht] at wadj winj wC hbr ⊢
  obtain ⟨g, EA, q, hS, q1, q2, q3, -⟩ := StartT.of_seed S w0 wadj winj wC hD he hb hW hn hN hE hCX (fun v hv u hu hvu => by
    have hvM : v ∈ Mk := Classical.byContradiction fun h => hu (mem_union_left _ (hun v hv h u hvu))
    have h9 := h3 v hv hvM
    rw [← propext (h2 v hv)] at h9
    exact ⟨h9, (h4 v hv).2⟩) (fun j j1 j2 u hu hju => absurd hju (hbr j j1 j2 u hu)) h1 hσ
  have ht0 : dz a (ρ t) < n₀ := by have := S.alpha.cut_le; rw [dz, if_pos h1]; omega
  have hx4 := (h4 x hxC).1
  refine ⟨g, EA, a, q, hS, ?_, ?_, ?_⟩
  · rw [q2, hD] at h6
    refine Nat.le_of_not_lt fun hc => ?_
    have h9 : (2*W+1)*(q:ℤ) ≤ (2*W+1)*(X-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h10 : (2*W+1)*((X:ℤ)-1) = X*(2*W+1) - (2*W+1) := by ring
    omega
  · rw [q2] at ht0; rw [hD]; have : (q:ℤ)*(2*W+1) = (2*W+1)*q := mul_comm _ _; omega
  · have h7 := h3 x hxC hxM
    rw [← propext (h2 x hxC), hD] at h7
    obtain ⟨γ, g1, g2, g3⟩ := contact_rank (H := H) he hb hW h7
    refine ⟨γ, by rw [q3 x hxC]; exact g1, ?_⟩
    rw [hD] at hx4
    rcases hxh with ⟨k0, hxh⟩ | ⟨k0, hxh⟩
    · obtain ⟨-, g5⟩ := g3 (by omega)
      refine .inl ⟨k0, not_lt.1 fun hc => ?_⟩
      have h9 : (2*W+1)*(γ - H) ≤ (2*W+1)*((X:ℤ)-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h10 : (2*W+1)*((X:ℤ)-1) = X*(2*W+1) - (2*W+1) := by ring
      omega
    · obtain ⟨-, g5⟩ := g2 hxh
      refine .inr ⟨k0, not_lt.1 fun hc => ?_⟩
      have h9 : (2*W+1)*(-(X:ℤ)) ≤ (2*W+1)*γ := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h10 : (2*W+1)*(-(X:ℤ)) = -(X*(2*W+1)) := by ring
      omega

end LargeTrees.LongChains
