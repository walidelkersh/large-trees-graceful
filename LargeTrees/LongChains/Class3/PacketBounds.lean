import LargeTrees.LongChains.Layout.LinkNet

/-!
# Class 3: entering the core, the unique child of the start, and bounds on the numbers of packets

- `walk_hit_K`: a walk from outside `A` to `A` first enters `A` at a vertex with a neighbour outside `A`.
- `unique_a0_child`: in `StartG`, `w' 1` is the unique neighbour of `a₀` outside `A`.
- `card_phi_start`: bound on `((A.biUnion G.neighborFinset).filter (· ∉ A)).card`.
- `exists_clog_mJ`: pick `mJ` with `1 ≤ mJ`, `I ≤ 2^(mJ-1)*(2*U₁)`, and `2^mJ*(2*U₁) ≤ 4*H`.
- `card_g_bounds`, `card_b_le`: upper/lower bounds on `.g` packets and upper bound on `.b` packets in a `Dsg.Ok`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open scoped Classical

/-- Any walk from outside `A` into `A` visits a boundary vertex of `A` (with a neighbour outside `A`). -/
theorem walk_hit_K {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} :
    ∀ {v a : Fin n} (p : G.Walk v a), v ∉ A → a ∈ A →
      ∃ a' ∈ A, (∃ u ∉ A, G.Adj a' u) ∧ ∃ q : G.Walk v a', q.length ≤ p.length
  | _, _, .nil, hv, ha => absurd ha hv
  | v, a, .cons (v := w) hvw rest, hv, ha => by
    by_cases hw : w ∈ A
    · exact ⟨w, hw, ⟨v, hv, hvw.symm⟩, Walk.cons hvw .nil, by simp [Walk.length_cons]⟩
    · obtain ⟨a', ha', hnb, q, hq⟩ := walk_hit_K rest hw ha
      exact ⟨a', ha', hnb, Walk.cons hvw q, by simp [Walk.length_cons]; omega⟩

/-- If `a₀ ∈ A` has degree `2`, `w₁ ∉ A` is adjacent to `a₀`, and `A` contains another vertex and is closed under `R.p` (towards root `x ∈ A`), then `w₁` is the unique neighbour of `a₀` outside `A`, and `R.p w₁ = a₀`. -/
theorem unique_a0_child {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {x a₀ w₁ : Fin n}
    (R : Prune.Rooted G x) (hx : x ∈ A) (hcl : ∀ v ∈ A, v ≠ x → R.p v ∈ A)
    (ha₀ : a₀ ∈ A) (hd : G.degree a₀ = 2) (hw₁ : w₁ ∉ A) (hadj : G.Adj a₀ w₁)
    (hother : ∃ y ∈ A, y ≠ a₀) :
    R.p w₁ = a₀ ∧ ∀ u ∉ A, G.Adj a₀ u → u = w₁ := by
  have haA : ∃ z ∈ A, G.Adj a₀ z := by
    by_cases hax : a₀ = x
    · subst hax
      obtain ⟨y, hy, hya⟩ := hother
      have aux : ∀ k z, Prune.rank G a₀ z = k → z ∈ A → z ≠ a₀ → ∃ w ∈ A, G.Adj a₀ w := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro z hk hz hza
          have hdec := R.decrease z hza
          have hpA : R.p z ∈ A := hcl z hz hza
          have hstep := R.step z hza
          by_cases hpx : R.p z = a₀
          · exact ⟨z, hz, by rw [← hpx]; exact hstep.symm⟩
          · exact ih _ (hk ▸ hdec) (R.p z) rfl hpA hpx
      exact aux _ y rfl hy hya
    · exact ⟨R.p a₀, hcl a₀ ha₀ hax, R.step a₀ hax⟩
  obtain ⟨z, hzA, hza⟩ := haA
  have hzw : z ≠ w₁ := fun e => hw₁ (e ▸ hzA)
  have huniq : ∀ u ∉ A, G.Adj a₀ u → u = w₁ := by
    intro u hu hau
    by_contra huw
    have huz : u ≠ z := fun e => hu (e ▸ hzA)
    have hsub : ({u, w₁, z} : Finset (Fin n)) ⊆ G.neighborFinset a₀ := by
      intro t ht
      rcases mem_insert.1 ht with rfl | ht
      · exact (G.mem_neighborFinset _ _).2 hau
      rcases mem_insert.1 ht with rfl | ht
      · exact (G.mem_neighborFinset _ _).2 hadj
      · rw [mem_singleton.1 ht]; exact (G.mem_neighborFinset _ _).2 hza
    have hc := card_le_card hsub
    have hnot : u ∉ ({w₁, z} : Finset (Fin n)) := by
      intro e
      rcases mem_insert.1 e with h1 | e
      · exact huw h1
      · exact huz (mem_singleton.1 e)
    rw [card_insert_of_not_mem hnot, card_pair hzw.symm,
      card_neighborFinset_eq_degree, hd] at hc
    omega
  refine ⟨?_, huniq⟩
  rcases R.all hadj with h | h
  · exfalso
    by_cases hax : a₀ = x
    · rw [hax, R.top] at h; exact hadj.ne (by rw [← h, hax])
    · exact hw₁ (h ▸ hcl a₀ ha₀ hax)
  · exact h

/-- Upper bound on the number of vertices outside `A` adjacent to `A`. -/
theorem card_phi_start {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {xbig : Fin n}
    {N₁ : ℕ} {Mbig η : ℝ}
    (hK : (A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u).card ≤ N₁)
    (hdeg : ∑ v ∈ A.filter (fun v => v ≠ xbig ∧ G.degree v ≠ 2), G.degree v ≤ ⌊η * Mbig⌋₊)
    (hM : 0 ≤ η * Mbig)
    {Dmax : ℝ} (hbig : (G.degree xbig : ℝ) ≤ Dmax) :
    (((A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)).card : ℝ) ≤ Dmax + η * Mbig + 2 * N₁ := by
  let K := A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u
  have hsub : (A.biUnion fun v => G.neighborFinset v).filter (· ∉ A) ⊆ K.biUnion fun v => G.neighborFinset v := by
    intro u hu
    obtain ⟨h1, huA⟩ := mem_filter.1 hu
    obtain ⟨v, hvA, hvu⟩ := mem_biUnion.1 h1
    exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨hvA, .inr ⟨u, huA, (G.mem_neighborFinset _ _).1 hvu⟩⟩, hvu⟩
  have hcard : ((A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)).card ≤ ∑ v ∈ K, G.degree v :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun v _ => by rw [G.card_neighborFinset_eq_degree]))
  have hle : ∀ s t : Finset (Fin n), ∑ v ∈ s ∪ t, G.degree v ≤ ∑ v ∈ s, G.degree v + ∑ v ∈ t, G.degree v :=
    fun s t => by rw [← sum_union_inter]; exact Nat.le_add_right _ _
  have hsplit : ∑ v ∈ K, G.degree v ≤
      G.degree xbig + ∑ v ∈ A.filter (fun v => v ≠ xbig ∧ G.degree v ≠ 2), G.degree v + 2 * N₁ := by
    have hKsub : K ⊆ ({xbig} ∪ A.filter (fun v => v ≠ xbig ∧ G.degree v ≠ 2)) ∪
        K.filter (fun v => G.degree v = 2) := by
      intro v hv
      by_cases h1 : v = xbig
      · exact mem_union_left _ (mem_union_left _ (mem_singleton.2 h1))
      by_cases h2 : G.degree v = 2
      · exact mem_union_right _ (mem_filter.2 ⟨hv, h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨(mem_filter.1 hv).1, h1, h2⟩))
    calc ∑ v ∈ K, G.degree v
        ≤ ∑ v ∈ ({xbig} ∪ A.filter (fun v => v ≠ xbig ∧ G.degree v ≠ 2)) ∪ K.filter (fun v => G.degree v = 2), G.degree v :=
          sum_le_sum_of_subset hKsub
      _ ≤ (∑ v ∈ {xbig}, G.degree v + ∑ v ∈ A.filter (fun v => v ≠ xbig ∧ G.degree v ≠ 2), G.degree v) +
          ∑ v ∈ K.filter (fun v => G.degree v = 2), G.degree v :=
          (hle _ _).trans (Nat.add_le_add_right (hle _ _) _)
      _ ≤ G.degree xbig + ∑ v ∈ A.filter (fun v => v ≠ xbig ∧ G.degree v ≠ 2), G.degree v + 2 * N₁ := by
          rw [sum_singleton]
          refine Nat.add_le_add_left ?_ _
          rw [sum_congr rfl fun v hv => (mem_filter.1 hv).2, sum_const, smul_eq_mul, mul_comm]
          exact Nat.mul_le_mul_left 2 ((card_filter_le _ _).trans hK)
  have hnat : ((A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)).card ≤
      G.degree xbig + ∑ v ∈ A.filter (fun v => v ≠ xbig ∧ G.degree v ≠ 2), G.degree v + 2 * N₁ :=
    hcard.trans hsplit
  have h1 : (((A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)).card : ℝ) ≤
      (G.degree xbig : ℝ) + (∑ v ∈ A.filter (fun v => v ≠ xbig ∧ G.degree v ≠ 2), G.degree v : ℕ) + 2 * N₁ := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using Nat.cast_le (α := ℝ).2 hnat
  have h2 : ((∑ v ∈ A.filter (fun v => v ≠ xbig ∧ G.degree v ≠ 2), G.degree v : ℕ) : ℝ) ≤ η * Mbig :=
    (Nat.cast_le.2 hdeg).trans (Nat.floor_le hM)
  linarith

/-- Choose `mJ` matching `lay3`'s scale hypotheses. -/
theorem exists_clog_mJ {U₁ H : ℕ} (hU : 0 < U₁) (hH : 4 * U₁ ≤ H) :
    ∃ mJ I : ℕ, I + 2 * U₁ = H ∧ 1 ≤ mJ ∧ I ≤ 2^(mJ - 1) * (2 * U₁) ∧ 2^mJ * (2 * U₁) ≤ 4 * H := by
  let I := H - 2 * U₁
  have hI : I + 2 * U₁ = H := by omega
  let k := (I + 2 * U₁ - 1) / (2 * U₁)
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hIk : I ≤ k * (2 * U₁) := by
    have h1 := Nat.div_add_mod (I + 2 * U₁ - 1) (2 * U₁)
    have h2 := Nat.mod_lt (I + 2 * U₁ - 1) (show 0 < 2 * U₁ by omega)
    change (2 * U₁) * k + (I + 2 * U₁ - 1) % (2 * U₁) = I + 2 * U₁ - 1 at h1
    have h3 : (2 * U₁) * k = k * (2 * U₁) := mul_comm _ _
    omega
  have hkH : k * (2 * U₁) ≤ H := (Nat.div_mul_le_self _ _).trans (by omega)
  have hex : ∃ c : ℕ, k ≤ 2^c := ⟨k, (Nat.lt_two_pow_self (n := k)).le⟩
  let c := Nat.find hex
  refine ⟨c + 1, I, hI, by omega, ?_, ?_⟩
  · have h1 : k ≤ 2^c := Nat.find_spec hex
    exact hIk.trans (Nat.mul_le_mul_right _ h1)
  · have h2 : 2^c ≤ 2 * k := by
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · rw [h0, pow_zero]; omega
      · have hlt : ¬ k ≤ 2^(c - 1) := Nat.find_min hex (by omega)
        have : 2^c = 2 * 2^(c - 1) := by
          conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ]
          ring
        omega
    have h3 : 2^(c + 1) * (2 * U₁) = 4 * (2^c * U₁) := by rw [pow_succ]; ring
    have h4 : 2^c * U₁ ≤ k * (2 * U₁) := by nlinarith
    linarith

section DsgG
variable {X R Ix 𝔹 C E : Type} [Fintype X] [Fintype R] [Fintype Ix] [Fintype 𝔹] [Fintype C] [Fintype E]
  {K_rows v lam a nB : ℕ} {A : Type} [Fintype A]
  {F : UF X} {K : Fk C E} {s c₀ m' : ℕ} {ct : ℕ → ℤ} {kB : ℕ}
  (D : Dsg F R (Nk K_rows v lam a nB A × Bool) Ix 𝔹 C)
  (ok : D.Wk K s c₀ m' ct kB)

include ok in
omit [Fintype R] [Fintype Ix] [Fintype 𝔹] [Fintype C] [Fintype E] in
/-- Lower and upper bounds on the number of `.g` packets in a `Dsg.Ok`. -/
theorem card_g_bounds (hmn : ∀ e k, ¬ D.mn (e, k) →
    (∃ y : A, ∃ j : Fin a, e = .inr (.inr (.inl (y, j)))) ∨
    (∃ t : Fin nB × Fin 24, ∃ c : Fin K_rows, e = .inr (.inr (.inr (t, c))))) :
    let Y := D.lay K s c₀ m'
    6 * m' ≤ (univ.filter fun u : F.P => Y.st u = .g).card ∧
    (univ.filter fun u : F.P => Y.st u = .g).card ≤
      6 * m' +
      (univ.filter fun u : F.P => D.base u.1 = none ∧ ¬ D.lg u.1).card +
      (univ.filter fun u : F.P => D.base u.1 = none ∧ D.lg u.1).card +
      8 * ((univ.filter fun w : {u : F.P // ¬ D.lg u.1} => D.base w.1.1 = none).card +
        4 * a * Fintype.card A + 96 * nB * K_rows) := by
  let Y := D.lay K s c₀ m'
  constructor
  · -- Lower bound: `6 * m'` packets in `.re` blocks.
    let p6 : Fin 6 → ℕ := fun i => if i.1 < 3 then i.1 else i.1 + 2
    have p6_lt : ∀ i : Fin 6, p6 i < 8 := fun i => by unfold p6; have := i.2; split_ifs <;> omega
    have p6_ne : ∀ i : Fin 6, p6 i ≠ 3 ∧ p6 i ≠ 4 := fun i => by unfold p6; have := i.2; split_ifs <;> omega
    have p6_inj : Function.Injective p6 := fun i j h => Fin.ext (by
      unfold p6 at h; have := i.2; have := j.2; split_ifs at h <;> omega)
    have hcard : 6 * m' = Fintype.card (Fin m' × Fin 6) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    rw [hcard, ← card_univ]
    refine card_le_card_of_injOn (fun p : Fin m' × Fin 6 => F.pk (D.rp p.1.1).1 (8 * (D.rp p.1.1).2 + p6 p.2))
      (fun ⟨k, i⟩ _ => ?_) (fun ⟨k, i⟩ _ ⟨k', i'⟩ _ heq => ?_)
    · obtain ⟨hlg, hbne, h2, hz⟩ := ok.rp1 k.1 k.2
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hbne
      have hlen := (ok.ll _ hlg).1
      have hst : Y.st (F.pk (D.rp k.1).1 (8 * (D.rp k.1).2 + p6 i)) = .g := by
        have h1 : Y.st (F.pk (D.rp k.1).1 (8 * (D.rp k.1).2 + p6 i)) = Y.sa (D.rp k.1).1 (8 * (D.rp k.1).2 + p6 i) :=
          Lay.st_pk (by have := p6_lt i; omega)
        rw [h1]
        exact (Dsg.Wk.sa_b hc (by omega) (p6_lt i)).trans (by
          rw [ok.bk_re k.2]
          change (if p6 i = 3 ∨ p6 i = 4 then .r k.1 else .g : Sts R D.G Ix 𝔹 K.J) = .g
          rw [if_neg (by have := p6_ne i; omega)])
      exact mem_filter.2 ⟨mem_univ _, hst⟩
    · have l1 := (ok.ll _ (ok.rp1 k.1 k.2).1).1
      have l2 := (ok.ll _ (ok.rp1 k'.1 k'.2).1).1
      have z1 := ok.rp1 k.1 k.2
      have z2 := ok.rp1 k'.1 k'.2
      dsimp only at heq
      obtain ⟨hpr, hp6⟩ := ok.pl z1.1 z2.1 (by omega) (by omega) (p6_lt i) (p6_lt i') heq
      exact Prod.ext (Fin.ext (ok.rp2 k.1 k.2 k'.1 k'.2 hpr)) (p6_inj hp6)
  · -- Upper bound: partition `.g` packets into non-row short, non-row long, `.re`, `.gr`.
    let S1 := univ.filter fun u : F.P => D.base u.1 = none ∧ ¬ D.lg u.1
    let S2 := univ.filter fun u : F.P => D.base u.1 = none ∧ D.lg u.1
    let S3 := univ.filter fun u : F.P => D.base u.1 ≠ none ∧ u.2.1 < 8 * D.Zb ∧ ∃ k < m', D.rp k = (u.1, u.2.1 / 8) ∧ u.2.1 % 8 ≠ 3 ∧ u.2.1 % 8 ≠ 4
    let S4 := univ.filter fun u : F.P => D.base u.1 ≠ none ∧ u.2.1 < 8 * D.Zb ∧ D.bk m' u.1 (u.2.1 / 8) = .gr
    have hcov : (univ.filter fun u : F.P => Y.st u = .g) ⊆ S1 ∪ (S2 ∪ (S3 ∪ S4)) := fun u hu => by
      have hg := (mem_filter.1 hu).2
      rcases hb : D.base u.1 with _ | c
      · by_cases hlg : D.lg u.1
        · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hb, hlg⟩))
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hb, hlg⟩)
      · by_cases hk : u.2.1 < 8 * D.Zb
        · have hst : Y.st u = (D.lay K s c₀ m').bs c (D.bk m' u.1 (u.2.1 / 8)) (u.2.1 % 8) := by
            have h1 : Y.st u = Y.sa u.1 u.2.1 := rfl
            rw [h1]
            conv_lhs => rw [show u.2.1 = 8 * (u.2.1 / 8) + u.2.1 % 8 by omega]
            exact Dsg.Wk.sa_b hb (Nat.div_lt_of_lt_mul hk) (Nat.mod_lt _ (by norm_num))
          rw [hst] at hg
          rcases hB : D.bk m' u.1 (u.2.1 / 8) with _ | _ | k | γ <;> rw [hB] at hg
          · cases hg
          · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, by simp [hb], hk, hB⟩)))
          · obtain ⟨hk', hrp⟩ := Dsg.Wk.bk_re' hB
            have hne : u.2.1 % 8 ≠ 3 ∧ u.2.1 % 8 ≠ 4 := by
              change (if u.2.1 % 8 = 3 ∨ u.2.1 % 8 = 4 then .r k else .g : Sts R D.G Ix 𝔹 K.J) = .g at hg
              split_ifs at hg with h1
              omega
            exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, by simp [hb], hk, k, hk', hrp, hne.1, hne.2⟩)))
          · change (if u.2.1 % 8 = 1 + D.ep γ then .s γ false c else if u.2.1 % 8 = 5 + D.ep γ then .s γ true c else .m c : Sts R D.G Ix 𝔹 K.J) = .g at hg
            split_ifs at hg
        · have hst : Y.st u = Y.zs c (Y.zk u.1) (u.2.1 - 8 * D.Zb) := by
            have h1 : Y.st u = Y.sa u.1 u.2.1 := rfl
            rw [h1]
            conv_lhs => rw [show u.2.1 = 8 * Y.Zb + (u.2.1 - 8 * D.Zb) by change u.2.1 = 8 * D.Zb + _; omega]
            exact Lay.sa_zone (Y := Y) hb (u.2.1 - 8 * D.Zb)
          rw [hst] at hg
          rcases hz : Y.zk u.1 with _ | i <;> rw [hz] at hg
          · cases hg
          · dsimp only [Lay.zs] at hg; split_ifs at hg
    have hS3 : S3.card ≤ 6 * m' := by
      have hcard : 6 * m' = ((range m' ×ˢ range 8).filter fun p => p.2 ≠ 3 ∧ p.2 ≠ 4).card := by
        have h1 : ((range 8).filter fun q => q ≠ 3 ∧ q ≠ 4).card = 6 := by decide
        have e : ((range m' ×ˢ range 8).filter fun p => p.2 ≠ 3 ∧ p.2 ≠ 4) =
            range m' ×ˢ ((range 8).filter fun q => q ≠ 3 ∧ q ≠ 4) := by
          ext ⟨k, q⟩; simp only [mem_filter, mem_product]; tauto
        rw [e, card_product, card_range, h1, mul_comm]
      rw [hcard]
      refine card_le_card_of_forall_subsingleton
        (fun u p => D.rp p.1 = (u.1, u.2.1 / 8) ∧ p.2 = u.2.1 % 8)
        (fun u hu => by
          obtain ⟨-, -, -, k, hk, hrp, h3, h4⟩ := mem_filter.1 hu
          exact ⟨(k, u.2.1 % 8), mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hk, mem_range.2 (by omega)⟩, h3, h4⟩, hrp, rfl⟩)
        fun p _ u₁ hu₁ u₂ hu₂ => by
          have e1 := hu₁.2.1.symm.trans hu₂.2.1
          have e2 := hu₁.2.2.symm.trans hu₂.2.2
          have hx : u₁.1 = u₂.1 := congrArg Prod.fst e1
          have hz : u₁.2.1 / 8 = u₂.2.1 / 8 := congrArg Prod.snd e1
          have m1 : u₁.2.1 = 8 * (u₁.2.1 / 8) + u₁.2.1 % 8 := by omega
          have m2 : u₂.2.1 = 8 * (u₂.2.1 / 8) + u₂.2.1 % 8 := by omega
          have hev : u₁.2.1 = u₂.2.1 := by omega
          rcases u₁ with ⟨x₁, k₁⟩; rcases u₂ with ⟨x₂, k₂⟩
          dsimp only at hx hev; subst hx
          exact congrArg (Sigma.mk x₁) (Fin.ext hev)
    have hnl : (univ.filter fun l : Nk K_rows v lam a nB A × Bool => ¬ D.mn l).card ≤
        2 * a * Fintype.card A + 48 * nB * K_rows := by
      let L1 := univ.filter fun l : Nk K_rows v lam a nB A × Bool =>
        ∃ y : A, ∃ j : Fin a, l.1 = .inr (.inr (.inl (y, j)))
      let L2 := univ.filter fun l : Nk K_rows v lam a nB A × Bool =>
        ∃ t : Fin nB × Fin 24, ∃ c : Fin K_rows, l.1 = .inr (.inr (.inr (t, c)))
      have hsub : (univ.filter fun l : Nk K_rows v lam a nB A × Bool => ¬ D.mn l) ⊆ L1 ∪ L2 := fun l hl => by
        rcases hmn l.1 l.2 (mem_filter.1 hl).2 with h1 | h2
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2⟩)
      have hL1 : L1.card ≤ 2 * a * Fintype.card A := by
        have hcard : 2 * a * Fintype.card A = Fintype.card (A × Fin a × Bool) := by
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
        rw [hcard, ← card_univ]
        refine card_le_card_of_forall_subsingleton
          (fun (l : Nk K_rows v lam a nB A × Bool) (p : A × Fin a × Bool) =>
            l = (.inr (.inr (.inl (p.1, p.2.1))), p.2.2))
          (fun l hl => by
            obtain ⟨y, j, hj⟩ := (mem_filter.1 hl).2
            exact ⟨(y, j, l.2), mem_univ _, Prod.ext hj rfl⟩)
          fun p _ l₁ hl₁ l₂ hl₂ => Eq.trans hl₁.2 hl₂.2.symm
      have hL2 : L2.card ≤ 48 * nB * K_rows := by
        have hcard : 48 * nB * K_rows = Fintype.card ((Fin nB × Fin 24) × Fin K_rows × Bool) := by
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
        rw [hcard, ← card_univ]
        refine card_le_card_of_forall_subsingleton
          (fun (l : Nk K_rows v lam a nB A × Bool) (p : (Fin nB × Fin 24) × Fin K_rows × Bool) =>
            l = (.inr (.inr (.inr (p.1, p.2.1))), p.2.2))
          (fun l hl => by
            obtain ⟨t, c, ht⟩ := (mem_filter.1 hl).2
            exact ⟨(t, c, l.2), mem_univ _, Prod.ext ht rfl⟩)
          fun p _ l₁ hl₁ l₂ hl₂ => Eq.trans hl₁.2 hl₂.2.symm
      exact (card_le_card hsub).trans ((card_union_le L1 L2).trans (Nat.add_le_add hL1 hL2))
    have hS4 : S4.card ≤ 8 * ((univ.filter fun w : {u : F.P // ¬ D.lg u.1} => D.base w.1.1 = none).card +
        4 * a * Fintype.card A + 96 * nB * K_rows) := by
      let GrB := (univ.filter fun w : {u : F.P // ¬ D.lg u.1} => D.base w.1.1 = none).image (fun w => D.ho (.inl w)) ∪
        ((univ.filter fun l : Nk K_rows v lam a nB A × Bool => ¬ D.mn l).image (fun l => D.ho (.inr l)) ∪
         (univ.filter fun l : Nk K_rows v lam a nB A × Bool => ¬ D.mn l).image D.ce)
      have hGr : GrB.card ≤ (univ.filter fun w : {u : F.P // ¬ D.lg u.1} => D.base w.1.1 = none).card +
          4 * a * Fintype.card A + 96 * nB * K_rows := by
        have h1 : ((univ.filter fun l : Nk K_rows v lam a nB A × Bool => ¬ D.mn l).image (fun l => D.ho (.inr l))).card ≤
            2 * a * Fintype.card A + 48 * nB * K_rows := card_image_le.trans hnl
        have h2 : ((univ.filter fun l : Nk K_rows v lam a nB A × Bool => ¬ D.mn l).image D.ce).card ≤
            2 * a * Fintype.card A + 48 * nB * K_rows := card_image_le.trans hnl
        have h3 := card_union_le ((univ.filter fun w : {u : F.P // ¬ D.lg u.1} => D.base w.1.1 = none).image (fun w => D.ho (.inl w)))
          ((univ.filter fun l : Nk K_rows v lam a nB A × Bool => ¬ D.mn l).image (fun l => D.ho (.inr l)) ∪
           (univ.filter fun l : Nk K_rows v lam a nB A × Bool => ¬ D.mn l).image D.ce)
        have h4 := card_union_le ((univ.filter fun l : Nk K_rows v lam a nB A × Bool => ¬ D.mn l).image (fun l => D.ho (.inr l)))
          ((univ.filter fun l : Nk K_rows v lam a nB A × Bool => ¬ D.mn l).image D.ce)
        have h5 : ((univ.filter fun w : {u : F.P // ¬ D.lg u.1} => D.base w.1.1 = none).image (fun w => D.ho (.inl w))).card ≤
            (univ.filter fun w : {u : F.P // ¬ D.lg u.1} => D.base w.1.1 = none).card := card_image_le
        have hadd : (2 * a * Fintype.card A + 48 * nB * K_rows) + (2 * a * Fintype.card A + 48 * nB * K_rows) =
            4 * a * Fintype.card A + 96 * nB * K_rows := by ring
        dsimp only [GrB] at *
        omega
      have hS4_le : S4.card ≤ (GrB ×ˢ range 8).card := by
        refine card_le_card_of_forall_subsingleton
          (fun (u : F.P) (p : (X × ℕ) × ℕ) => p.1 = (u.1, u.2.1 / 8) ∧ p.2 = u.2.1 % 8)
          (fun u hu => by
            obtain ⟨-, -, -, hB⟩ := mem_filter.1 hu
            have hgr : (∃ γ, ¬ D.mg γ ∧ D.hd γ ∧ D.ho γ = (u.1, u.2.1 / 8)) ∨
                ∃ l, ¬ D.mn l ∧ D.ce l = (u.1, u.2.1 / 8) := by
              unfold Dsg.bk at hB
              split_ifs at hB with h1 h2 h3
              exact h2
            refine ⟨((u.1, u.2.1 / 8), u.2.1 % 8), mem_product.2 ⟨?_, mem_range.2 (by omega)⟩, rfl, rfl⟩
            rcases hgr with ⟨γ, hmg, -, hho⟩ | ⟨l, hln, hce⟩
            · rcases γ with w | l
              · exact mem_union_left _ (mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, not_not.1 hmg⟩, hho⟩)
              · exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨l, mem_filter.2 ⟨mem_univ _, hmg⟩, hho⟩))
            · exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨l, mem_filter.2 ⟨mem_univ _, hln⟩, hce⟩)))
          fun p _ u₁ hu₁ u₂ hu₂ => by
            have e1 := hu₁.2.1.symm.trans hu₂.2.1
            have e2 := hu₁.2.2.symm.trans hu₂.2.2
            have hx : u₁.1 = u₂.1 := congrArg Prod.fst e1
            have hz : u₁.2.1 / 8 = u₂.2.1 / 8 := congrArg Prod.snd e1
            have m1 : u₁.2.1 = 8 * (u₁.2.1 / 8) + u₁.2.1 % 8 := by omega
            have m2 : u₂.2.1 = 8 * (u₂.2.1 / 8) + u₂.2.1 % 8 := by omega
            have hev : u₁.2.1 = u₂.2.1 := by omega
            rcases u₁ with ⟨x₁, k₁⟩; rcases u₂ with ⟨x₂, k₂⟩
            dsimp only at hx hev; subst hx
            exact congrArg (Sigma.mk x₁) (Fin.ext hev)
      calc S4.card ≤ (GrB ×ˢ range 8).card := hS4_le
        _ = 8 * GrB.card := by rw [card_product, card_range, mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left 8 hGr
    have hc : (univ.filter fun u : F.P => Y.st u = .g).card ≤ S1.card + S2.card + S3.card + S4.card := by
      have h1 := card_le_card hcov
      have h2 := card_union_le S1 (S2 ∪ (S3 ∪ S4))
      have h3 := card_union_le S2 (S3 ∪ S4)
      have h4 := card_union_le S3 S4
      exact h1.trans (h2.trans (by omega))
    calc (univ.filter fun u : F.P => Y.st u = .g).card
        ≤ S1.card + S2.card + S3.card + S4.card := hc
      _ ≤ 6 * m' + S1.card + S2.card + 8 * ((univ.filter fun w : {u : F.P // ¬ D.lg u.1} => D.base w.1.1 = none).card +
          4 * a * Fintype.card A + 96 * nB * K_rows) := by omega

include ok in
omit [Fintype R] [Fintype Ix] [Fintype E] [Fintype A] in
/-- Upper bound on the number of bundle packets `.b`. -/
theorem card_b_le :
    (univ.filter fun u : F.P => ∃ r i σ, (D.lay K s c₀ m').st u = .b r i σ).card ≤
      Fintype.card 𝔹 * (Fintype.card C + K.n) := by
  have hsub : (univ.filter fun u : F.P => ∃ r i σ, (D.lay K s c₀ m').st u = .b r i σ) ⊆
      ((univ : Finset (𝔹 × C)).image fun p => F.pk (D.cu p.1 p.2) 0) ∪
      ((univ : Finset (𝔹 × Fin K.n)).image fun p => F.pk (D.pu p.1) (8 * D.Zb + 1 + p.2.1)) := by
    intro u hu
    obtain ⟨-, r, i, σ, hst⟩ := mem_filter.1 hu
    have hbn : D.base u.1 = none := by
      rcases hb : D.base u.1 with _ | c
      · rfl
      · exact absurd (by rw [UF.pk_self]; exact hst) ((Dsg.Wk.bs_z hb u.2.2).2 r i σ)
    rw [← UF.pk_self u, Dsg.Wk.st_n hbn u.2.2] at hst
    rcases ok.sp_b hst with ⟨c, h1, -, -⟩ | ⟨p, h1, h2, -, -⟩
    · refine mem_union_left _ (mem_image.2 ⟨(r, c), mem_univ _, ?_⟩)
      exact (Dsg.pk_one (h1 ▸ (ok.cu1 r c).2.1) h1).symm
    · refine mem_union_right _ (mem_image.2 ⟨(r, p), mem_univ _, ?_⟩)
      rw [← h1, ← h2, UF.pk_self]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((univ : Finset (𝔹 × C)).image _).card + ((univ : Finset (𝔹 × Fin K.n)).image _).card := card_union_le _ _
    _ ≤ Fintype.card (𝔹 × C) + Fintype.card (𝔹 × Fin K.n) := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin]; ring

end DsgG
end LargeTrees.LongChains
