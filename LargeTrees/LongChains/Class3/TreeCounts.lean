import LargeTrees.LongChains.Class3.Scales
import LargeTrees.LongChains.Tree.Units

/-!
# Class 3: elementary tree, bundle, quota, and spike-label bounds

- `leaf_count_ge`: every tree with `2 ≤ n` has `m G ≤ 2 * leafCount G`.
- `max_deg_small`: under `UnifInt S (fun _ => ∅)`, max degree is eventually `≤ max B (δ * m)`.
- `sum_bn_le`: `∑ j : Fin mJ, bn (k3 j₀ ρ₂) X₀ X₁ U b' j ≤ ρ₂ * (20 * u * b')`.
- `USplit.parent_deg`: a singleton unit has at most `G.degree (U.e y true)` child units.
- `USplit.disj_C`: distinct units have disjoint vertex lists.
- `even_split`: every even `H` past a threshold splits as `20*u*b' + 2*T'` with `2*b' ≤ T' ≤ 3*b'`.
- `spike_labels`: choose `c₀` and `x i` for `Lay.Fr.ready` and `Dsg.lfr` from `StartG`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset Filter
open scoped Classical

/-- Every tree on at least 2 vertices has at least `m G / 2` leaves. -/
theorem leaf_count_ge {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) (hn : 2 ≤ n) :
    m G ≤ 2 * leafCount G := by
  have hsum := skel_degree_sum hG
  let L := univ.filter fun v : Fin n => G.degree v = 1
  have hLsub : L ⊆ skel G := fun v hv => mem_filter.2 ⟨mem_univ _, by have := (mem_filter.1 hv).2; omega⟩
  have hsplit := sum_sdiff (f := fun v => G.degree v) hLsub
  have hLsum : ∑ v ∈ L, G.degree v = L.card := by
    rw [sum_congr rfl fun v hv => (mem_filter.1 hv).2, sum_const, smul_eq_mul, mul_one]
  have hBsum : 3 * (skel G \ L).card ≤ ∑ v ∈ skel G \ L, G.degree v := by
    refine (by rw [sum_const, smul_eq_mul, mul_comm] : 3 * (skel G \ L).card = ∑ _v ∈ skel G \ L, 3).le.trans ?_
    refine sum_le_sum fun v hv => ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    have hd2 : G.degree v ≠ 2 := (mem_filter.1 h1).2
    have hd1 : G.degree v ≠ 1 := fun e => h2 (mem_filter.2 ⟨mem_univ _, e⟩)
    have hd0 : G.degree v ≠ 0 := fun e => by
      haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      obtain ⟨w, hw⟩ := exists_ne v
      obtain ⟨p⟩ := hG.isConnected.preconnected v w
      cases p with
      | nil => exact hw rfl
      | cons hadj _ =>
        have : 0 < G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]
          exact card_pos.2 ⟨_, (G.mem_neighborFinset _ _).2 hadj⟩
        omega
    omega
  have hcard : (skel G \ L).card + L.card = (skel G).card := card_sdiff_add_card_eq_card hLsub
  have htot : L.card + ∑ v ∈ skel G \ L, G.degree v = 2 * m G := by
    rw [← hLsum, add_comm, hsplit, hsum]
  have hmc : m G = (skel G).card - 1 := rfl
  have hLc : leafCount G = L.card := rfl
  rw [hmc, hLc]
  rcases Nat.eq_zero_or_pos (skel G).card with h0 | hpos <;> omega

/-- Under `UnifInt`, every vertex has degree at most `max B (δ * m)`. -/
theorem max_deg_small {S : TreeSeq} (h : UnifInt S fun _ => ∅) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ᶠ j in atTop, ∀ v : Fin (S.N j), ((S.G j).degree v : ℝ) ≤ max (B : ℝ) (δ * m (S.G j)) := by
  obtain ⟨B, hB⟩ := h δ hδ
  refine ⟨max B 2, ?_⟩
  filter_upwards [hB] with j hj v
  by_cases hv : (S.G j).degree v ≤ max B 2
  · exact (Nat.cast_le.2 hv).trans (le_max_left _ _)
  · refine le_trans ?_ (hj.trans (le_max_right _ _))
    exact_mod_cast (single_le_sum (f := fun w => (S.G j).degree w) (fun _ _ => Nat.zero_le _)
      (mem_filter.2 ⟨mem_univ _, not_mem_empty _, by omega, by omega⟩) : (S.G j).degree v ≤ tailMass (S.G j) ∅ B)

/-- Geometric bound on the total number of bundles across all scales. -/
theorem sum_bn_le_of {κ : ℕ → ℝ} {U b' mJ : ℕ} {X₀ X₁ : ℝ} (hk0 : ∀ j, 0 ≤ κ j) (hk20 : ∀ j, κ j ≤ 20)
    (hU : 0 < U) (hb : 0 < b') (hX0 : 0 < X₀) (hX1 : X₀ < X₁) :
    ∑ j : Fin mJ, bn κ X₀ X₁ U b' j.1 ≤ 80 * X₁ * b' := by
  let T : Finset (Fin mJ) := univ.filter fun j => ((2^j.1 * U : ℕ) : ℝ) < X₁ * b'
  have hzero : (∑ j : Fin mJ, ((bn κ X₀ X₁ U b' j.1 : ℕ) : ℝ)) =
      ∑ j ∈ T, ((bn κ X₀ X₁ U b' j.1 : ℕ) : ℝ) := by
    symm
    refine sum_subset (subset_univ T) fun j _ hj => ?_
    have hge : X₁ * b' ≤ ((2^j.1 * U : ℕ) : ℝ) := not_lt.1 fun h => hj (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [bn_zero hX0 hX1 hb hge, Nat.cast_zero]
  rw [Nat.cast_sum, hzero]
  have hterm : ∀ j : Fin mJ, ((bn κ X₀ X₁ U b' j.1 : ℕ) : ℝ) ≤ 40 * ((2^j.1 * U : ℕ) : ℝ) := fun j => by
    have h1 := (div_le_iff₀ (tot_pos hU j.1)).1 (bn_eta1 (κ := κ) (X₀ := X₀) (X₁ := X₁) (b := b') hU hk0 j.1)
    have h2 := mul_le_mul (hk20 j.1) (tot_le hU j.1) (tot_pos hU j.1).le (by norm_num)
    linarith only [h1, h2]
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  rw [← mul_sum]
  by_cases hne : T.Nonempty
  · obtain ⟨jm, hjm, hmax⟩ := exists_max_image T (fun j : Fin mJ => j.1) hne
    have hsub : T ⊆ univ.filter fun j : Fin mJ => j.1 ≤ jm.1 := fun j hj =>
      mem_filter.2 ⟨mem_univ _, hmax j hj⟩
    have hsum : ∑ j ∈ T, 2^j.1 * U ≤ 2 * (2^jm.1 * U) := by
      refine (sum_le_sum_of_subset hsub).trans ?_
      have e : ∑ j ∈ univ.filter (fun j : Fin mJ => j.1 ≤ jm.1), 2^j.1 * U ≤
          ∑ k ∈ range (jm.1 + 1), 2^k * U := by
        rw [← sum_image (f := fun k => 2^k * U) (g := fun j : Fin mJ => j.1) (fun j _ j' _ e => Fin.ext e)]
        exact sum_le_sum_of_subset fun k hk => by
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
          exact mem_range.2 (by have := (mem_filter.1 hj).2; omega)
      refine e.trans ?_
      rw [← sum_mul]
      have hgeom : ∑ k ∈ range (jm.1 + 1), 2^k = 2^(jm.1 + 1) - 1 := by
        induction jm.1 with
        | zero => simp
        | succ k ih => rw [sum_range_succ, ih, pow_succ]; omega
      rw [hgeom]
      have h2p : 2^(jm.1 + 1) - 1 ≤ 2 * 2^jm.1 := by
        have : 2^(jm.1 + 1) = 2 * 2^jm.1 := by rw [pow_succ]; ring
        omega
      exact (Nat.mul_le_mul_right U h2p).trans_eq (mul_assoc _ _ _)
    have hsumR : ∑ j ∈ T, ((2^j.1 * U : ℕ) : ℝ) ≤ 2 * ((2^jm.1 * U : ℕ) : ℝ) := by exact_mod_cast hsum
    have hlt := (mem_filter.1 hjm).2
    linarith only [hsumR, hlt]
  · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty, mul_zero]
    have : (0 : ℝ) ≤ X₁ := hX0.le.trans hX1.le; positivity

/-- `sum_bn_le_of` for the Class 3 tiers. -/
theorem sum_bn_le {U b' j₀ mJ : ℕ} {ρ₂ X₀ X₁ : ℝ}
    (hU : 0 < U) (hb : 0 < b') (r0 : 0 < ρ₂) (r2 : ρ₂ ≤ 1 / 10^66)
    (hX0 : 0 < X₀) (hX1 : X₀ < X₁) :
    ∑ j : Fin mJ, bn (k3 j₀ ρ₂) X₀ X₁ U b' j.1 ≤ 80 * X₁ * b' :=
  sum_bn_le_of (fun j => by
    unfold k3 tier; split_ifs
    · exact (kb3_bd (by norm_num) (by norm_num)).1
    · exact (kb3_bd r0.le (by linarith only [r2])).1) (fun j => by
    unfold k3 tier; split_ifs
    · exact (kb3_bd (by norm_num) (by norm_num)).2
    · exact (kb3_bd r0.le (by linarith only [r2])).2) hU hb hX0 hX1

/-- Convenience corollary: total bundles `≤ ρ₂ * (20 * u * b')`. -/
theorem sum_bn_le_rho {U b' j₀ mJ : ℕ} {ρ₂ X₀ X₁ : ℝ} {u : ℕ}
    (hU : 0 < U) (hb : 0 < b') (r0 : 0 < ρ₂) (r2 : ρ₂ ≤ 1 / 10^66)
    (hX0 : 0 < X₀) (hX1 : X₀ < X₁) (hu1 : 2 * X₁ + 3 ≤ ρ₂ / 48 * (20 * u)) :
    (∑ j : Fin mJ, (bn (k3 j₀ ρ₂) X₀ X₁ U b' j.1 : ℝ)) ≤ ρ₂ * (20 * u * b') := by
  have h1 := sum_bn_le (U := U) (b' := b') (j₀ := j₀) (mJ := mJ) hU hb r0 r2 hX0 hX1
  have bR : (0 : ℝ) < b' := by exact_mod_cast hb
  have hnn : (0 : ℝ) ≤ ρ₂ * (u : ℝ) * (b' : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_right hu1 bR.le
  have h3 : (80 : ℝ) * X₁ * b' ≤ ρ₂ * (20 * u * b') := by linarith only [h2, hnn, bR]
  rw [Nat.cast_sum] at h1
  exact h1.trans h3

/-- Distinct units have disjoint vertex lists. -/
theorem USplit.disj_C {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {X : Type} [Fintype X]
    (U : USplit G A X) {x y : X} {v : Fin n} (hne : x ≠ y) (hx : v ∈ U.C x) (hy : v ∈ U.C y) : False := by
  have hnd : (∑ i, (U.C i : Multiset (Fin n)) + A.val).Nodup := U.verts ▸ univ.nodup
  have hsum : (∑ i, (U.C i : Multiset (Fin n))).Nodup := (Multiset.nodup_add.1 hnd).1
  rw [sum_eq_add_sum_diff_singleton (mem_univ x)] at hsum
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 hsum).2.2 (Multiset.mem_coe.2 hx)
    ((Finset.mem_sum _ _).2 ⟨y, mem_sdiff.2 ⟨mem_univ _, by simp [hne.symm]⟩, Multiset.mem_coe.2 hy⟩)

/-- A unit has at most `G.degree (U.e y true)` child units. -/
theorem USplit.parent_deg {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {X : Type} [Fintype X]
    (U : USplit G A X) (y : X) :
    (univ.filter fun x => U.up x = .inr y).card ≤ G.degree (U.e y true) := by
  rw [← G.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (fun x => U.e x false) (fun x hx => ?_) (fun x _ x' _ h => ?_)
  · exact (G.mem_neighborFinset _ _).2 (U.lkX x y (mem_filter.1 hx).2)
  · by_contra hne
    have fm : ∀ z, U.e z false ∈ U.C z := fun z => by obtain ⟨l, hl⟩ := U.xf z; rw [hl]; simp
    change U.e x false = U.e x' false at h
    exact U.disj_C hne (fm x) (by rw [h]; exact fm x')

/-- Split any sufficiently large even `H` as `20 * u * b' + 2 * T'` with `B ≤ b'` and `2 * b' ≤ T' ≤ 3 * b'`. -/
theorem even_split {u B H : ℕ} (hH : Even H) (hbig : (20 * u + 5) * (B + 20 * u + 5) ≤ H) :
    ∃ b' T' : ℕ, B ≤ b' ∧ 2 * b' ≤ T' ∧ T' ≤ 3 * b' ∧ 20 * u * b' + 2 * T' = H := by
  let b' := H / (20 * u + 5)
  have hb1 : B + 20 * u + 5 ≤ b' := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hbig)
  have hmul : 20 * u * b' + 5 * b' ≤ H := by
    have h0 := Nat.mul_div_le H (20 * u + 5)
    have h1 : (20 * u + 5) * b' = 20 * u * b' + 5 * b' := by ring
    exact h1 ▸ h0
  have hrem : H < 20 * u * b' + 5 * b' + (20 * u + 5) := by
    have h1 := Nat.div_add_mod H (20 * u + 5)
    have h2 := Nat.mod_lt H (show 0 < 20 * u + 5 by omega)
    have h3 : (20 * u + 5) * b' = 20 * u * b' + 5 * b' := by ring
    change (20 * u + 5) * b' + H % (20 * u + 5) = H at h1
    omega
  have hev : Even (H - 20 * u * b') := by
    obtain ⟨k, hk⟩ := hH
    have h10 : 20 * u * b' = 2 * (10 * u * b') := by ring
    have hle : 10 * u * b' ≤ k := by omega
    refine ⟨k - 10 * u * b', by omega⟩
  obtain ⟨T', hT'⟩ := hev
  exact ⟨b', T', by omega, by omega, by omega, by omega⟩

/-- Choose `c₀` and spike labels `x i` satisfying both `Lay.Fr.ready` and `Dsg.lfr`. -/
theorem spike_labels {U₁ X_st N q H : ℕ} (hU : 2 ≤ U₁) (σ : Bool)
    (p : Fin U₁ → ℕ) (hmono : Monotone p) (hp : ∀ i, X_st ≤ p i ∧ p i < N)
    (hq : X_st ≤ q ∧ q ≤ N) (hX : U₁ < X_st) (hH : 4 * (N + 2 * U₁ + 2) + 2 * X_st + 100 < H) :
    ∃ (c₀ : ℕ) (x : ℕ → ℕ),
      (1 ≤ c₀ ∧ c₀ + 1 ≤ U₁) ∧
      (∀ i (hi : i < U₁), ((if σ then (H : ℤ) + p ⟨i, hi⟩ else -1 - p ⟨i, hi⟩) - x i).natAbs + (2 * i + 2) = H) ∧
      (∀ i < U₁, X_st ≤ x i ∧ x i + X_st + 1 ≤ H) ∧
      (∀ i < U₁, ∀ j < U₁, i < j → x i + 2 ≤ x j ∨ x j + 2 ≤ x i) ∧
      ((∀ i < U₁, 2 * x i + 2 ≤ H) ∨ ∀ i < U₁, H + 2 ≤ 2 * x i) ∧
      (U₁ < H - q ∧ (H - q) + U₁ < H) ∧
      (∀ i, fok U₁ c₀ (.g i none) → H - q ≠ x i ∧ H - q ≠ H - x i ∧ H - q ≠ H - 1 - x i) ∧
      (∀ i < U₁, x i ≤ N + 2 * U₁ + 2 ∨ (H ≤ x i + (N + 2 * U₁ + 2) ∧ x i ≤ H)) := by
  let x : ℕ → ℕ := fun i =>
    if hi : i < U₁ then
      if σ then p ⟨i, hi⟩ + (2 * i + 2) else H - 1 - p ⟨i, hi⟩ - (2 * i + 2)
    else 0
  let bad : ℕ → Prop := fun i => ∃ hi : i < U₁, q = p ⟨i, hi⟩ + (2 * i + 2) ∨ q = p ⟨i, hi⟩ + (2 * i + 3)
  let c₀ : ℕ := if h : ∃ i, bad i then (if h.choose = 0 then 1 else h.choose) else 1
  have hc₀ : 1 ≤ c₀ ∧ c₀ + 1 ≤ U₁ := by
    unfold c₀; split_ifs with h h0
    · omega
    · have := h.choose_spec.1; omega
    · omega
  have hnot_bad : ∀ i, fok U₁ c₀ (.g i none) → ¬ bad i := by
    intro i hi hbi
    obtain ⟨h1, h2, h3⟩ := hi
    have hbad_ex : ∃ j, bad j := ⟨i, hbi⟩
    have hc_eq : c₀ = if hbad_ex.choose = 0 then 1 else hbad_ex.choose := dif_pos hbad_ex
    obtain ⟨hj, hqj⟩ := hbad_ex.choose_spec
    obtain ⟨hi', hqi⟩ := hbi
    have hne : i ≠ hbad_ex.choose := by
      intro e
      subst e
      rw [hc_eq] at h2 h3
      split_ifs at h2 h3 with h0
      · exact h2 (by omega)
      · exact h3 rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono (show (⟨i, hi'⟩ : Fin U₁) ≤ ⟨hbad_ex.choose, hj⟩ from hlt.le)
      rcases hqi with hqi | hqi <;> rcases hqj with hqj | hqj <;> omega
    · have := hmono (show (⟨hbad_ex.choose, hj⟩ : Fin U₁) ≤ ⟨i, hi'⟩ from hgt.le)
      rcases hqi with hqi | hqi <;> rcases hqj with hqj | hqj <;> omega
  refine ⟨c₀, x, hc₀, ?_, ?_, ?_, ?_, ⟨by omega, by omega⟩, ?_, ?_⟩
  · intro i hi
    have := hp ⟨i, hi⟩
    simp only [x, dif_pos hi]
    cases σ <;> simp only [if_true, if_false, Bool.false_eq_true] <;> omega
  · intro i hi
    have := hp ⟨i, hi⟩
    simp only [x, dif_pos hi]
    cases σ <;> simp only [if_true, if_false, Bool.false_eq_true] <;> omega
  · intro i hi j hj hij
    have := hp ⟨i, hi⟩; have := hp ⟨j, hj⟩
    have := hmono (show (⟨i, hi⟩ : Fin U₁) ≤ ⟨j, hj⟩ from hij.le)
    simp only [x, dif_pos hi, dif_pos hj]
    cases σ <;> simp only [if_true, if_false, Bool.false_eq_true] <;> omega
  · cases σ
    · right; intro i hi
      have := hp ⟨i, hi⟩; simp only [x, dif_pos hi, if_false, Bool.false_eq_true]; omega
    · left; intro i hi
      have := hp ⟨i, hi⟩; simp only [x, dif_pos hi, if_true]; omega
  · intro i hi
    have hnb := hnot_bad i hi
    have h1 := hi.1
    have := hp ⟨i, h1⟩
    simp only [x, dif_pos h1]
    cases σ <;> simp only [if_true, if_false, Bool.false_eq_true]
    · refine ⟨fun e => hnb ⟨h1, .inr (by omega)⟩, by omega, by omega⟩
    · refine ⟨by omega, fun e => hnb ⟨h1, .inl (by omega)⟩, fun e => hnb ⟨h1, .inr (by omega)⟩⟩
  · intro i hi
    have := hp ⟨i, hi⟩
    simp only [x, dif_pos hi]
    cases σ <;> simp only [if_true, if_false, Bool.false_eq_true]
    · exact .inr ⟨by omega, by omega⟩
    · exact .inl (by omega)

end LargeTrees.LongChains
