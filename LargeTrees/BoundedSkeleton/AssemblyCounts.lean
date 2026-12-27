import LargeTrees.BoundedSkeleton.PrepareEdge

/-!
# Class 1: counts and band widths for the assembly of `fixed.tex`

Counting facts on chain labellings, the eligible edges of F.4 ("each chain contains at least `a + 1`
eligible original edges since at most `D - 1` differences are smaller than `D`"), the band widths of
F.6 (`P_j` recursion), and the total length of the bands.
-/

open Multiset

namespace LargeTrees.BoundedSkeleton

theorem IsChains.card_eq {m : ℕ} {π L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R N : ℕ}
    (hC : IsChains m π L c R N) : N = ∑ i ∈ Finset.range m, L i := by
  have h := congrArg Multiset.card hC.labels
  simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_sum, Multiset.card_map,
    Multiset.card_range] at h
  omega

theorem IsChains.label_le' {m : ℕ} {π L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R N : ℕ}
    (hC : IsChains m π L c R N) (hπ : ∀ i, π i ≤ i) (hL : ∀ i, 1 ≤ L i) {i h : ℕ} (hi : i < m)
    (hh : h ≤ L i) : c i h ≤ N := by
  rcases Nat.eq_zero_or_pos h with rfl | h1
  · rw [hC.start i hi, skl]
    split_ifs with h0
    · have hR : R ∈ ({R} + ∑ i ∈ Finset.range m, (range (L i)).map (fun j => c i (j + 1)) :
          Multiset ℕ) := Multiset.mem_add.2 (Or.inl (Multiset.mem_singleton_self R))
      rw [hC.labels, Multiset.mem_range] at hR
      omega
    · exact hC.label_le (by have := hπ i; omega) (hL _) le_rfl
  · exact hC.label_le hi h1 hh

/-- At most `D - 1` edges of a graceful tree have length below `D`; the rest of chain `i`
(positions `1, …, L i - 1`) are eligible. -/
theorem eligible {m : ℕ} {π L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R N : ℕ} (hC : IsChains m π L c R N)
    {D : ℕ} (hD1 : 1 ≤ D) {i : ℕ} (hi : i < m) : ∃ s : Finset ℕ, L i - D ≤ s.card ∧ ∀ h ∈ s, 1 ≤ h ∧ h < L i ∧
      (c i h + D ≤ c i (h + 1) ∨ c i (h + 1) + D ≤ c i h) := by
  classical
  set f : ℕ → ℕ := fun h => len s(c i h, c i (h + 1)) with hf
  have hle : (pathE (L i + 1) (c i)).map len ≤ lens (N + 1) := by
    rw [← hC.lengths]
    exact Multiset.map_le_map (Finset.single_le_sum (f := fun i => pathE (L i + 1) (c i))
      (fun _ _ => Multiset.zero_le _) (Finset.mem_range.2 hi))
  have hpe : (pathE (L i + 1) (c i)).map len = (range (L i)).map f := by
    simp only [pathE, Multiset.map_map, Nat.add_sub_cancel]
    rfl
  rw [hpe] at hle
  have hnd : ((range (L i)).map f).Nodup := Multiset.nodup_of_le hle (nodup_lens _)
  have hinj := (Multiset.nodup_map_iff_inj_on (Multiset.nodup_range _)).1 hnd
  have hpos : ∀ h < L i, 1 ≤ f h := fun h hh =>
    (mem_lens.1 (Multiset.mem_of_le hle (Multiset.mem_map_of_mem f (Multiset.mem_range.2 hh)))).1
  refine ⟨(Finset.Ico 1 (L i)).filter (fun h => D ≤ f h), ?_, ?_⟩
  · have hsmall : ((Finset.Ico 1 (L i)).filter (fun h => ¬ D ≤ f h)).card ≤ D - 1 := by
      have := Finset.card_le_card_of_injOn (s := (Finset.Ico 1 (L i)).filter (fun h => ¬ D ≤ f h))
        (t := Finset.Ico 1 D) f ?_ ?_
      · rwa [Nat.card_Ico] at this
      · intro h hh
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq,
          Finset.mem_coe] at hh ⊢
        exact ⟨hpos h hh.1.2, by omega⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq,
          Finset.mem_coe] at hx hy
        exact hinj x (Multiset.mem_range.2 hx.1.2) y (Multiset.mem_range.2 hy.1.2) hxy
    have hsplit : ((Finset.Ico 1 (L i)).filter (fun h => D ≤ f h)).card +
        ((Finset.Ico 1 (L i)).filter (fun h => ¬ D ≤ f h)).card = L i - 1 := by
      rw [Finset.filter_card_add_filter_neg_card_eq_card, Nat.card_Ico]
    omega
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_Ico] at hh
    refine ⟨hh.1.1, hh.1.2, ?_⟩
    have := hh.2
    simp only [hf, len_mk] at this
    omega

/-- Distinct eligible positions for the layers assigned to each chain. -/
theorem positions {m : ℕ} {π L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R N : ℕ} (hC : IsChains m π L c R N)
    (D a : ℕ) (hD : a + 1 ≤ D) (ch : ℕ → ℕ) (hch : ∀ j ≤ a, ch j < m)
    (hlong : ∀ j ≤ a, 2 * D ≤ L (ch j)) :
    ∃ e : ℕ → ℕ, (∀ j ≤ a, 1 ≤ e j ∧ e j < L (ch j) ∧
      (c (ch j) (e j) + D ≤ c (ch j) (e j + 1) ∨ c (ch j) (e j + 1) + D ≤ c (ch j) (e j))) ∧
      ∀ j ≤ a, ∀ j' ≤ a, ch j = ch j' → e j = e j' → j = j' := by
  classical
  have hS : ∀ i, ∃ s : Finset ℕ, i < m → L i - D ≤ s.card ∧ ∀ h ∈ s, 1 ≤ h ∧ h < L i ∧
      (c i h + D ≤ c i (h + 1) ∨ c i (h + 1) + D ≤ c i h) := by
    intro i
    by_cases hi : i < m
    · obtain ⟨s, hs⟩ := eligible hC (by omega : 1 ≤ D) hi
      exact ⟨s, fun _ => hs⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose S hS using hS
  have hlen : ∀ j ≤ a, j < ((S (ch j)).sort (· ≤ ·)).length := by
    intro j hj
    rw [Finset.length_sort]
    have := (hS (ch j) (hch j hj)).1
    have := hlong j hj
    omega
  refine ⟨fun j => ((S (ch j)).sort (· ≤ ·)).getD j 0, fun j hj => ?_, fun j hj j' hj' hcc hee => ?_⟩
  · have hm : ((S (ch j)).sort (· ≤ ·)).getD j 0 ∈ S (ch j) := by
      rw [List.getD_eq_getElem _ _ (hlen j hj), ← Finset.mem_sort (· ≤ ·)]
      exact List.getElem_mem _
    exact (hS (ch j) (hch j hj)).2 _ hm
  · simp only at hee
    have h1 := hlen j hj
    rw [hcc] at hee h1
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (hlen j' hj')] at hee
    exact ((Finset.sort_nodup (· ≤ ·) (S (ch j'))).getElem_inj_iff).1 hee

theorem geomK (K : ℕ) : ∀ t, K * ∑ s ∈ Finset.range t, (K + 1) ^ s + 1 = (K + 1) ^ t
  | 0 => by simp
  | t + 1 => by
    rw [Finset.sum_range_succ, mul_add, add_right_comm, geomK K t, pow_succ]
    ring

/-- Preparation sizes `1000 X 401^j`, with an extra `ex < D` at `j = a`, satisfy `prepAll`. -/
theorem prep_sizes {X M0 D a ex : ℕ} (hX : M0 + D + 10 ≤ X) (j : ℕ) (hj : j ≤ a) :
    100 * (M0 + 4 * ∑ k ∈ Finset.range j, (1000 * X * 401 ^ k + if k = a then ex else 0) + 10) +
      200 * D ≤ 1000 * X * 401 ^ j + if j = a then ex else 0 := by
  rw [Finset.sum_congr rfl fun k hk => by
    rw [if_neg (by simp only [Finset.mem_range] at hk; omega), add_zero], ← Finset.mul_sum]
  have hg := geomK 400 j
  norm_num at hg
  generalize ∑ k ∈ Finset.range j, 401 ^ k = S at hg ⊢
  generalize (if j = a then ex else 0) = E
  have h1 : 1000 * X * (400 * S + 1) = 1000 * X * 401 ^ j := by rw [hg]
  generalize 401 ^ j = P at h1 ⊢
  nlinarith

theorem org_even (a : ℕ) (w : ℕ → ℕ) (hw : ∀ j, 2 ∣ w j) : ∀ j, (2 : ℤ) ∣ org a w j
  | 0 => ⟨(a : ℤ) * (a + 1) / 2, by
      have : (2 : ℤ) ∣ (a : ℤ) * (a + 1) := by
        rcases Int.even_or_odd (a : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [hr]
        · exact ⟨r * (r + r + 1), by ring⟩
        · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
      simp only [org]; omega⟩
  | j + 1 => by
    obtain ⟨u, hu⟩ := hw j
    obtain ⟨v, hv⟩ := org_even a w hw j
    refine ⟨v + str a j * u + ((a - (j + 1) : ℕ) : ℤ), ?_⟩
    simp only [org, str, hv, hu]
    push_cast
    ring

theorem org_shift (a : ℕ) (w w' : ℕ → ℕ) (h : ∀ j, 1 ≤ j → w j = w' j) :
    ∀ j, 1 ≤ j → org a w j = org a w' j + str a 0 * w 0 - str a 0 * w' 0
  | 0, h0 => absurd h0 (by omega)
  | j + 1, _ => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [org]; ring
    · rw [org, org, org_shift a w w' h j hj, h j hj]
      ring

/-- `P j = W - G_j - l_j w_j`: the band index beyond layer `j`. -/
def Pw (a : ℕ) (w : ℕ → ℕ) (j : ℕ) : ℤ := org a w a + w a - org a w j - str a j * w j

theorem Pw_self (a : ℕ) (w : ℕ → ℕ) : Pw a w a = 0 := by
  simp [Pw, str]

theorem org_sub (a : ℕ) (w : ℕ → ℕ) (j : ℕ) :
    org a w (j + 1) = org a w j + str a j * w j + str a (j + 1) - 1 := rfl

theorem Pw_succ (a : ℕ) (w : ℕ → ℕ) (j : ℕ) :
    Pw a w j = Pw a w (j + 1) + str a (j + 1) * (w (j + 1) + 1) - 1 := by
  simp only [Pw, org_sub]
  ring

/-- Geometric band widths: `200 P_j ≤ Y (K^(a-j) - 1)` for `K = 600 D + 1`. -/
theorem P_bound {a D Y : ℕ} (hD : 2 * a + 1 = D) (hY : 1 ≤ Y) (w : ℕ → ℕ)
    (hw : ∀ i, 1 ≤ i → i ≤ a → w i = 2 * (Y * (600 * D + 1) ^ (a - i))) :
    ∀ d j, j + d = a → 200 * Pw a w j ≤ (Y : ℤ) * (600 * D + 1) ^ d - Y
  | 0, j, hj => by
    rw [show j = a by omega, Pw_self]; simp
  | d + 1, j, hj => by
    have ih := P_bound hD hY w hw d (j + 1) (by omega)
    rw [Pw_succ]
    have hs : str a (j + 1) ≤ D := by unfold str; omega
    have hs0 : 0 ≤ str a (j + 1) := str_nonneg a (j + 1)
    have hwj := hw (j + 1) (by omega) (by omega)
    rw [show a - (j + 1) = d by omega] at hwj
    have hK : (1 : ℤ) ≤ (600 * D + 1 : ℕ) ^ d := by
      exact_mod_cast Nat.one_le_pow _ _ (by omega)
    have h1 : str a (j + 1) * ((w (j + 1) : ℤ) + 1) ≤ D * ((w (j + 1) : ℤ) + 1) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    rw [hwj] at h1
    rw [hwj]
    push_cast at h1 hK ⊢
    have h2 : (D : ℤ) ≤ D * (Y * (600 * D + 1) ^ d) :=
      le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hY) hK)
    rw [pow_succ]
    nlinarith [ih, h1, h2]

/-- `A` in `[.79 H, .81 H]` of any parity. -/
theorem chooseA {H : ℕ} (hH : 100 ≤ H) (z : ℤ) :
    ∃ A : ℤ, 79 * (H : ℤ) ≤ 100 * A ∧ 100 * A ≤ 81 * (H : ℤ) ∧ (A + z) % 2 = 0 := by
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℤ, A0 = (79 * H + 99) / 100 := ⟨_, rfl⟩
  by_cases h : (A0 + z) % 2 = 0
  · exact ⟨A0, by omega, by omega, h⟩
  · exact ⟨A0 + 1, by omega, by omega, by omega⟩

/-- The bands have total length `2W`, whatever the layer-zero cut. -/
theorem sum_bandLen (a : ℕ) (H : ℕ → ℕ) (hH : ∀ j ≤ a, 1100 ≤ H j) {s : ℕ → Bool} {c₀ : ℕ → ℕ}
    (h₀ : Cut (org a (fun j => 2 * H j) 0 + str a 0 * ((2 * H 0 : ℕ) : ℤ)) a s c₀
      (lat (org a (fun j => 2 * H j) 0) (str a 0) (2 * H 0))
      (latS (org a (fun j => 2 * H j) 0) (str a 0) (2 * H 0)))
    (W : ℕ) (hW : (W : ℤ) = org a (fun j => 2 * H j) a + ((2 * H a : ℕ) : ℤ)) :
    ∑ j ∈ Finset.range (a + 1), bandLen H c₀ j = 2 * W := by
  have hA : ∀ j, ∃ A : ℤ, j ≤ a → LocOK 0 1 (H j) 1 A := by
    intro j
    by_cases hj : j ≤ a
    · obtain ⟨A, h1, h2, h3⟩ := chooseA (H := H j) (by have := hH j hj; omega) 2
      have := hH j hj
      exact ⟨A, fun _ => ⟨le_rfl, one_pos, by push_cast; omega, le_rfl, by norm_num, h1, h2,
        by omega⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose A hA using hA
  obtain ⟨P, MP, XP, -, hMs, -, hc0, hci⟩ :=
    bandPaths a H h₀ (fun _ => 0) (fun _ => 1) (fun _ => 1) A (fun j hj => hA j hj)
  have hc := congrArg Multiset.card hMs
  rw [← hW] at hc
  simp only [Multiset.card_sum, Multiset.card_add, Multiset.card_singleton, card_bands,
    Finset.sum_const, Finset.card_range, smul_eq_mul] at hc
  rw [Finset.sum_range_succ', Finset.sum_congr rfl fun i hi => hci i (Finset.mem_range.1 hi),
    hc0] at hc
  rw [Finset.sum_range_succ']
  simp only [bandLen, cons0_zero, cons0_succ]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hc ⊢
  omega

theorem Pw_nonneg (a : ℕ) (w : ℕ → ℕ) : ∀ d j, j + d = a → 0 ≤ Pw a w j
  | 0, j, hj => by rw [show j = a by omega, Pw_self]
  | d + 1, j, hj => by
    have ih := Pw_nonneg a w d (j + 1) (by omega)
    rw [Pw_succ]
    have h1 : (1 : ℤ) ≤ str a (j + 1) := by unfold str; omega
    have h2 : (1 : ℤ) ≤ str a (j + 1) * ((w (j + 1) : ℤ) + 1) :=
      one_le_mul_of_one_le_of_one_le h1 (by omega)
    linarith

/-- Band half-widths: `H 0 = H0` and `H j = Y K^(a-j)` beyond. -/
def bandH (H0 Y K a : ℕ) : ℕ → ℕ := cons0 H0 (fun r => Y * K ^ (a - (r + 1)))

theorem str_zero {a D : ℕ} (hD : 2 * a + 1 = D) : str a 0 = D := by
  unfold str; push_cast [← hD]; simp

/-- Arithmetic core of the width choice, over plain integers. -/
theorem widths_arith {a D T N Mb Y : ℕ} {Q P : ℤ} (hD : 2 * a + 1 = D) (ha : 1 ≤ a)
    (hY : 1100 ≤ Y) (hTY : Y ≤ T) (hMb : Mb ≤ T) (h4 : (4 : ℤ) ∣ (N : ℤ) - Mb)
    (hN : 5 * D ^ 2 * T ≤ N) (hPQ : Q = P + (a : ℤ) * (a + 1)) (hP0 : 0 ≤ P)
    (hPb : 200 * P ≤ T) (hQe : (2 : ℤ) ∣ Q) :
    ∃ ex H0 W : ℕ, ex < D ∧ D * T + 2 ≤ H0 ∧ 4 * D * H0 ≤ N ∧ 2 * W + Mb + 4 * ex = N ∧
      (W : ℤ) = Q + D * (2 * (H0 : ℤ)) := by
  obtain ⟨V2, hV2⟩ : ∃ V2 : ℤ, 2 * V2 = (N : ℤ) - Mb := by
    obtain ⟨q, hq⟩ := h4; exact ⟨2 * q, by rw [hq]; ring⟩
  have hV2e : (2 : ℤ) ∣ V2 := by
    obtain ⟨q, hq⟩ := h4; exact ⟨q, by linarith⟩
  obtain ⟨Zh, hZh⟩ : ∃ Zh : ℤ, 2 * Zh = V2 - Q := by
    obtain ⟨q1, hq1⟩ := hV2e; obtain ⟨q2, hq2⟩ := hQe; exact ⟨q1 - q2, by rw [hq1, hq2]; ring⟩
  have hD3 : (3 : ℤ) ≤ D := by omega
  have hT0 : (0 : ℤ) ≤ T := by positivity
  have hT1100 : (1100 : ℤ) ≤ T := by exact_mod_cast le_trans hY hTY
  have hD9 : (9 : ℤ) ≤ (D : ℤ) ^ 2 := by nlinarith
  have hDT1 : 9 * (T : ℤ) ≤ (D : ℤ) ^ 2 * T := by nlinarith
  have hDT2 : 1100 * (D : ℤ) ^ 2 ≤ (D : ℤ) ^ 2 * T := by nlinarith
  have hD2 : 3 * (D : ℤ) ≤ (D : ℤ) ^ 2 := by nlinarith
  have haa : 4 * ((a : ℤ) * (a + 1)) ≤ (D : ℤ) ^ 2 := by
    have : (D : ℤ) = 2 * a + 1 := by exact_mod_cast hD.symm
    rw [this]; nlinarith
  have hNz : 5 * (D : ℤ) ^ 2 * T ≤ N := by exact_mod_cast hN
  have hMbz : (Mb : ℤ) ≤ T := by exact_mod_cast hMb
  have hZbig : (D : ℤ) ^ 2 * T + 3 * D ≤ Zh := by linarith
  have hDpos : (0 : ℤ) < D := by omega
  obtain ⟨q, r, hqr, hr0, hrD⟩ : ∃ q r : ℤ, Zh = D * q + r ∧ 0 ≤ r ∧ r < D :=
    ⟨Zh / D, Zh % D, (Int.ediv_add_emod _ _).symm, Int.emod_nonneg _ (by omega),
      Int.emod_lt_of_pos _ hDpos⟩
  have hqbig : (D : ℤ) * T + 2 ≤ q := by
    have h1 : (D : ℤ) * (D * T + 2) < D * (q + 1) := by linarith
    have := lt_of_mul_lt_mul_left h1 hDpos.le
    omega
  have hq0 : 0 ≤ q := by
    have : (0 : ℤ) ≤ D * T := by positivity
    linarith
  have hQ0 : 0 ≤ Q := by
    have : (0 : ℤ) ≤ (a : ℤ) * (a + 1) := by positivity
    linarith
  have hMb0 : (0 : ℤ) ≤ Mb := by positivity
  have hDq : (0 : ℤ) ≤ D * q := mul_nonneg hDpos.le hq0
  have hVr : 0 ≤ V2 - 2 * r := by linarith
  have hq' : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq0
  have hr' : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  refine ⟨r.toNat, q.toNat, (V2 - 2 * r).toNat, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show ((r.toNat : ℕ) : ℤ) < D by rw [hr']; exact hrD)
  · exact_mod_cast (show ((D * T + 2 : ℕ) : ℤ) ≤ ((q.toNat : ℕ) : ℤ) by
      push_cast; rw [hq']; exact hqbig)
  · exact_mod_cast (show ((4 * D * q.toNat : ℕ) : ℤ) ≤ N by
      push_cast; rw [hq']; linarith)
  · exact_mod_cast (show ((2 * (V2 - 2 * r).toNat + Mb + 4 * r.toNat : ℕ) : ℤ) = N by
      push_cast; rw [Int.toNat_of_nonneg hVr, hr']; linarith)
  · rw [Int.toNat_of_nonneg hVr, hq']; linarith

/-- **Widths.** Layer zero gets `H0 ≥ D T + 2` and the extra `ex < D` makes `W` exact. -/
theorem widths {a D Y N Mb : ℕ} (hD : 2 * a + 1 = D) (ha : 1 ≤ a) (hY : 1100 ≤ Y)
    (hMb : Mb ≤ Y * (600 * D + 1) ^ a) (h4 : (4 : ℤ) ∣ (N : ℤ) - Mb)
    (hN : 5 * D ^ 2 * (Y * (600 * D + 1) ^ a) ≤ N) :
    ∃ ex H0 W : ℕ, ex < D ∧ D * (Y * (600 * D + 1) ^ a) + 2 ≤ H0 ∧ 4 * D * H0 ≤ N ∧
      2 * W + Mb + 4 * ex = N ∧
      (W : ℤ) = org a (fun j => 2 * bandH H0 Y (600 * D + 1) a j) a +
        ((2 * bandH H0 Y (600 * D + 1) a a : ℕ) : ℤ) := by
  obtain ⟨T, hT⟩ : ∃ T, T = Y * (600 * D + 1) ^ a := ⟨_, rfl⟩
  rw [← hT] at hMb hN ⊢
  have hK1 : 1 ≤ (600 * D + 1) ^ a := Nat.one_le_pow _ _ (by omega)
  have hTY : Y ≤ T := by rw [hT]; exact Nat.le_mul_of_pos_right _ hK1
  have hTz : (T : ℤ) = Y * (600 * D + 1) ^ a := by rw [hT]; push_cast; ring
  have hw : ∀ i, 1 ≤ i → i ≤ a → (fun j => 2 * bandH 0 Y (600 * D + 1) a j) i =
      2 * (Y * (600 * D + 1) ^ (a - i)) := by
    intro i hi _
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
    rfl
  have hPQ : org a (fun j => 2 * bandH 0 Y (600 * D + 1) a j) a +
      ((2 * bandH 0 Y (600 * D + 1) a a : ℕ) : ℤ) =
      Pw a (fun j => 2 * bandH 0 Y (600 * D + 1) a j) 0 + (a : ℤ) * (a + 1) := by
    rw [Pw]; simp only [bandH, cons0_zero, mul_zero, Nat.cast_zero]; simp [org]
  have hPb := P_bound hD (by omega : 1 ≤ Y) _ hw a 0 (by omega)
  rw [← hTz] at hPb
  have hP0 := Pw_nonneg a (fun j => 2 * bandH 0 Y (600 * D + 1) a j) a 0 (by omega)
  have hQe : (2 : ℤ) ∣ org a (fun j => 2 * bandH 0 Y (600 * D + 1) a j) a +
      ((2 * bandH 0 Y (600 * D + 1) a a : ℕ) : ℤ) :=
    dvd_add (org_even a _ (fun j => ⟨_, rfl⟩) a)
      ⟨bandH 0 Y (600 * D + 1) a a, by push_cast; ring⟩
  generalize Pw a (fun j => 2 * bandH 0 Y (600 * D + 1) a j) 0 = P at hPb hP0 hPQ
  have hY0 : (0 : ℤ) ≤ Y := by positivity
  have hPbT : 200 * P ≤ T := by linarith only [hPb, hY0]
  obtain ⟨ex, H0, W, h1, h2, h3, h5, h6⟩ :=
    widths_arith hD ha hY hTY hMb h4 hN hPQ hP0 hPbT hQe
  refine ⟨ex, H0, W, h1, h2, h3, h5, ?_⟩
  have hsh := org_shift a (fun j => 2 * bandH H0 Y (600 * D + 1) a j)
    (fun j => 2 * bandH 0 Y (600 * D + 1) a j)
    (fun j hj => by obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩; rfl) a ha
  have hba : bandH H0 Y (600 * D + 1) a a = bandH 0 Y (600 * D + 1) a a := by
    obtain ⟨r', hr'⟩ : ∃ r', a = r' + 1 := ⟨a - 1, by omega⟩
    rw [hr']; rfl
  have h00 : bandH H0 Y (600 * D + 1) a 0 = H0 := rfl
  have h00' : bandH 0 Y (600 * D + 1) a 0 = 0 := rfl
  simp only [h00, h00', str_zero hD] at hsh
  rw [hsh, hba, h6]
  push_cast
  ring

end LargeTrees.BoundedSkeleton
