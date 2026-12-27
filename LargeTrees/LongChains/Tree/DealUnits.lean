import LargeTrees.LongChains.Tree.UnitsIntoRows

/-!
# Units dealt evenly into rows (Classes 3 and 4)

`deal_units`: the counting half of the rows of both classes, without the tree. Only the lengths `len`, the pieces `pc` and the excluded units matter.
`Tc` is the class of units that may be tilted; every row side gets `V 3` of them.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Units dealt into `K_tot` classes, `K_rows` of which become rows. -/
structure Dealt {X P : Type} [Fintype X] (len : X → ℕ) (pc : X → P) (X_excl : Finset X) (Tc : X → Prop) (T_u u v₀ H W b' K_bun : ℕ) (ε₃ β : ℝ) where
  K_tot : ℕ
  K_gr : ℕ
  K_rows : ℕ
  V : Fin 4 → ℕ
  base_all : X → Option (Fin K_tot)
  hf : X → Bool
  base : X → Option (Fin K_rows)
  split : K_rows = K_tot - K_gr ∧ K_gr ≤ K_tot
  gr_hi : (K_gr : ℝ) ≤ β / 50 * K_tot
  gr_ge : 1 ≤ K_gr
  excl : ∀ x ∈ X_excl, base_all x = none
  eq : ∀ x ∉ X_excl, ∀ y ∉ X_excl, pc x = pc y → base_all x = base_all y ∧ hf x = hf y
  base_def : ∀ x, base x = match base_all x with
    | some c => if h : c.1 < K_rows then some ⟨c.1, h⟩ else none
    | none => none
  sum : ∀ (j : Fin 4) (c : Fin K_tot) (β' : Bool),
    ∑ x ∈ univ.filter (fun x => base_all x = some c ∧ hf x = β'),
      (match j with
       | 0 => if T_u * (2 * W + 1) ≤ len x then 1 else 0
       | 1 => if len x = 1 then 1 else 0
       | 2 => if ¬ (T_u * (2 * W + 1) ≤ len x) ∧ len x ≠ 1 then 1 else 0
       | 3 => if Tc x then 1 else 0) = V j
  v_lt : V 0 < v₀
  v_ge : 240000 ≤ V 0
  rows_ge : 1 ≤ K_rows
  rows_le : (K_rows : ℝ) ≤ (u : ℝ) * b'
  tot_hi : (K_tot : ℝ) ≤ 2 * (H : ℝ) / v₀
  sh_fit : V 1 + 2 * V 2 ≤ V 0
  gl_fit : (univ.filter fun x : X => ¬ (T_u * (2 * W + 1) ≤ len x) ∧ base x = none).card ≤
    (univ.filter fun x : X => T_u * (2 * W + 1) ≤ len x ∧ base x = none).card - 1
  Aty_fit : (univ.filter fun x : X => T_u * (2 * W + 1) ≤ len x ∧ base x = none).card ≤ 2 * V 0 * K_rows
  Kbun_fit : K_bun + 1 ≤ (univ.filter fun x : X => T_u * (2 * W + 1) ≤ len x ∧ base x = none).card
  V3_ge : (ε₃ / 40) * (H : ℝ) / K_tot ≤ V 3
  nonrow_lg : ((univ.filter fun x : X => T_u * (2 * W + 1) ≤ len x ∧ base x = none).card : ℝ) * (3 * T_u + 7) ≤ 0.09 * β * H
  nonrow_sh : ((univ.filter fun x : X => ¬ (T_u * (2 * W + 1) ≤ len x) ∧ base x = none).card : ℝ) ≤ 0.0002 * β * H
  row_lg : (H : ℝ) / (4 * T_u) ≤ (2 * V 0 * K_rows : ℕ)

set_option maxHeartbeats 4000000 in
/-- **Dealing.** -/
theorem deal_units {X P : Type} [Fintype X] [Fintype P] (len : X → ℕ) (pc : X → P) (X_excl : Finset X) (Tc : X → Prop) {T_u u v₀ H W b' K_bun M_cut : ℕ} {ε₃ β : ℝ}
    (hTu : 1000 ≤ T_u) (hW1 : 1 ≤ W) (hu : 0 < u) (hβ : 0 < β) (hβ1 : β ≤ 1) (hH10 : 10 ≤ H) (hv0_1 : 1000000 ≤ v₀)
    (hQ5_H : 10^10 * (T_u : ℝ) * v₀ ≤ 2 * H * β) (hH_b : H ≤ 26 * u * b')
    (h_len_cls : ∀ x, len x = 1 ∨ (∃ d, 12 ≤ d ∧ 64 * d ≤ W ∧ d % 8 = 4 ∧ len x = 2 * (2 * d + 1)) ∨
      (T_u * (2 * W + 1) ≤ len x ∧ len x ≤ 3 * (T_u * (2 * W + 1))))
    (h_nonlg_le : ((univ.filter fun x : X => len x < T_u * (2 * W + 1)).card : ℝ) ≤ (10 / 10^6 : ℝ) * H / T_u)
    (htot_lo : H * (2 * W + 1) ≤ ∑ x, len x) (htot_hi : ∑ x, len x ≤ (H + 1) * (2 * W + 1))
    (hpc : ∀ p, (univ.filter fun x : X => x ∉ X_excl ∧ pc x = p).card ≤ M_cut)
    (hXexcl_Tu : (X_excl.card : ℝ) ≤ 0.00002 * β * H / T_u)
    (hM_le : (M_cut * (M_cut + 1)^4 : ℝ) ≤ 0.1 * v₀) (hM_beta_v0 : (M_cut * 2 * (M_cut + 1)^4 : ℝ) ≤ β * v₀ / (10^10 * T_u))
    (hM_s : (M_cut * (M_cut + 1)^4 : ℝ) ≤ ε₃ * v₀ / 10^4)
    (x₀ : X) (hx₀_len : T_u * (2 * W + 1) ≤ len x₀) (hx₀_ex : x₀ ∈ X_excl)
    (hKbun : (K_bun : ℝ) ≤ (β / 800 : ℝ) * H / T_u)
    (htot3 : (ε₃ / 10 : ℝ) * H ≤ (univ.filter Tc).card) (hXe : (X_excl.card : ℝ) ≤ 0.01 * ε₃ * H) (hε0 : 0 ≤ ε₃) :
    Nonempty (Dealt len pc X_excl Tc T_u u v₀ H W b' K_bun ε₃ β) := by
  have hHR_pos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hTu_pos : (0 : ℝ) < T_u := by exact_mod_cast (show 0 < T_u by omega)
  have hD_pos : (0 : ℝ) < 2 * W + 1 := by positivity
  let lg : X → Prop := fun x => T_u * (2 * W + 1) ≤ len x
  let fstat : Fin 4 → X → ℕ := fun j x => match j with
    | 0 => if lg x then 1 else 0
    | 1 => if len x = 1 then 1 else 0
    | 2 => if ¬ lg x ∧ len x ≠ 1 then 1 else 0
    | 3 => if Tc x then 1 else 0
  have hfstat_le : ∀ j x, fstat j x ≤ 1 := fun j x => by fin_cases j <;> simp only [fstat] <;> split_ifs <;> omega
  let total_long : ℕ := (univ.filter lg).card
  let K_tot : ℕ := total_long / (2 * v₀) + 1
  have hKtot_pos : 0 < K_tot := Nat.succ_pos _
  have hKtot_posR : (0 : ℝ) < K_tot := by exact_mod_cast hKtot_pos
  have hv0_posR : (0 : ℝ) < v₀ := by exact_mod_cast (show 0 < v₀ by omega)
  have hTu1 : (1 : ℝ) ≤ T_u := by exact_mod_cast (show 1 ≤ T_u by omega)
  have hTu1000 : (1000 : ℝ) ≤ T_u := by exact_mod_cast (show 1000 ≤ T_u by omega)
  have hv0_tiny_H : (2 * v₀ : ℝ) ≤ 0.01 * ((H : ℝ) / (4 * T_u)) := by
    have h1 : 10^10 * (T_u : ℝ) * v₀ ≤ 2 * H := by
      have := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 2 * H) hβ1
      linarith only [hQ5_H, this]
    rw [show 0.01 * ((H : ℝ) / (4 * T_u)) = H / (400 * T_u) by ring, le_div_iff₀ (by positivity)]
    have hnn : (0 : ℝ) ≤ T_u * v₀ := by positivity
    linarith only [h1, hnn]
  obtain ⟨base_all, hf, V, hbase_excl, hbase_eq, hV_sum, hV_bd⟩ :=
    deal_rows pc X_excl (fun p => by convert hpc p)
      fstat hfstat_le hKtot_pos
  -- Tight lower bound on `total_long ≥ 0.999 * H / (3 * T_u) ≥ H / (4 * T_u)`
  have htot_tight : 0.999 * (H : ℝ) / (3 * T_u) ≤ total_long := by
    have htotR : (H : ℝ) * (2 * W + 1) ≤ ∑ x : X, (len x : ℝ) := by
      exact_mod_cast htot_lo
    have hsh_sum : ∑ x ∈ univ.filter (fun x : X => ¬ lg x), (len x : ℝ) ≤
        ((univ.filter fun x : X => len x < T_u * (2 * W + 1)).card : ℝ) * (2 * W + 1) := by
      have hsub : univ.filter (fun x : X => ¬ lg x) = univ.filter (fun x : X => len x < T_u * (2 * W + 1)) := by
        ext x; simp [lg, not_le]
      rw [hsub]
      calc _ ≤ ∑ _x ∈ univ.filter (fun x : X => len x < T_u * (2 * W + 1)), (2 * W + 1 : ℝ) :=
            sum_le_sum fun x hx => by
              rcases h_len_cls x with h | ⟨d, _, hd, _, h⟩ | ⟨h, _⟩
              · have h1 : len x ≤ 2 * W + 1 := by omega
                exact_mod_cast h1
              · have h1 : len x ≤ 2 * W + 1 := by omega
                exact_mod_cast h1
              · exact absurd h (not_le.2 (mem_filter.1 hx).2)
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have hlg_sum : ∑ x ∈ univ.filter lg, (len x : ℝ) ≤ (total_long : ℝ) * (3 * T_u * (2 * W + 1)) := by
      calc _ ≤ ∑ _x ∈ univ.filter lg, (3 * T_u * (2 * W + 1) : ℝ) :=
            sum_le_sum fun x hx => by
              rcases h_len_cls x with h | ⟨d, _, hd, _, h⟩ | ⟨_, h⟩
              · exfalso
                have hlg : T_u * (2 * W + 1) ≤ len x := (mem_filter.1 hx).2
                rw [h] at hlg
                have hge : 2 ≤ T_u * (2 * W + 1) :=
                  calc 2 ≤ 2 * W + 1 := by omega
                    _ = 1 * (2 * W + 1) := by ring
                    _ ≤ T_u * (2 * W + 1) := Nat.mul_le_mul_right _ (by omega)
                omega
              · exfalso
                have hlg : T_u * (2 * W + 1) ≤ len x := (mem_filter.1 hx).2
                rw [h] at hlg
                have h1 : 2 * (2 * d + 1) < 2 * W + 1 := by omega
                have h2 : 2 * W + 1 ≤ T_u * (2 * W + 1) := Nat.le_mul_of_pos_left _ (by omega)
                omega
              · have hR : (len x : ℝ) ≤ 3 * ((T_u : ℝ) * (2 * W + 1)) := by exact_mod_cast h
                linarith only [hR]
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have hsplit : ∑ x ∈ univ.filter lg, (len x : ℝ) +
        ∑ x ∈ univ.filter (fun x : X => ¬ lg x), (len x : ℝ) = ∑ x : X, (len x : ℝ) :=
      sum_filter_add_sum_filter_not univ lg _
    have hsh_bd : ((univ.filter fun x : X => len x < T_u * (2 * W + 1)).card : ℝ) ≤ 0.001 * H := by
      have h1 : (10 / 10^6 : ℝ) * H / T_u ≤ (10 / 10^6 : ℝ) * H := div_le_self (by positivity) hTu1
      linarith only [h_nonlg_le, h1, hHR_pos]
    have hmul_sh : ∑ x ∈ univ.filter (fun x : X => ¬ lg x), (len x : ℝ) ≤ 0.001 * H * (2 * W + 1) :=
      hsh_sum.trans (mul_le_mul_of_nonneg_right hsh_bd hD_pos.le)
    have hlg_ge : 0.999 * H * (2 * W + 1) ≤ (total_long : ℝ) * (3 * T_u) * (2 * W + 1) := by
      linarith only [htotR, hsplit, hmul_sh, hlg_sum]
    have hlg_ge' : 0.999 * H ≤ (total_long : ℝ) * (3 * T_u) := le_of_mul_le_mul_right hlg_ge hD_pos
    exact (div_le_iff₀ (by positivity)).2 hlg_ge'
  have h_tot_long_ge : (H : ℝ) / (4 * T_u) ≤ total_long := by
    have h1 : (H : ℝ) / (4 * T_u) = 0.25 * (H / T_u) := by ring
    have h2 : 0.999 * (H : ℝ) / (3 * T_u) = 0.333 * (H / T_u) := by ring
    have h3 : 0.25 * ((H : ℝ) / T_u) ≤ 0.333 * ((H : ℝ) / T_u) :=
      mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hHR_pos.le hTu_pos.le)
    linarith only [h1, h2, h3, htot_tight]
  have htl_tight : (total_long : ℝ) ≤ 1.1 * H / T_u := by
    have s1 : total_long * (T_u * (2 * W + 1)) ≤ ∑ x : X, len x := by
      calc _ = ∑ _x ∈ univ.filter lg, (T_u * (2 * W + 1)) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ univ.filter lg, len x := sum_le_sum fun x hx => (mem_filter.1 hx).2
        _ ≤ ∑ x : X, len x := sum_le_sum_of_subset (subset_univ _)
    have s2 : (∑ x : X, (len x : ℤ)) ≤ (H + 1) * (2 * W + 1) := by exact_mod_cast htot_hi
    have hZ : (total_long * (T_u * (2 * W + 1)) : ℤ) ≤ (H + 1) * (2 * W + 1) :=
      calc (total_long * (T_u * (2 * W + 1)) : ℤ)
          ≤ ((∑ x : X, len x : ℕ) : ℤ) := by exact_mod_cast s1
        _ = ∑ x : X, (len x : ℤ) := by push_cast; rfl
        _ ≤ _ := s2
    have hR : (total_long : ℝ) * T_u * (2 * W + 1) ≤ (H + 1 : ℝ) * (2 * W + 1) := by
      have hR' : (total_long : ℝ) * (T_u * (2 * W + 1)) ≤ (H + 1 : ℝ) * (2 * W + 1) := by exact_mod_cast hZ
      linarith only [hR']
    have htl1 : (total_long : ℝ) * T_u ≤ H + 1 := le_of_mul_le_mul_right hR hD_pos
    have hH10 : (10 : ℝ) ≤ H := by exact_mod_cast (show 10 ≤ H by omega)
    exact (le_div_iff₀ hTu_pos).2 (by linarith only [htl1, hH10])
  have htl_lt : total_long < 2 * K_tot * v₀ := by
    have h1 := Nat.div_add_mod total_long (2 * v₀)
    have h2 := Nat.mod_lt total_long (show 0 < 2 * v₀ by omega)
    calc total_long = 2 * v₀ * (total_long / (2 * v₀)) + total_long % (2 * v₀) := h1.symm
      _ < 2 * v₀ * (total_long / (2 * v₀)) + 2 * v₀ := Nat.add_lt_add_left h2 _
      _ = 2 * K_tot * v₀ := by dsimp only [K_tot]; ring
  have h2Kv0_ge : (H : ℝ) / (4 * T_u) ≤ 2 * K_tot * v₀ :=
    h_tot_long_ge.trans (by exact_mod_cast htl_lt.le)
  have hKtot_v0_ge : (H : ℝ) / (8 * T_u) ≤ K_tot * v₀ := by
    have h1 : (H : ℝ) / (8 * T_u) = ((H : ℝ) / (4 * T_u)) / 2 := by ring
    linarith only [h1, h2Kv0_ge]
  have hv0_tiny : (2 * v₀ : ℝ) ≤ 0.01 * total_long := by
    linarith only [hv0_tiny_H, h_tot_long_ge]
  have h2Kv0_le : 2 * (K_tot : ℝ) * v₀ ≤ 1.01 * total_long := by
    have h1 : 2 * K_tot * v₀ ≤ total_long + 2 * v₀ := by
      have hd := Nat.div_mul_le_self total_long (2 * v₀)
      calc 2 * K_tot * v₀ = (total_long / (2 * v₀)) * (2 * v₀) + 2 * v₀ := by dsimp only [K_tot]; ring
        _ ≤ total_long + 2 * v₀ := Nat.add_le_add_right hd _
    have h1R : 2 * (K_tot : ℝ) * v₀ ≤ total_long + 2 * v₀ := by exact_mod_cast h1
    linarith only [h1R, hv0_tiny]
  have hKtot_v0_le_tl : (K_tot : ℝ) * v₀ ≤ total_long := by
    have htl4 : 4 * v₀ ≤ total_long := by
      have hR : (4 * v₀ : ℝ) ≤ total_long := by linarith only [hv0_tiny]
      exact_mod_cast hR
    have h3 : 2 ≤ total_long / (2 * v₀) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have h2 := Nat.div_mul_le_self total_long (2 * v₀)
    have hnat : K_tot * v₀ ≤ total_long := by
      calc K_tot * v₀ = (total_long / (2 * v₀) + 1) * v₀ := rfl
        _ ≤ (total_long / (2 * v₀) + total_long / (2 * v₀)) * v₀ :=
            Nat.mul_le_mul_right v₀ (Nat.add_le_add_left (by omega) _)
        _ = (total_long / (2 * v₀)) * (2 * v₀) := by ring
        _ ≤ total_long := h2
    exact_mod_cast hnat
  -- Bounds on `K_tot`, `K_gr`, `K_rows`, `v`
  have hKtot_hi : (K_tot : ℝ) ≤ 2 * (H : ℝ) / v₀ := by
    have h4 : (total_long : ℝ) ≤ 2 * H :=
      htl_tight.trans ((div_le_self (by positivity) hTu1).trans (by linarith only [hHR_pos]))
    have h5 : (K_tot : ℝ) ≤ (total_long : ℝ) / (2 * v₀) + 1 := by
      dsimp only [K_tot]; push_cast
      have hdiv : ((total_long / (2 * v₀) : ℕ) : ℝ) ≤ (total_long : ℝ) / (2 * v₀) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self total_long (2 * v₀)
      linarith only [hdiv]
    have h6 : (total_long : ℝ) / (2 * v₀) ≤ H / v₀ := by
      have hdiv := div_le_div_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 2 * v₀)
      have heq : 2 * (H : ℝ) / (2 * v₀) = H / v₀ := mul_div_mul_left (H : ℝ) (v₀ : ℝ) two_ne_zero
      exact hdiv.trans_eq heq
    have h7 : (1 : ℝ) ≤ H / v₀ := by
      rw [one_le_div hv0_posR]
      have h1 : (H : ℝ) / (4 * T_u) ≤ H := div_le_self hHR_pos.le (by linarith only [hTu1])
      linarith only [hv0_tiny_H, h1, hv0_posR]
    have h2H : 2 * (H : ℝ) / v₀ = H / v₀ + H / v₀ := by ring
    linarith only [h5, h6, h7, h2H]
  have hKtot_v0_hi : (K_tot : ℝ) * v₀ ≤ 2 * H := (le_div_iff₀ hv0_posR).1 hKtot_hi
  have hKtot_ge : (1000 : ℝ) / β ≤ K_tot := by
    have h1 : (total_long : ℝ) / (2 * v₀) < K_tot := by
      rw [div_lt_iff₀ (by positivity)]
      exact_mod_cast (show total_long < K_tot * (2 * v₀) by linarith only [htl_lt])
    have h2 : (1000 : ℝ) / β ≤ (H : ℝ) / (8 * T_u * v₀) := by
      rw [div_le_div_iff₀ hβ (by positivity)]
      have hnn : (0 : ℝ) ≤ T_u * v₀ := by positivity
      linarith only [hQ5_H, hnn]
    have h3 : (H : ℝ) / (8 * T_u * v₀) ≤ (total_long : ℝ) / (2 * v₀) := by
      rw [show (H : ℝ) / (8 * T_u * v₀) = ((H : ℝ) / (4 * T_u)) / (2 * v₀) by ring]
      exact div_le_div_of_nonneg_right h_tot_long_ge (by positivity)
    linarith only [h1, h2, h3]
  let K_gr : ℕ := ⌊β / 50 * K_tot⌋₊
  let K_rows : ℕ := K_tot - K_gr
  have hKgr_hi : (K_gr : ℝ) ≤ β / 50 * K_tot := Nat.floor_le (by positivity)
  have hKgr_lo : β / 100 * K_tot ≤ K_gr := by
    have h1 := (Nat.lt_floor_add_one (β / 50 * K_tot)).le
    have h2 : (2 : ℝ) ≤ β / 50 * K_tot := by
      have := (div_le_iff₀ hβ).1 hKtot_ge
      linarith only [this]
    linarith only [h1, h2]
  have hKgr_ge1 : 1 ≤ K_gr := by
    have h1 : (1 : ℝ) ≤ K_gr := by
      have := (div_le_iff₀ hβ).1 hKtot_ge
      linarith only [this, hKgr_lo]
    exact_mod_cast h1
  have hKgr_le : K_gr ≤ K_tot := by
    have h1 : β / 50 * (K_tot : ℝ) ≤ 1 * K_tot :=
      mul_le_mul_of_nonneg_right (by linarith only [hβ1]) hKtot_posR.le
    have h2 : (K_gr : ℝ) ≤ K_tot := by linarith only [hKgr_hi, h1]
    exact_mod_cast h2
  have hKrows_ge1 : 1 ≤ K_rows := by
    have h1 : β / 50 * (K_tot : ℝ) ≤ 0.02 * K_tot :=
      mul_le_mul_of_nonneg_right (by linarith only [hβ1]) hKtot_posR.le
    have h2 : (1000 : ℝ) ≤ K_tot := by
      have h2' := (div_le_iff₀ hβ).1 hKtot_ge
      have h2'' := mul_le_of_le_one_left hKtot_posR.le hβ1
      linarith only [h2', h2'']
    have h3 : (1 : ℝ) ≤ (K_rows : ℝ) := by
      dsimp only [K_rows]; rw [Nat.cast_sub hKgr_le]; linarith only [hKgr_hi, h1, h2]
    exact_mod_cast h3
  have hKrows_le : (K_rows : ℝ) ≤ (u : ℝ) * b' := by
    have h1 : (K_rows : ℝ) ≤ K_tot := by exact_mod_cast (Nat.sub_le K_tot K_gr)
    have h2 : (H : ℝ) ≤ 26 * u * b' := by exact_mod_cast hH_b
    have h3 : (1000000 : ℝ) ≤ v₀ := by exact_mod_cast hv0_1
    have h4 : (K_tot : ℝ) ≤ 2 * (26 * u * b') / 1000000 :=
      hKtot_hi.trans (div_le_div₀ (by positivity) (by linarith only [h2]) (by norm_num) h3)
    have hnn : (0 : ℝ) ≤ (u : ℝ) * b' := by positivity
    linarith only [h1, h4, hnn]
  let base : X → Option (Fin K_rows) := fun x => match base_all x with
    | some c => if h : c.1 < K_rows then some ⟨c.1, h⟩ else none
    | none => none
  let v : ℕ := V 0
  have hsum_all : 2 * K_tot * v ≤ total_long := by
    calc 2 * K_tot * v
        = ∑ z : Fin K_tot × Bool, V 0 := by
            rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]; ring
      _ = ∑ z : Fin K_tot × Bool, ∑ x ∈ univ.filter (fun x => base_all x = some z.1 ∧ hf x = z.2), fstat 0 x :=
            sum_congr rfl fun z _ => (hV_sum 0 z.1 z.2).symm
      _ = ∑ x ∈ univ.biUnion (fun z : Fin K_tot × Bool => univ.filter fun x => base_all x = some z.1 ∧ hf x = z.2), fstat 0 x := by
            rw [sum_biUnion]
            intro z _ z' _ hne
            refine disjoint_left.2 fun x hx hx' => hne ?_
            have h1 := (mem_filter.1 hx).2; have h2 := (mem_filter.1 hx').2
            exact Prod.ext (Option.some.inj (h1.1.symm.trans h2.1)) (h1.2.symm.trans h2.2)
      _ ≤ ∑ x : X, fstat 0 x := sum_le_sum_of_subset (subset_univ _)
      _ = total_long := by
          rw [show (∑ x : X, fstat 0 x) = ∑ x : X, if lg x then 1 else 0 from rfl, sum_boole, Nat.cast_id]
  have hv_lt : v < v₀ := Nat.lt_of_mul_lt_mul_left (hsum_all.trans_lt htl_lt)
  have h2Ktot_tight : 0.889 * (total_long : ℝ) ≤ 2 * K_tot * v := by
    have hbd0 := (hV_bd 0).1
    have hsum_in : total_long ≤ ∑ x ∈ univ.filter (fun x : X => x ∉ X_excl), fstat 0 x + X_excl.card := by
      have hsplit := sum_filter_add_sum_filter_not univ (fun x : X => x ∉ X_excl) (fstat 0)
      have htot_eq : ∑ x : X, fstat 0 x = total_long := by
        rw [show (∑ x : X, fstat 0 x) = ∑ x : X, if lg x then 1 else 0 from rfl, sum_boole, Nat.cast_id]
      have hle_ex : ∑ x ∈ univ.filter (fun x : X => ¬ x ∉ X_excl), fstat 0 x ≤ X_excl.card := by
        calc _ ≤ ∑ _x ∈ univ.filter (fun x : X => x ∈ X_excl), 1 := by
              convert sum_le_sum fun x _ => hfstat_le 0 x using 2; ext x; simp
          _ = X_excl.card := by rw [sum_const, smul_eq_mul, mul_one]; congr 1; ext x; simp
      omega
    have hM1 : M_cut * 1 * (M_cut * 1 + 1)^4 = M_cut * (M_cut + 1)^4 := by ring
    have hlong_subR : (total_long : ℝ) ≤ 2 * (K_tot : ℝ) * v + 2 * (K_tot : ℝ) * (M_cut * (M_cut + 1)^4) + X_excl.card := by
      have hnat : total_long ≤ 2 * K_tot * (V 0 + M_cut * (M_cut + 1)^4) + X_excl.card := by
        linarith only [hsum_in, hbd0, hM1]
      have hR : (total_long : ℝ) ≤ 2 * (K_tot : ℝ) * (v + M_cut * (M_cut + 1)^4) + X_excl.card := by exact_mod_cast hnat
      push_cast at hR
      rw [mul_add] at hR
      exact hR
    have hMterm : 2 * (K_tot : ℝ) * (M_cut * (M_cut + 1)^4 : ℝ) ≤ 0.101 * total_long := by
      calc 2 * (K_tot : ℝ) * (M_cut * (M_cut + 1)^4 : ℝ)
          ≤ 2 * (K_tot : ℝ) * (0.1 * v₀) := mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = 0.1 * (2 * (K_tot : ℝ) * v₀) := by ring
        _ ≤ 0.1 * (1.01 * total_long) := mul_le_mul_of_nonneg_left h2Kv0_le (by norm_num)
        _ = 0.101 * total_long := by ring
    have hXex_tl : (X_excl.card : ℝ) ≤ 0.01 * total_long := by
      have h1 : 0.00002 * β * (H : ℝ) / T_u ≤ 0.0025 * (H : ℝ) / T_u := by
        have hb2 : 0.00002 * β ≤ 0.0025 := by linarith only [hβ1]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 hHR_pos.le) hTu_pos.le
      have h2 : 0.0025 * (H : ℝ) / T_u = 0.01 * ((H : ℝ) / (4 * T_u)) := by ring
      linarith only [hXexcl_Tu, h1, h2, h_tot_long_ge]
    linarith only [hlong_subR, hMterm, hXex_tl]
  have hv_ge_044 : 0.4445 * v₀ ≤ (v : ℝ) := by
    have h1 : 0.889 * ((K_tot : ℝ) * v₀) ≤ 2 * (K_tot : ℝ) * v := by
      linarith only [mul_le_mul_of_nonneg_left hKtot_v0_le_tl (by norm_num : (0 : ℝ) ≤ 0.889), h2Ktot_tight]
    have h2 : (K_tot : ℝ) * (0.4445 * v₀) ≤ (K_tot : ℝ) * v := by
      have heq1 : (K_tot : ℝ) * (0.4445 * v₀) = 0.889 * ((K_tot : ℝ) * v₀) / 2 := by ring
      have heq2 : (K_tot : ℝ) * v = (2 * (K_tot : ℝ) * v) / 2 := by ring
      linarith only [h1, heq1, heq2]
    exact le_of_mul_le_mul_left h2 hKtot_posR
  have hv_ge : 400000 ≤ v := by
    have hv0_R : (1000000 : ℝ) ≤ v₀ := by exact_mod_cast hv0_1
    exact_mod_cast (by linarith only [hv_ge_044, hv0_R] : (400000 : ℝ) ≤ v)
  -- Remaining `RowPack` cardinality bounds
  have h_nonlg_lt : (univ.filter fun x : X => ¬ lg x).card =
      (univ.filter fun x : X => len x < T_u * (2 * W + 1)).card := by
    congr 1; ext x; simp [lg, not_le]
  -- Clean disjoint bound: `fstat 1 x + fstat 2 x ≤ if ¬ lg x then 1 else 0`
  have h_V12_le' : (V 1 + 2 * V 2 : ℝ) ≤ (20 / 10^6 : ℝ) * H / (2 * K_tot * T_u) := by
    have hdisj : ∀ x : X, fstat 1 x + fstat 2 x ≤ if ¬ lg x then 1 else 0 := fun x => by
      by_cases hlg : lg x <;> by_cases h1 : len x = 1
      · exfalso
        have hlg' : T_u * (2 * W + 1) ≤ len x := hlg
        have hge : 2 ≤ T_u * (2 * W + 1) :=
          calc 2 ≤ 2 * W + 1 := by omega
            _ = 1 * (2 * W + 1) := by ring
            _ ≤ T_u * (2 * W + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      · simp [fstat, hlg, h1]
      · simp [fstat, hlg, h1]
      · simp [fstat, hlg, h1]
    have hsum_V : 2 * K_tot * (V 1 + V 2) ≤ (univ.filter fun x : X => ¬ lg x).card := by
      calc 2 * K_tot * (V 1 + V 2)
          = ∑ z : Fin K_tot × Bool, (V 1 + V 2) := by
              rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]; ring
        _ = ∑ z : Fin K_tot × Bool, ∑ x ∈ univ.filter (fun x => base_all x = some z.1 ∧ hf x = z.2), (fstat 1 x + fstat 2 x) :=
              sum_congr rfl fun z _ => by rw [sum_add_distrib, hV_sum 1 z.1 z.2, hV_sum 2 z.1 z.2]
        _ = ∑ x ∈ univ.biUnion (fun z : Fin K_tot × Bool => univ.filter fun x => base_all x = some z.1 ∧ hf x = z.2), (fstat 1 x + fstat 2 x) := by
              rw [sum_biUnion]
              intro z _ z' _ hne
              refine disjoint_left.2 fun x hx hx' => hne ?_
              have h1 := (mem_filter.1 hx).2; have h2 := (mem_filter.1 hx').2
              exact Prod.ext (Option.some.inj (h1.1.symm.trans h2.1)) (h1.2.symm.trans h2.2)
        _ ≤ ∑ x : X, (fstat 1 x + fstat 2 x) := sum_le_sum_of_subset (subset_univ _)
        _ ≤ ∑ x : X, if ¬ lg x then 1 else 0 := sum_le_sum fun x _ => hdisj x
        _ = (univ.filter fun x : X => ¬ lg x).card := by
            rw [sum_boole, Nat.cast_id]
    have hsum_2 : 2 * K_tot * (V 1 + 2 * V 2) ≤ 2 * (univ.filter fun x : X => ¬ lg x).card := by
      calc 2 * K_tot * (V 1 + 2 * V 2) ≤ 2 * K_tot * (2 * (V 1 + V 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (2 * K_tot * (V 1 + V 2)) := by ring
        _ ≤ 2 * (univ.filter fun x : X => ¬ lg x).card := Nat.mul_le_mul_left 2 hsum_V
    have hR : (2 * K_tot : ℝ) * (V 1 + 2 * V 2 : ℝ) ≤ 2 * ((univ.filter fun x : X => len x < T_u * (2 * W + 1)).card : ℝ) := by
      have hcast := (Nat.cast_le (α := ℝ)).2 hsum_2
      push_cast at hcast
      have heq_f : (univ.filter fun x : X => ¬ lg x).card = (univ.filter fun x : X => len x < T_u * (2 * W + 1)).card := h_nonlg_lt
      rw [heq_f] at hcast
      exact hcast
    have hnl : ((univ.filter fun x : X => len x < T_u * (2 * W + 1)).card : ℝ) ≤ (10 / 10^6 : ℝ) * H / T_u := h_nonlg_le
    have h4 : (2 * K_tot : ℝ) * (V 1 + 2 * V 2 : ℝ) ≤ (20 / 10^6 : ℝ) * H / T_u := by
      have heq2 : 2 * ((10 / 10^6 : ℝ) * H / T_u) = (20 / 10^6 : ℝ) * H / T_u := by ring
      linarith only [hR, mul_le_mul_of_nonneg_left hnl (by norm_num : (0 : ℝ) ≤ 2), heq2]
    rw [le_div_iff₀ (by positivity)]
    have h5 := (le_div_iff₀ hTu_pos).1 h4
    have heq : (V 1 + 2 * V 2 : ℝ) * (2 * K_tot * T_u) = (2 * K_tot : ℝ) * (V 1 + 2 * V 2 : ℝ) * T_u := by ring
    linarith only [h5, heq]
  have h_row_sh_fit : V 1 + 2 * V 2 ≤ V 0 := by
    have h1 : (V 1 + 2 * V 2 : ℝ) ≤ (10 / 10^6 : ℝ) * H / (K_tot * T_u) := by
      calc _ ≤ (20 / 10^6 : ℝ) * H / (2 * K_tot * T_u) := h_V12_le'
        _ = (10 / 10^6 : ℝ) * H / (K_tot * T_u) := by ring
    have h0375 : (H : ℝ) / (25 * K_tot * T_u) ≤ 0.4445 * v₀ := by
      rw [div_le_iff₀ (by positivity)]
      have hKv := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * T_u)).1 hKtot_v0_ge
      have hnn : (0 : ℝ) ≤ K_tot * T_u * v₀ := by positivity
      linarith only [hKv, hnn]
    have hcoeff : (10 / 10^6 : ℝ) * H / (K_tot * T_u) ≤ H / (25 * K_tot * T_u) := by
      rw [show (10 / 10^6 : ℝ) * H / (K_tot * T_u) = (10 / 10^6) * (H / (K_tot * T_u)) by ring,
          show (H : ℝ) / (25 * K_tot * T_u) = (1 / 25) * (H / (K_tot * T_u)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact_mod_cast (h1.trans (hcoeff.trans (h0375.trans hv_ge_044)))
  -- `K_tot * v` lower bound via `h2Ktot_tight`
  have h2Ktot_v_ge : (H : ℝ) / (8 * T_u) ≤ 2 * K_tot * v := by
    have h1 : (H : ℝ) / (8 * T_u) ≤ 0.889 * ((H : ℝ) / (4 * T_u)) := by
      rw [show (H : ℝ) / (8 * T_u) = 0.125 * (H / T_u) by ring,
          show 0.889 * ((H : ℝ) / (4 * T_u)) = 0.22225 * (H / T_u) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact h1.trans ((mul_le_mul_of_nonneg_left h_tot_long_ge (by norm_num)).trans h2Ktot_tight)
  -- Bounds on `non-row long` and `non-row short` units
  have hleft_f0 : ((univ.filter fun x : X => lg x ∧ x ∉ X_excl ∧ base_all x = none).card : ℝ) ≤
      0.00001 * β * H / T_u := by
    have h1 := (hV_bd 0).2
    simp only [mul_one] at h1
    have hsum_eq : ∑ x ∈ univ.filter (fun x : X => x ∉ X_excl ∧ base_all x = none), fstat 0 x =
        (univ.filter fun x : X => lg x ∧ x ∉ X_excl ∧ base_all x = none).card := by
      rw [show (∑ x ∈ univ.filter (fun x : X => x ∉ X_excl ∧ base_all x = none), fstat 0 x) =
        ∑ x ∈ univ.filter (fun x : X => x ∉ X_excl ∧ base_all x = none), if lg x then 1 else 0 from rfl,
        sum_boole, Nat.cast_id, filter_filter]
      apply congrArg Finset.card; ext x; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b⟩⟩
    rw [hsum_eq] at h1
    have h1R : ((univ.filter fun x : X => lg x ∧ x ∉ X_excl ∧ base_all x = none).card : ℝ) ≤
        (K_tot : ℝ) * (M_cut * 2 * (M_cut + 1)^4 : ℝ) := by
      have hnat : (univ.filter fun x : X => lg x ∧ x ∉ X_excl ∧ base_all x = none).card ≤
          K_tot * (M_cut * 2 * (M_cut + 1)^4) := by
        calc _ ≤ 2 * K_tot * (M_cut * (M_cut + 1)^4) := h1
          _ = K_tot * (M_cut * 2 * (M_cut + 1)^4) := by ring
      exact_mod_cast hnat
    calc _ ≤ (K_tot : ℝ) * (β * v₀ / (10^10 * T_u)) := h1R.trans (mul_le_mul_of_nonneg_left hM_beta_v0 hKtot_posR.le)
      _ = ((K_tot : ℝ) * v₀) * (β / (10^10 * T_u)) := by ring
      _ ≤ (2 * H) * (β / (10^10 * T_u)) := mul_le_mul_of_nonneg_right hKtot_v0_hi (by positivity)
      _ = (2 / 10^10 : ℝ) * (β * H / T_u) := by ring
      _ ≤ 0.00001 * (β * H / T_u) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 0.00001 * β * H / T_u := by ring
  have hleft_sh : ((univ.filter fun x : X => ¬ lg x ∧ x ∉ X_excl ∧ base_all x = none).card : ℝ) ≤
      0.00001 * β * H / T_u := by
    have h1 := (hV_bd 1).2; have h2 := (hV_bd 2).2
    simp only [mul_one] at h1 h2
    have hcov : (univ.filter fun x : X => ¬ lg x ∧ x ∉ X_excl ∧ base_all x = none).card ≤
        ∑ x ∈ univ.filter (fun x : X => x ∉ X_excl ∧ base_all x = none), fstat 1 x +
        ∑ x ∈ univ.filter (fun x : X => x ∉ X_excl ∧ base_all x = none), fstat 2 x := by
      rw [← sum_add_distrib]
      calc _ = ∑ _x ∈ univ.filter (fun x : X => ¬ lg x ∧ x ∉ X_excl ∧ base_all x = none), 1 := by simp
        _ ≤ ∑ x ∈ univ.filter (fun x : X => ¬ lg x ∧ x ∉ X_excl ∧ base_all x = none), (fstat 1 x + fstat 2 x) :=
            sum_le_sum fun x hx => by
              simp only [fstat]
              by_cases hlen1 : len x = 1
              · rw [if_pos hlen1]; exact Nat.le_add_right _ _
              · rw [if_neg hlen1, if_pos ⟨(mem_filter.1 hx).2.1, hlen1⟩]
        _ ≤ ∑ x ∈ univ.filter (fun x : X => x ∉ X_excl ∧ base_all x = none), (fstat 1 x + fstat 2 x) :=
            sum_le_sum_of_subset fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
    have h1R : ((univ.filter fun x : X => ¬ lg x ∧ x ∉ X_excl ∧ base_all x = none).card : ℝ) ≤
        2 * (K_tot : ℝ) * (M_cut * 2 * (M_cut + 1)^4 : ℝ) := by
      have hnat : (univ.filter fun x : X => ¬ lg x ∧ x ∉ X_excl ∧ base_all x = none).card ≤
          2 * K_tot * (M_cut * 2 * (M_cut + 1)^4) := by
        calc _ ≤ 2 * K_tot * (M_cut * (M_cut + 1)^4) + 2 * K_tot * (M_cut * (M_cut + 1)^4) :=
              hcov.trans (Nat.add_le_add h1 h2)
          _ = 2 * K_tot * (M_cut * 2 * (M_cut + 1)^4) := by ring
      exact_mod_cast hnat
    calc _ ≤ 2 * (K_tot : ℝ) * (β * v₀ / (10^10 * T_u)) := h1R.trans (mul_le_mul_of_nonneg_left hM_beta_v0 (by positivity))
      _ = 2 * ((K_tot : ℝ) * v₀) * (β / (10^10 * T_u)) := by ring
      _ ≤ 2 * (2 * H) * (β / (10^10 * T_u)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKtot_v0_hi (by norm_num)) (by positivity)
      _ = (4 / 10^10 : ℝ) * (β * H / T_u) := by ring
      _ ≤ 0.00001 * (β * H / T_u) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 0.00001 * β * H / T_u := by ring
  have hk_lt_tot : ∀ k : Fin K_gr, K_rows + k.1 < K_tot := fun k => by
    have hk := k.2; dsimp only [K_rows]; omega
  have hKgr_lg : ((univ.filter fun x : X => lg x ∧ ∃ c : Fin K_tot, base_all x = some c ∧ K_rows ≤ c.1).card : ℝ) =
      (K_gr : ℝ) * (2 * v) := by
    have heq : (univ.filter fun x : X => lg x ∧ ∃ c : Fin K_tot, base_all x = some c ∧ K_rows ≤ c.1).card =
        ∑ z : Fin K_gr × Bool, ∑ x ∈ univ.filter (fun x => base_all x = some ⟨K_rows + z.1.1, hk_lt_tot z.1⟩ ∧ hf x = z.2), fstat 0 x := by
      have hbi : univ.filter (fun x : X => lg x ∧ ∃ c : Fin K_tot, base_all x = some c ∧ K_rows ≤ c.1) =
          univ.biUnion fun z : Fin K_gr × Bool =>
            univ.filter fun x => lg x ∧ base_all x = some ⟨K_rows + z.1.1, hk_lt_tot z.1⟩ ∧ hf x = z.2 := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_biUnion, Prod.exists]
        constructor
        · rintro ⟨hlg, c, hbc, hcge⟩
          have hc_lt : c.1 - K_rows < K_gr := by have := c.2; dsimp only [K_rows] at *; omega
          exact ⟨⟨c.1 - K_rows, hc_lt⟩, hf x, hlg, by rw [hbc]; congr 2; ext; dsimp; omega, rfl⟩
        · rintro ⟨k, β', hlg, hbc, -⟩
          exact ⟨hlg, ⟨K_rows + k.1, hk_lt_tot k⟩, hbc, Nat.le_add_right _ _⟩
      rw [hbi, card_biUnion]
      · refine sum_congr rfl fun z _ => ?_
        rw [show (∑ x ∈ univ.filter (fun x => base_all x = some ⟨K_rows + z.1.1, hk_lt_tot z.1⟩ ∧ hf x = z.2), fstat 0 x) =
            ∑ x ∈ univ.filter (fun x => base_all x = some ⟨K_rows + z.1.1, hk_lt_tot z.1⟩ ∧ hf x = z.2), if lg x then 1 else 0 from rfl,
          sum_boole, Nat.cast_id, filter_filter]
        apply congrArg Finset.card; ext x; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩
      · intro z _ z' _ hne
        refine disjoint_left.2 fun x hx hx' => hne ?_
        have h1 := (mem_filter.1 hx).2; have h2 := (mem_filter.1 hx').2
        have hck := Option.some.inj (h1.2.1.symm.trans h2.2.1)
        exact Prod.ext (Fin.ext (by have := congrArg Fin.val hck; dsimp at this; omega)) (h1.2.2.symm.trans h2.2.2)
    rw [heq, sum_congr rfl fun z _ => hV_sum 0 ⟨K_rows + z.1.1, hk_lt_tot z.1⟩ z.2,
      sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    push_cast; ring
  have hKgr_sh : ((univ.filter fun x : X => ¬ lg x ∧ ∃ c : Fin K_tot, base_all x = some c ∧ K_rows ≤ c.1).card : ℝ) ≤
      (K_gr : ℝ) * (2 * (V 1 + 2 * V 2)) := by
    have hle : (univ.filter fun x : X => ¬ lg x ∧ ∃ c : Fin K_tot, base_all x = some c ∧ K_rows ≤ c.1).card ≤
        ∑ z : Fin K_gr × Bool, (V 1 + V 2) := by
      have hbi : univ.filter (fun x : X => ¬ lg x ∧ ∃ c : Fin K_tot, base_all x = some c ∧ K_rows ≤ c.1) =
          univ.biUnion fun z : Fin K_gr × Bool =>
            univ.filter fun x => ¬ lg x ∧ base_all x = some ⟨K_rows + z.1.1, hk_lt_tot z.1⟩ ∧ hf x = z.2 := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_biUnion, Prod.exists]
        constructor
        · rintro ⟨hlg, c, hbc, hcge⟩
          have hc_lt : c.1 - K_rows < K_gr := by have := c.2; dsimp only [K_rows] at *; omega
          exact ⟨⟨c.1 - K_rows, hc_lt⟩, hf x, hlg, by rw [hbc]; congr 2; ext; dsimp; omega, rfl⟩
        · rintro ⟨k, β', hlg, hbc, -⟩
          exact ⟨hlg, ⟨K_rows + k.1, hk_lt_tot k⟩, hbc, Nat.le_add_right _ _⟩
      rw [hbi]
      refine card_biUnion_le.trans (sum_le_sum fun z _ => ?_)
      rw [← hV_sum 1 ⟨K_rows + z.1.1, hk_lt_tot z.1⟩ z.2, ← hV_sum 2 ⟨K_rows + z.1.1, hk_lt_tot z.1⟩ z.2, ← sum_add_distrib]
      calc _ = ∑ _x ∈ univ.filter (fun x => ¬ lg x ∧ base_all x = some ⟨K_rows + z.1.1, hk_lt_tot z.1⟩ ∧ hf x = z.2), 1 := by simp
        _ ≤ ∑ x ∈ univ.filter (fun x => ¬ lg x ∧ base_all x = some ⟨K_rows + z.1.1, hk_lt_tot z.1⟩ ∧ hf x = z.2), (fstat 1 x + fstat 2 x) :=
            sum_le_sum fun x hx => by
              simp only [fstat]
              by_cases h1 : len x = 1
              · rw [if_pos h1]; exact Nat.le_add_right _ _
              · rw [if_neg h1, if_pos ⟨(mem_filter.1 hx).2.1, h1⟩]
        _ ≤ ∑ x ∈ univ.filter (fun x => base_all x = some ⟨K_rows + z.1.1, hk_lt_tot z.1⟩ ∧ hf x = z.2), (fstat 1 x + fstat 2 x) :=
            sum_le_sum_of_subset fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul] at hle
    have hle2 : K_gr * 2 * (V 1 + V 2) ≤ K_gr * (2 * (V 1 + 2 * V 2)) :=
      calc K_gr * 2 * (V 1 + V 2) = K_gr * (2 * (V 1 + V 2)) := by ring
        _ ≤ K_gr * (2 * (V 1 + 2 * V 2)) := Nat.mul_le_mul_left K_gr (by omega)
    exact_mod_cast (hle.trans hle2)
  have h_nonrow_lg_units : ((univ.filter fun x : X => lg x ∧ base x = none).card : ℝ) ≤
      0.025 * β * H / T_u := by
    have hcov : univ.filter (fun x : X => lg x ∧ base x = none) ⊆
        X_excl ∪ ((univ.filter fun x : X => lg x ∧ x ∉ X_excl ∧ base_all x = none) ∪
          univ.filter fun x : X => lg x ∧ ∃ c : Fin K_tot, base_all x = some c ∧ K_rows ≤ c.1) := by
      intro x hx
      obtain ⟨hlg, hb⟩ := (mem_filter.1 hx).2
      by_cases hxE : x ∈ X_excl
      · exact mem_union_left _ hxE
      · refine mem_union_right _ ?_
        rcases hba : base_all x with _ | c
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hlg, hxE, hba⟩)
        · have hcge : K_rows ≤ c.1 := by
            dsimp only [base] at hb; rw [hba] at hb
            by_cases hlt : c.1 < K_rows
            · simp [hlt] at hb
            · exact Nat.le_of_not_lt hlt
          exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hlg, c, hba, hcge⟩)
    have hc := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have hR : ((univ.filter fun x : X => lg x ∧ base x = none).card : ℝ) ≤
        X_excl.card + (univ.filter fun x : X => lg x ∧ x ∉ X_excl ∧ base_all x = none).card +
        (univ.filter fun x : X => lg x ∧ ∃ c : Fin K_tot, base_all x = some c ∧ K_rows ≤ c.1).card := by
      exact_mod_cast (hc.trans_eq (Nat.add_assoc _ _ _).symm)
    have hKgr_bd : (K_gr : ℝ) * (2 * v) ≤ 0.022 * β * H / T_u := by
      have h1 : (K_gr : ℝ) * (2 * v) ≤ β / 50 * (2 * K_tot * v) := by
        have := mul_le_mul_of_nonneg_right hKgr_hi (by positivity : (0 : ℝ) ≤ 2 * v)
        linarith only [this]
      have h2 : (2 * K_tot * v : ℝ) ≤ 1.1 * H / T_u :=
        (by exact_mod_cast hsum_all : (2 * K_tot * v : ℝ) ≤ total_long).trans htl_tight
      calc (K_gr : ℝ) * (2 * v)
          ≤ β / 50 * (2 * K_tot * v) := h1
        _ ≤ β / 50 * (1.1 * H / T_u) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 0.022 * β * H / T_u := by ring
    have hpos : (0 : ℝ) ≤ β * H / T_u := by positivity
    have heq_l : 0.00002 * β * (H : ℝ) / T_u + 0.00001 * β * H / T_u + 0.022 * β * H / T_u = 0.02203 * (β * H / T_u) := by ring
    have heq_r : 0.025 * β * (H : ℝ) / T_u = 0.025 * (β * H / T_u) := by ring
    linarith only [hR, hXexcl_Tu, hleft_f0, hKgr_lg, hKgr_bd, hpos, heq_l, heq_r]
  have h_nonrow_lg_pkts : ((univ.filter fun x : X => lg x ∧ base x = none).card : ℝ) * (3 * T_u + 7) ≤ 0.09 * β * H := by
    have h1 : (3 * T_u + 7 : ℝ) ≤ 3.01 * T_u := by linarith only [hTu1000]
    calc _ ≤ (0.025 * β * H / T_u) * (3.01 * T_u) := mul_le_mul h_nonrow_lg_units h1 (by positivity) (by positivity)
      _ = 0.07525 * (β * H) := by field_simp; ring
      _ ≤ 0.09 * (β * H) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 0.09 * β * H := by ring
  have h_nonrow_sh_Tu : ((univ.filter fun x : X => ¬ lg x ∧ base x = none).card : ℝ) ≤ 0.0002 * β * H / T_u := by
    have hcov : univ.filter (fun x : X => ¬ lg x ∧ base x = none) ⊆
        X_excl ∪ ((univ.filter fun x : X => ¬ lg x ∧ x ∉ X_excl ∧ base_all x = none) ∪
          univ.filter fun x : X => ¬ lg x ∧ ∃ c : Fin K_tot, base_all x = some c ∧ K_rows ≤ c.1) := by
      intro x hx
      obtain ⟨hlg, hb⟩ := (mem_filter.1 hx).2
      by_cases hxE : x ∈ X_excl
      · exact mem_union_left _ hxE
      · refine mem_union_right _ ?_
        rcases hba : base_all x with _ | c
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hlg, hxE, hba⟩)
        · have hcge : K_rows ≤ c.1 := by
            dsimp only [base] at hb; rw [hba] at hb
            by_cases hlt : c.1 < K_rows
            · simp [hlt] at hb
            · exact Nat.le_of_not_lt hlt
          exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hlg, c, hba, hcge⟩)
    have hc := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have hR : ((univ.filter fun x : X => ¬ lg x ∧ base x = none).card : ℝ) ≤
        X_excl.card + (univ.filter fun x : X => ¬ lg x ∧ x ∉ X_excl ∧ base_all x = none).card +
        (univ.filter fun x : X => ¬ lg x ∧ ∃ c : Fin K_tot, base_all x = some c ∧ K_rows ≤ c.1).card := by
      exact_mod_cast (hc.trans_eq (Nat.add_assoc _ _ _).symm)
    have hKgr_sh_bd : (K_gr : ℝ) * (2 * (V 1 + 2 * V 2)) ≤ 0.00001 * β * H / T_u := by
      have hV12_2 : 2 * (V 1 + 2 * V 2 : ℝ) ≤ (20 / 10^6 : ℝ) * H / (K_tot * T_u) := by
        calc 2 * (V 1 + 2 * V 2 : ℝ)
            ≤ 2 * ((20 / 10^6 : ℝ) * H / (2 * K_tot * T_u)) := mul_le_mul_of_nonneg_left h_V12_le' (by norm_num)
          _ = (20 / 10^6 : ℝ) * H / (K_tot * T_u) := by ring
      have h1 : (K_gr : ℝ) * (2 * (V 1 + 2 * V 2)) ≤ (β / 50 * K_tot) * ((20 / 10^6 : ℝ) * H / (K_tot * T_u)) :=
        mul_le_mul hKgr_hi hV12_2 (by positivity) (by positivity)
      have hKpos : (K_tot : ℝ) ≠ 0 := hKtot_posR.ne'
      have heq : (β / 50 * K_tot) * ((20 / 10^6 : ℝ) * H / (K_tot * T_u)) = (20 / (50 * 10^6)) * (β * H / T_u) := by
        field_simp; ring
      calc _ ≤ (20 / (50 * 10^6)) * (β * H / T_u) := heq ▸ h1
        _ ≤ 0.00001 * (β * H / T_u) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 0.00001 * β * H / T_u := by ring
    have hpos : (0 : ℝ) ≤ β * H / T_u := by positivity
    have heq_l : 0.00002 * β * (H : ℝ) / T_u + 0.00001 * β * H / T_u + 0.00001 * β * H / T_u = 0.00004 * (β * H / T_u) := by ring
    have heq_r : 0.0002 * β * (H : ℝ) / T_u = 0.0002 * (β * H / T_u) := by ring
    linarith only [hR, hXexcl_Tu, hleft_sh, hKgr_sh, hKgr_sh_bd, hpos, heq_l, heq_r]
  have h_nonrow_sh_units : ((univ.filter fun x : X => ¬ lg x ∧ base x = none).card : ℝ) ≤ 0.0002 * β * H :=
    h_nonrow_sh_Tu.trans (div_le_self (by positivity) hTu1)
  -- `h_row_lg_ge`, `h_Aty_fit`, `h_gl_sh_fit`, `h_Kbun_fit`, `h_V3_ge`
  have h_row_lg_ge : (H : ℝ) / (4 * T_u) ≤ (2 * v * K_rows : ℕ) := by
    have h2 : (2 * v * K_rows : ℝ) = (2 * K_tot * v : ℝ) - (K_gr : ℝ) * (2 * v) := by
      have hnat : 2 * v * K_rows + K_gr * (2 * v) = 2 * K_tot * v := by
        calc 2 * v * K_rows + K_gr * (2 * v) = 2 * (K_rows + K_gr) * v := by ring
          _ = 2 * K_tot * v := by dsimp only [K_rows]; rw [Nat.sub_add_cancel hKgr_le]
      have hR : (2 * v * K_rows : ℝ) + (K_gr : ℝ) * (2 * v) = (2 * K_tot * v : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have h3 : (K_gr : ℝ) * (2 * v) ≤ 0.02 * (2 * K_tot * v) := by
      calc (K_gr : ℝ) * (2 * v)
          ≤ (β / 50 * K_tot) * (2 * v) := mul_le_mul_of_nonneg_right hKgr_hi (by positivity)
        _ = (β / 50) * (2 * K_tot * v) := by ring
        _ ≤ 0.02 * (2 * K_tot * v) := mul_le_mul_of_nonneg_right (by linarith only [hβ1]) (by positivity)
    have h4 : 0.98 * (2 * K_tot * v : ℝ) ≤ (2 * v * K_rows : ℕ) := by push_cast; linarith only [h2, h3]
    have h5 : 0.98 * (0.889 * (0.999 * (H : ℝ) / (3 * T_u))) ≤ 0.98 * (2 * K_tot * v : ℝ) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left htot_tight (by norm_num)).trans h2Ktot_tight) (by norm_num)
    have hcoeff : (H : ℝ) / (4 * T_u) ≤ 0.98 * (0.889 * (0.999 * (H : ℝ) / (3 * T_u))) := by
      calc (H : ℝ) / (4 * T_u) = 0.25 * (H / T_u) := by ring
        _ ≤ (0.98 * (0.889 * (0.999 / 3))) * (H / T_u) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 0.98 * (0.889 * (0.999 * (H : ℝ) / (3 * T_u))) := by ring
    linarith only [hcoeff, h5, h4]
  have h_Aty_fit : (univ.filter fun x : X => lg x ∧ base x = none).card ≤ 2 * v * K_rows := by
    have h1 : ((univ.filter fun x : X => lg x ∧ base x = none).card : ℝ) ≤ (H : ℝ) / (4 * T_u) := by
      refine h_nonrow_lg_units.trans ?_
      have hb1 : 0.025 * β ≤ 0.25 := by linarith only [hβ1]
      calc 0.025 * β * H / T_u ≤ 0.25 * H / T_u :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb1 hHR_pos.le) hTu_pos.le
        _ = H / (4 * T_u) := by ring
    exact_mod_cast h1.trans h_row_lg_ge
  have hx0_in_Aty : x₀ ∈ univ.filter fun x : X => lg x ∧ base x = none :=
    mem_filter.2 ⟨mem_univ _, hx₀_len, by
      dsimp only [base]
      rw [hbase_excl x₀ hx₀_ex]⟩
  have h_Aty_ge : (β / 800 : ℝ) * H / T_u ≤ ((univ.filter fun x : X => lg x ∧ base x = none).card - 1 : ℕ) := by
    have hgr_sub : (univ.filter fun x : X => lg x ∧ ∃ c : Fin K_tot, base_all x = some c ∧ K_rows ≤ c.1) ⊆
        (univ.filter fun x : X => lg x ∧ base x = none).erase x₀ := fun x hx => by
      obtain ⟨hlg, c, hbc, hcge⟩ := (mem_filter.1 hx).2
      refine mem_erase.2 ⟨fun e => ?_, mem_filter.2 ⟨mem_univ _, hlg, by dsimp only [base]; rw [hbc]; simp [not_lt.2 hcge]⟩⟩
      rw [e, hbase_excl x₀ hx₀_ex] at hbc
      cases hbc
    have hcard_le := card_le_card hgr_sub
    rw [card_erase_of_mem hx0_in_Aty] at hcard_le
    have hR : (K_gr : ℝ) * (2 * v) ≤ ((univ.filter fun x : X => lg x ∧ base x = none).card - 1 : ℕ) := by
      rw [← hKgr_lg]; exact_mod_cast hcard_le
    have h1 : (β / 100 : ℝ) * (2 * K_tot * v) ≤ (K_gr : ℝ) * (2 * v) := by
      have := mul_le_mul_of_nonneg_right hKgr_lo (by positivity : (0 : ℝ) ≤ 2 * v)
      linarith only [this]
    have h2 : (β / 100 : ℝ) * ((H : ℝ) / (8 * T_u)) ≤ (β / 100 : ℝ) * (2 * K_tot * v) :=
      mul_le_mul_of_nonneg_left h2Ktot_v_ge (by positivity)
    have h3 : (β / 800 : ℝ) * H / T_u = (β / 100 : ℝ) * ((H : ℝ) / (8 * T_u)) := by ring
    linarith only [h3, h2, h1, hR]
  have h_gl : (univ.filter fun x : X => ¬ lg x ∧ base x = none).card ≤ (univ.filter fun x : X => lg x ∧ base x = none).card - 1 := by
    have h1 : ((univ.filter fun x : X => ¬ lg x ∧ base x = none).card : ℝ) ≤ (β / 800 : ℝ) * H / T_u := by
      refine h_nonrow_sh_Tu.trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hβ] : 0.0002 * β ≤ β / 800) hHR_pos.le) hTu_pos.le
    exact_mod_cast h1.trans h_Aty_ge
  have h_Kbun_fit : K_bun + 1 ≤ (univ.filter fun x : X => lg x ∧ base x = none).card := by
    have h3 : K_bun ≤ (univ.filter fun x : X => lg x ∧ base x = none).card - 1 := by exact_mod_cast hKbun.trans h_Aty_ge
    have hpos : 1 ≤ (univ.filter fun x : X => lg x ∧ base x = none).card := card_pos.2 ⟨x₀, hx0_in_Aty⟩
    omega
  have h_V3_ge : (ε₃ / 40) * (H : ℝ) / K_tot ≤ V 3 := by
    have hV3_bd := (hV_bd 3).1
    have hV3_in : (univ.filter Tc).card ≤ 2 * K_tot * (V 3 + M_cut * (M_cut + 1)^4) + X_excl.card := by
      have hsum_f3 : ∑ x : X, fstat 3 x = (univ.filter Tc).card := by
        rw [show (∑ x : X, fstat 3 x) = ∑ x : X, if Tc x then 1 else 0 from rfl, sum_boole, Nat.cast_id]
      have hsplit := sum_filter_add_sum_filter_not univ (fun x : X => x ∉ X_excl) (fstat 3)
      have hle_ex : ∑ x ∈ univ.filter (fun x : X => ¬ x ∉ X_excl), fstat 3 x ≤ X_excl.card := by
        calc _ ≤ ∑ _x ∈ univ.filter (fun x : X => x ∈ X_excl), 1 := by
              convert sum_le_sum fun x _ => hfstat_le 3 x using 2; ext x; simp
          _ = X_excl.card := by rw [sum_const, smul_eq_mul, mul_one]; congr 1; ext x; simp
      simp only [mul_one] at hV3_bd
      omega
    have h1 : ((univ.filter Tc).card : ℝ) ≤ 2 * (K_tot : ℝ) * (V 3 + M_cut * (M_cut + 1)^4) + X_excl.card := by exact_mod_cast hV3_in
    have h3 : 2 * (K_tot : ℝ) * (M_cut * (M_cut + 1)^4 : ℝ) ≤ 0.0004 * ε₃ * H := by
      calc 2 * (K_tot : ℝ) * (M_cut * (M_cut + 1)^4 : ℝ)
          ≤ 2 * (K_tot : ℝ) * (ε₃ * v₀ / 10^4) := mul_le_mul_of_nonneg_left hM_s (by positivity)
        _ = ((K_tot : ℝ) * v₀) * (2 * ε₃ / 10^4) := by ring
        _ ≤ (2 * H) * (2 * ε₃ / 10^4) := mul_le_mul_of_nonneg_right hKtot_v0_hi (by positivity)
        _ = 0.0004 * ε₃ * H := by ring
    have h4 : 0.05 * (ε₃ * H) ≤ 2 * (K_tot : ℝ) * V 3 := by
      have hnn : (0 : ℝ) ≤ ε₃ * H := mul_nonneg hε0 hHR_pos.le
      linarith only [htot3, h1, hXe, h3, hnn]
    rw [div_le_iff₀ hKtot_posR]
    linarith only [h4]
  exact ⟨⟨K_tot, K_gr, K_rows, V, base_all, hf, base, ⟨rfl, hKgr_le⟩, hKgr_hi, hKgr_ge1, hbase_excl, hbase_eq, fun _ => rfl, hV_sum, hv_lt, le_trans (by decide : 240000 ≤ 400000) hv_ge,
    hKrows_ge1, hKrows_le, hKtot_hi, h_row_sh_fit, h_gl, h_Aty_fit, h_Kbun_fit, h_V3_ge, h_nonrow_lg_pkts, h_nonrow_sh_units, h_row_lg_ge⟩⟩

end LargeTrees.LongChains
