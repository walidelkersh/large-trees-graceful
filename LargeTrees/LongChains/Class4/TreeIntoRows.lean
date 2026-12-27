import LargeTrees.LongChains.Class4.TreeInterface

/-!
# Class 4: the units of a tree dealt into rows

**`rows_tree`**: `StartT.values`, `spike_labels`, `exists_clog_mJ`, `deal_units` and `rows4` put together.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open scoped Classical

theorem rows_tree {n : ℕ} {G : SimpleGraph (Fin n)} {U₁ T_u u v₀ Δt N₁ W M B k j₀ BL : ℕ} {e b : ℤ} {ε₃ β ρ₂ X₀ X₁ η βF ω ω₂ c₄ q zt : ℝ}
    -- constants
    (hU₁ : 2 ≤ U₁) (hTu : 1000 ≤ T_u) (hu : 0 < u) (hβ : 0 < β) (hβ1 : β ≤ 1) (hρ₂ : 0 < ρ₂) (hρ₂1 : ρ₂ ≤ 1/10^66) (hρ₂T : ρ₂ ≤ β/(800*T_u)) (hX₀ : 0 < X₀) (hX₁ : X₀ < X₁) (hX₁u : 2*X₁ + 3 ≤ ρ₂/48*(20*u))
    (hε0 : 0 < ε₃) (hε4 : ε₃ ≤ 5/4*c₄)
    (hv1 : 1000000 ≤ v₀) (hM1 : (M*(M+1)^4 : ℝ) ≤ 0.1*v₀) (hM2 : (M*2*(M+1)^4 : ℝ) ≤ β*v₀/(10^10*T_u)) (hM3 : (M*(M+1)^4 : ℝ) ≤ ε₃*v₀/10^4)
    (hω₂0 : 0 ≤ ω₂) (hω1 : ω + ω₂ ≤ 0.00002*β/T_u) (hω2 : ω + ω₂ ≤ 0.01*ε₃) (hω3 : ω₂ ≤ 0.001*β) (hω4 : 26*u*ω₂ ≤ η/40) (hω5 : 26*u*ω₂ ≤ ρ₂/10^10) (hω6 : 2*(26*u*ω₂) ≤ βF)
    -- start
    (hsh : Shifts W e b) {H N q_tip b' T' : ℕ} {l : ℤ} {A : Finset (Fin n)} {g : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {a₀ : Fin n} (S : StartT G H N q_tip W e b l A g EA a₀)
    (hN : N ≤ N₁) (hq1 : 10^60*(3*U₁+1) + U₁ + 10 ≤ q_tip) (hq2 : q_tip ≤ N₁) {x : Fin n} {far σ : Bool} {y sp : Fin U₁ → Fin n} {p : Fin U₁ → ℕ} (hspi : Function.Injective sp) (hp : Monotone p)
    (hsp : ∀ i, y i ∈ A ∧ y i ≠ a₀ ∧ sp i ∉ A ∧ G.Adj (y i) (sp i) ∧ 10^60*(3*U₁+1) + U₁ + 10 ≤ p i ∧ g (y i) = l + ((2*W+1)*(if σ then (H:ℤ) + p i else -1 - p i) + e + W/2 + b))
    (hfar : far = true → σ = false ∧ (∀ i, y i = x) ∧ ∀ i j, p i = p j)
    -- sizes
    (hT2 : 2*b' ≤ T') (hT3 : T' + N₁ ≤ 3*b') (hHb : 20*u*b' + 2*T' = H) (hBb : B ≤ b') (hBL : BL ≤ b')
    (hH1 : 10^10*(T_u:ℝ)*v₀ ≤ 2*H*β) (hH2 : 10^9*(u:ℝ)*T_u*v₀/(β*ρ₂) ≤ H) (hH3 : 4*(N₁+2*U₁+2) + 2*(10^60*(3*U₁+1)+U₁+10) + 100 < H) (hH4 : 20*(N₁+2*U₁+2) ≤ H)
    (hb1 : (2*(N₁+2*U₁+2) + 36*U₁ + 100 : ℝ) ≤ 0.1*b') (hb2 : (4*U₁+4 : ℝ) ≤ 0.001*β*H)
    -- units and roles
    {ι : Type} [Fintype ι] {U : USplit G A ι} {x₀ x₁ y₁ : ι} {su : Fin U₁ → ι} {Xs seed res : Finset ι} (ti : TIn U a₀ x far y sp T_u W x₀ x₁ y₁ su Xs seed res) (hne : far = true → ∃ i, Att4 U x far su i)
    (hsh_le : ((univ.filter fun i => (U.C i).length < T_u*(2*W+1)).card : ℝ) ≤ 10/10^6*H/T_u)
    {π₀ : ι → ℕ} (hπ : ∀ i j, uPar U i = some j → π₀ i % 2 = (π₀ j + (U.C j).length) % 2)
    {cut Na Cs Tl : Finset ι} {tp : ι → ι} {Ps Hs w₀ : ι → Prop} {Kc : Option ι → Finset ι} {κ : Bool}
    (ro : Rls (uPar U) (Att4 U x far su) Xs seed res (fun i => decide (π₀ i % 2 = 1)) x₁ Δt M B ⌈6*(X₁*b')⌉₊ k ω ω₂ c₄ (q*zt) H cut Na Cs Tl tp Ps Hs w₀ Kc κ)
    (hXs : (Xs.card : ℝ) ≤ zt*b'/2) :
    ∃ (rp : UnitRows G kP (kq4 j₀ ρ₂) U₁ T_u u v₀ 1 ε₃ β ρ₂ X₀ X₁ η BL N₁ W e b) (Xs' seed' res' Cs' Tl' : Finset rp.X) (π' : rp.X → ℕ) (tp' : rp.X → rp.X) (Ps' Hs' w₀' : rp.X → Prop) (Kc' : Option rp.X → Finset rp.X),
      Rdy rp x far y sp Δt M B k ω ω₂ c₄ q zt βF Xs' seed' res' Cs' Tl' π' tp' Ps' Hs' w₀' Kc' κ := by
  -- Contact values and spike labels
  obtain ⟨ct_u, hct_u, hct_bd⟩ := S.values U ti.tip.2.2
  have hp_lt_N : ∀ i : Fin U₁, p i < N := fun i => by
    obtain ⟨hyA, hya₀, hspA, hadj, _, hg_y⟩ := hsp i
    obtain ⟨γ, hγ_eq, hγ_rg⟩ := S.contact (y i) hyA hya₀ (sp i) hspA hadj
    have hmul : (2 * W + 1 : ℤ) * (γ - if σ then (H : ℤ) + p i else -1 - p i) = 0 := by linarith
    have hγ' : γ = if σ then (H : ℤ) + p i else -1 - p i := by
      rcases mul_eq_zero.1 hmul with h1 | h1
      · have := hsh.hW; omega
      · omega
    rw [hγ'] at hγ_rg
    cases σ <;> simp at hγ_rg <;> omega
  obtain ⟨c₀, x_sp, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, hsp7, hsp8⟩ :=
    spike_labels (X_st := 10^60 * (3 * U₁ + 1) + U₁ + 10) (N := N₁) (q := q_tip) hU₁ σ p hp
      (fun i => ⟨(hsp i).2.2.2.2.1, (hp_lt_N i).trans_le hN⟩) ⟨hq1, hq2⟩ (by omega) hH3
  let ct_sp : ℕ → ℤ := fun i =>
    if hi : i < U₁ then if σ then (H : ℤ) + p ⟨i, hi⟩ else -1 - p ⟨i, hi⟩ else 0
  have hsp2' : ∀ i (hi : i < U₁), (ct_sp i - x_sp i).natAbs + (2 * i + 2) = H := fun i hi => by
    simp only [ct_sp, dif_pos hi]; exact hsp2 i hi
  have hsu_ne : ∀ i : Fin U₁, su i ≠ x₀ := fun i he => by
    have h1 := (ti.spk i).2
    rw [he, ti.tip.1] at h1
    exact (hsp i).2.1 (Sum.inl.inj h1).symm
  have hsu_inj : Function.Injective su := fun i j he => by
    have h1 := (ti.spk i).1
    rw [he, (ti.spk j).1] at h1
    exact hspi (List.singleton_inj.1 h1).symm
  have hsu_ct : ∀ i : Fin U₁, ct_u (su i) = ct_sp i.1 := fun i => by
    have h1 := hct_u (su i) (y i) (hsu_ne i) (ti.spk i).2
    have h2 := (hsp i).2.2.2.2.2
    have hmul : (2 * W + 1 : ℤ) * (ct_u (su i) - if σ then (H : ℤ) + p i else -1 - p i) = 0 := by linarith
    have heq : ct_u (su i) = if σ then (H : ℤ) + p i else -1 - p i := by
      rcases mul_eq_zero.1 hmul with hW | h0
      · have := hsh.hW; omega
      · omega
    simpa only [ct_sp, dif_pos i.2] using heq
  -- Scale parameters and total length
  have hH_b : H ≤ 26 * u * b' := by
    have h1 : 2 * T' ≤ 6 * b' := by omega
    have h2 : 6 * b' ≤ 6 * u * b' := by
      calc 6 * b' = 6 * 1 * b' := by ring
        _ ≤ 6 * u * b' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (by omega))
    have h3 : 20 * u * b' + 6 * u * b' = 26 * u * b' := by ring
    omega
  have hHR_pos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hTu_pos : (0 : ℝ) < T_u := by exact_mod_cast (show 0 < T_u by omega)
  have hb'_pos : 0 < b' := by
    rcases Nat.eq_zero_or_pos b' with hb0 | hp'
    · subst hb0; simp at hH_b; omega
    · exact hp'
  have hH_le_26 : (H : ℝ) ≤ 26 * (u : ℝ) * b' := by exact_mod_cast hH_b
  obtain ⟨mJ, I, hI, hmJ1, hI_top, hJ_hi⟩ := exists_clog_mJ (U₁ := U₁) (H := H) (by omega) (by omega)
  have htot_eq_int : ∑ x : ι, ((U.C x).length : ℤ) = (H : ℤ) * (2 * W + 1) + 2 * e :=
    U.total S
  have htot_lo : H * (2 * W + 1) ≤ ∑ x : ι, (U.C x).length := by
    have hZ : ((H * (2 * W + 1) : ℕ) : ℤ) ≤ ((∑ x : ι, (U.C x).length : ℕ) : ℤ) := by
      push_cast; linarith only [htot_eq_int, hsh.he]
    exact_mod_cast hZ
  have htot_hi : ∑ x : ι, (U.C x).length ≤ (H + 1) * (2 * W + 1) := by
    have h2e : 2 * e ≤ (2 * W + 1 : ℤ) := by have := hsh.he'; have := hsh.he; omega
    have hZ : ((∑ x : ι, (U.C x).length : ℕ) : ℤ) ≤ (((H + 1) * (2 * W + 1) : ℕ) : ℤ) := by
      push_cast; linarith only [htot_eq_int, h2e]
    exact_mod_cast hZ
  -- Bundle count bound
  let K_bun : ℕ := ∑ j : Fin mJ, bn (kq4 j₀ ρ₂) X₀ X₁ (2 * U₁) b' j.1
  have hKb : (K_bun : ℝ) ≤ ρ₂ * H := by
    have hk0 : ∀ j, 0 ≤ kq4 j₀ ρ₂ j := fun j => by
      unfold kq4 tier; split_ifs <;> linarith only [hρ₂, hρ₂1]
    have hk20 : ∀ j, kq4 j₀ ρ₂ j ≤ 20 := fun j => by
      unfold kq4 tier; split_ifs <;> linarith only [hρ₂, hρ₂1]
    have h1 : (K_bun : ℝ) ≤ 80 * X₁ * b' := by
      dsimp only [K_bun]
      exact sum_bn_le_of (U := 2 * U₁) hk0 hk20 (by omega) hb'_pos hX₀ hX₁
    have hb'R : (0 : ℝ) ≤ b' := Nat.cast_nonneg b'
    have h2 : 80 * X₁ * b' ≤ ρ₂ * (20 * u * b') := by
      have hm := mul_le_mul_of_nonneg_right hX₁u hb'R
      have hnn : (0 : ℝ) ≤ ρ₂ * (u : ℝ) * b' := by positivity
      linarith only [hm, hb'R, hnn]
    have h3 : ((20 * u * b' : ℕ) : ℝ) ≤ H := by
      exact_mod_cast (show 20 * u * b' ≤ H by omega)
    push_cast at h3
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hρ₂.le))
  have hKbun_Tu : (K_bun : ℝ) ≤ (β / 800 : ℝ) * H / T_u := by
    refine hKb.trans ?_
    have h1 := mul_le_mul_of_nonneg_right hρ₂T hHR_pos.le
    have heq : β / (800 * (T_u : ℝ)) * H = (β / 800 : ℝ) * H / T_u := by ring
    linarith only [h1, heq]
  -- Dealing units into rows
  have hXexcl_card : ((cut ∪ (∅ ∪ Na)).card : ℝ) ≤ (ω + ω₂) * H := by
    have hc : (cut ∪ (∅ ∪ Na)).card ≤ cut.card + Na.card := by
      refine (card_union_le cut (∅ ∪ Na)).trans ?_
      rw [empty_union]
    have hcR : ((cut ∪ (∅ ∪ Na)).card : ℝ) ≤ (cut.card : ℝ) + Na.card := by exact_mod_cast hc
    linarith only [hcR, ro.cut_card, ro.na_card]
  have hXexcl_Tu : ((cut ∪ (∅ ∪ Na)).card : ℝ) ≤ 0.00002 * β * H / T_u := by
    have h1 := mul_le_mul_of_nonneg_right hω1 hHR_pos.le
    have heq : 0.00002 * β / (T_u : ℝ) * H = 0.00002 * β * H / T_u := by ring
    linarith only [hXexcl_card, h1, heq]
  have hXexcl_e : ((cut ∪ (∅ ∪ Na)).card : ℝ) ≤ 0.01 * ε₃ * H := by
    have h1 := mul_le_mul_of_nonneg_right hω2 hHR_pos.le
    linarith only [hXexcl_card, h1]
  have hpc_excl : ∀ t, (univ.filter fun i : ι => i ∉ cut ∪ (∅ ∪ Na) ∧ tp i = t).card ≤ M := fun t => by
    refine (card_le_card fun i hi => ?_).trans (ro.comp t)
    obtain ⟨_, hnot, htp⟩ := mem_filter.1 hi
    rw [mem_union, mem_union] at hnot
    exact mem_filter.2 ⟨mem_univ _, fun hc => hnot (.inl hc), fun hn => hnot (.inr (.inr hn)), htp⟩
  have htot3 : (ε₃ / 10 : ℝ) * H ≤ (univ.filter fun i : ι => i ∈ Tl).card := by
    have hf_eq : (univ.filter fun i : ι => i ∈ Tl) = Tl := by ext i; simp
    rw [hf_eq]
    have h1 := mul_le_mul_of_nonneg_right hε4 hHR_pos.le
    linarith only [h1, ro.tl_card]
  obtain ⟨D⟩ := deal_units (fun i : ι => (U.C i).length) tp (cut ∪ (∅ ∪ Na)) (fun i => i ∈ Tl)
    (T_u := T_u) (u := u) (v₀ := v₀) (H := H) (W := W) (b' := b') (K_bun := K_bun) (M_cut := M)
    (ε₃ := ε₃) (β := β)
    hTu (by have := hsh.hW; omega) hu hβ hβ1 (by omega) hv1 hH1 hH_b ti.len hsh_le
    htot_lo htot_hi hpc_excl hXexcl_Tu hM1 hM2 hM3
    x₀ ti.tip.2.1 (mem_union_left _ (ro.seed ti.sd.1)) hKbun_Tu (by convert htot3) hXexcl_e hε0.le
  -- Assemble `rows4` and `Rdy`
  have hcon_cut : ∀ x' a, U.up x' = .inl a → x' ∉ cut → (U.C x').length = 1 ∧ ∀ y', U.up y' = .inr x' → y' ∉ cut := fun x' a hup hnc => by
    have hatt : Att4 U x far su x' := Classical.byContradiction fun hna =>
      hnc (ro.seed (ti.sd.2.2.2.1 x' a hup hna))
    exact ⟨ti.att x' hatt, fun y' hyx hyc => ro.att_cut x' hnc hatt y' hyc (uPar_some.2 hyx)⟩
  have hNa_deg : ∀ y' ∈ Na, (U.C y').length = 1 → (univ.filter fun x' => U.up x' = .inr y' ∧ x' ∉ Na).card ≤ 1 := fun y' hy _ => by
    have heq : (univ.filter fun x' => U.up x' = .inr y' ∧ x' ∉ Na) =
        univ.filter fun x' => uPar U x' = some y' ∧ x' ∉ Na := by
      ext x'; simp only [mem_filter, mem_univ, true_and, uPar_some]
    rw [heq]; exact ro.na_kids y' hy
  have hTc : ∀ x', x' ∈ Tl → (U.C x').length = 1 ∧ ∀ y', U.up y' = .inr x' → y' ∉ Tl := fun x' hx' => by
    obtain ⟨_, _, hrole⟩ := ro.tl x' hx'
    refine ⟨?_, fun y' hyx => ro.tl_top x' hx' y' (uPar_some.2 hyx)⟩
    rcases hrole with hatt | ⟨y', hy', hup, _⟩
    · exact ti.att x' hatt
    · exact (ti.xs y' hy').2.1 x' (uPar_some.1 hup)
  have hcut1 : (cut.card : ℝ) ≤ 0.001 * β * H :=
    ro.cut_card.trans (mul_le_mul_of_nonneg_right hω3 hHR_pos.le)
  have hcut_b' : (cut.card : ℝ) ≤ 26 * u * ω₂ * b' := by
    have h1 := mul_le_mul_of_nonneg_left hH_le_26 hω₂0
    linarith only [ro.cut_card, h1]
  have hcut2 : (cut.card : ℝ) ≤ η * b' / 40 := by
    have h1 := mul_le_mul_of_nonneg_right hω4 (Nat.cast_nonneg (α := ℝ) b')
    linarith only [hcut_b', h1]
  have hcut3 : (cut.card : ℝ) ≤ ρ₂ * b' / 10^10 := by
    have h1 := mul_le_mul_of_nonneg_right hω5 (Nat.cast_nonneg (α := ℝ) b')
    linarith only [hcut_b', h1]
  let rp : UnitRows G kP (kq4 j₀ ρ₂) U₁ T_u u v₀ 1 ε₃ β ρ₂ X₀ X₁ η BL N₁ W e b :=
    rows4 (kq := kq4 j₀ ρ₂) (U₁ := U₁) (T_u := T_u) (u := u) (v₀ := v₀) (Δ := 1) (B_lay := BL) (N₁ := N₁) (W := W)
      (ε₃ := ε₃) (β := β) (ρ₂ := ρ₂) (X₀ := X₀) (X₁ := X₁) (η := η) (e := e) (b := b)
      S U x₀ ct_u ti.tip.1 ti.tip.2.1 hct_u hct_bd ti.len ti.one
      c₀ x_sp ct_sp su (fun i => by rw [(ti.spk i).1]; rfl) hsu_inj
      (fun i => ⟨y i, (hsp i).1, (hsp i).2.1, (ti.spk i).2⟩) hsu_ct hsu_ne
      cut Na tp (ro.seed ti.sd.1) (fun i => ro.seed (ti.sd.2.1 i)) hcon_cut
      (fun x' i h => ro.seed (ti.sd.2.2.1 x' i h))
      ro.tight ro.tp_eq ro.na_cut hNa_deg (fun i => i ∈ Tl) hTc D
      x₁ y₁ ⟨ti.leaf.1, ti.leaf.2.1, ti.leaf.2.2.1, ro.na_cut x₁ ro.x₁_na, ro.x₁_na⟩
      ⟨hI, hmJ1, hI_top, hJ_hi⟩ ⟨hBL, hT2, by omega, hHb⟩
      ⟨by omega, by omega, hH4, by omega⟩
      ⟨hsp1, hsp2', hsp3, hsp4, hsp5, hsp6, hsp7, hsp8⟩
      hcut1 hcut2 hcut3 hKb hN hH2 hb1 hb2
  refine ⟨rp, Xs, seed, res, Cs, Tl, π₀, tp, Ps, Hs, w₀, Kc, ?_⟩
  refine
    { ti := ti
      ne := hne
      par := hπ
      ro := ro
      fa := rfl
      tc := fun _ h => h
      con := fun hf => ?_
      q1 := hq1
      q2 := hq2
      t3 := hT3
      bb := hBb
      cF := ?_
      xs := hXs }
  · obtain ⟨hσf, hyx, hpeq⟩ := hfar hf
    let i₀ : Fin U₁ := ⟨0, by omega⟩
    refine ⟨p i₀, by have := hp_lt_N i₀; omega, fun i hi => ?_, fun i hai => ?_⟩
    · show ct_sp i = -1 - (p i₀ : ℤ)
      simp only [ct_sp, dif_pos hi, hσf, Bool.false_eq_true, if_false]
      congr 1; exact congrArg (Nat.cast (R := ℤ)) (hpeq ⟨i, hi⟩ i₀)
    · have hup : U.up i = .inl x := hai.2.1
      have hne_x0 : i ≠ x₀ := fun he => by
        have h1 : U.up x₀ = .inl x := he ▸ hup
        rw [ti.tip.1] at h1
        have h2 := (hsp i₀).2.1
        rw [hyx i₀] at h2
        exact h2 (Sum.inl.inj h1).symm
      have h1 := hct_u i x hne_x0 hup
      have h2 := (hsp i₀).2.2.2.2.2
      simp only [hyx i₀, hσf, Bool.false_eq_true, if_false] at h2
      have hmul : (2 * (W : ℤ) + 1) * (ct_u i - (-1 - (p i₀ : ℤ))) = 0 := by linarith
      show ct_u i = -1 - (p i₀ : ℤ)
      rcases mul_eq_zero.1 hmul with hW | h0
      · have := hsh.hW; omega
      · omega
  · show 2 * (cut.card : ℝ) ≤ βF * (b' : ℝ)
    have h1 := mul_le_mul_of_nonneg_left hcut_b' (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_right hω6 (Nat.cast_nonneg (α := ℝ) b')
    linarith only [h1, h2]

end LargeTrees.LongChains
