import LargeTrees.LongChains.Class3.Layout
import LargeTrees.LongChains.Layout.ForcedPartReady

/-!
# Class 3: finishing a single tree from `Class3Pack` via `lay3` and `USplit.graceful`
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 1600000 in
/-- Given a `Class3Pack` for a tree `G` and the instantiated `lay3` continuation, `G` is graceful. -/
theorem class3_finish {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {U₁ T_u L n₁ Zb kB v₀ W_row u r : ℕ} {s ρ β ρ₂ X₀ X₁ η c_row zt : ℝ} {j₀ B_lay N₁ Δ_sp : ℕ}
    (hU₁ : 2 ≤ U₁) (hL : L = 108000 * 1022) (hn₁ : n₁ = 500 + 14 + 14 * L)
    (hu : 0 < u) (hs1 : s ≤ 1) (hβ0 : 0 < β) (hsβ : β ≤ s / 10^30)
    (hρ₂0 : 0 < ρ₂) (hρ₂β : ρ₂ ≤ β / 1000) (hbu : 3 ≤ β * u)
    (hr_u : 160 * u ≤ r)
    (hWr_J : 3 * Fintype.card (fkb 1000).J ≤ W_row)
    (hWr_pos : 0 < W_row)
    (hr_card : 2 * W_row + 9 * W_row^2 + (4 * v₀) * (Fintype.card (SV 500 L) + (Fintype.card (SL 500 L) + 1)) ≤ r)
    (hc_st : 10 * (2 * 2^L)^(4 * v₀) ≤ c_row)
    (hlay_b : ∀ {b' T' H I mJ N m' G₀ X' X₂ y₂ L' g : ℕ} {θ a₀ D_sh lam Vs : ℝ},
      B_lay ≤ b' → 2 * b' ≤ T' → T' ≤ 3 * b' → 20 * u * b' + 2 * T' = H → I + 2 * U₁ = H →
      1 ≤ mJ → I ≤ 2^(mJ - 1) * (2 * U₁) → 2^mJ * (2 * U₁) ≤ 4 * H → 20 * N ≤ H → L' = 108000 * 1022 →
      ∀ {X R Γ Ix J₀ St : Type} [Fintype X] [Fintype R] [Fintype Γ] [Fintype Ix] [Fintype J₀] [Fintype St]
        {F : UF X}
        {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (bn (k3 j₀ ρ₂) X₀ X₁ (2 * U₁) b' j)) (fkb 1000).J}
        {T : Tlt X} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {jv : F.P → J₀} {sn : Ix → Bool → St}
        (hLpos : 0 < L') {Z : Bulk R J₀ (EM J₀) St}, Z = Y.bulk T ctr jv sn 500 hLpos →
      1 / (2 * 10^14) ≤ θ → θ ≤ 1 / 10^14 →
      ((2 * g : ℕ) : ℝ) * θ = 28 * L' * Fintype.card Z.An →
      (Fintype.card Z.An : ℝ) = a₀ * (20 * u * b') →
      (Fintype.card Z.Ed : ℝ) = D_sh * (20 * u * b') →
      (Z.nl : ℝ) = lam * (20 * u * b') →
      (Fintype.card (Z.V 1) : ℝ) = Vs * (20 * u * b') →
      2 / 10^28 * s ≤ a₀ + β / 100 → a₀ + ρ₂ ≤ 2 / 10^28 * s →
      1 - 1000 * a₀ ≤ lam + 14 * L' * a₀ → lam + 14 * L' * a₀ + 517 * a₀ ≤ 1 - β / 2 →
      1 - 1000 * a₀ ≤ D_sh + 14 * L' * a₀ → D_sh + 14 * L' * a₀ + 517.5 * a₀ ≤ 1 - β / 2 →
      Vs ≤ 2 / 10^4 →
      (Fintype.card R : ℝ) ≤ r * b' → 10 * (2 * 2^L')^Fintype.card St ≤ c_row →
      Fintype.card J₀ + (Fintype.card J₀ + (Fintype.card (EM J₀) +
        Fintype.card St * (Fintype.card (SV 500 L') + (Fintype.card (SL 500 L') + 1)))) ≤ r →
      β / 5 * H ≤ m' → m' ≤ β / 4 * H → G₀ ≤ 2 * β * H →
      1 / 10^28 * s * H ≤ Fintype.card Ix + ρ * H / 24 →
      (Fintype.card Ix : ℝ) ≤ 1 / 10^28 * s * H + ρ * H / 48 →
      10^60 * (3 * (U₁ : ℝ) + 1) + U₁ + 1 ≤ X' →
      ∑ x, F.len x = H →
      (∀ x c, F.up x = some (.inl c) → (c < 0 ∨ (H : ℤ) ≤ c) ∧ -(N : ℤ) ≤ c ∧ c ≤ H + N) →
      Gads ctr sd → Y.Ok F ctr sd → T.Ok Y F ctr sd → Y.n₁ = 500 + 14 + 14 * L' →
      ∀ {cu : (j : Fin mJ) × Fin (bn (k3 j₀ ρ₂) X₀ X₁ (2 * U₁) b' j) → FkC → X}
        {pu : (j : Fin mJ) × Fin (bn (k3 j₀ ρ₂) X₀ X₁ (2 * U₁) b' j) → X}
        {po : (j : Fin mJ) × Fin (bn (k3 j₀ ρ₂) X₀ X₁ (2 * U₁) b' j) → ℕ}, Y.Fo F cu pu po →
      ∀ {rp : ℕ → X × ℕ} {hh : Ix → X} {cr : Ix → R} {γ₀ : Γ},
        Y.Rl F ctr sd (fkb 1000).bun (boV F (fkb 1000) cu pu po) rp m' hh cr γ₀ kB →
      Nam Y F jv →
      (∀ x x' c i i' e e', Y.base x = some c → Y.base x' = some c → Y.zk x = some i → Y.zk x' = some i' →
        sn i e = sn i' e' → i = i' ∧ e = e') →
      (∀ β, (univ.filter fun x => T.tq x ∧ Y.hf x = β).card = g) →
      (∀ β, (univ.filter fun x => T.tl x ∧ Y.hf x = β).card = g) →
      (∀ c, (univ.filter fun v : F.P => Y.base v.1 = some c).card ≤ W_row) →
      3 * Fintype.card (fkb 1000).J ≤ W_row →
      (univ.filter fun v : F.P => Y.st v = .g).card ≤ G₀ →
      ∀ {S₀ : Finset F.P}, S₀ = (univ.filter fun v => Y.st v = .z) →
      ∀ {q₀ : F.P → ℕ} {y₀ o : ℕ} {Y₁ Y₂ Z₂ : Finset ℕ},
        Y.st (F.pk F.x₀ 0) = .z → 1 < F.len F.x₀ →
        Fst H U₁ X' X₂ y₀ o Y₁ Y₂ Z₂ F.la F.lb S₀ q₀ →
        Y₁.card ≤ 3 * U₁ → Y₂.card + 2 * Z₂.card ≤ y₂ →
        b' ≤ 4 * X₂ → 6 * X₂ + 2 ≤ T' → (y₂ : ℝ) ≤ η * b' → (S₀.card : ℝ) ≤ β / 10 * H →
        (∀ γ, ctr γ ∈ S₀ → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H) →
        Cts u b' T' H (conF F.la F.lb (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV 500 L')) × Option Bool)) S₀ q₀)
          (fun _ => none) (ρ₂ / 10^9) c_row zt →
      ∃ q, Full H F.la F.lb q ∧ (∀ v ∈ S₀, q v = q₀ v) ∧
        ∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H)
    (P : Class3Pack G U₁ T_u L n₁ Zb kB v₀ W_row u s ρ β ρ₂ X₀ X₁ η j₀ B_lay c_row zt N₁ Δ_sp) :
    Graceful G := by
  letI : Fintype P.X := P.fX
  letI : Fintype P.A_ty := P.fA
  let K := fkb 1000
  have hK : K.Ok 1200 := fkb_ok (by norm_num)
  have hLpos : 0 < L := by rw [hL]; norm_num
  let F := P.U.uf P.ln P.hpos P.x₀ P.ct_u
  have eB : Fintype.card (Fin P.K_bun) = Fintype.card ((j : Fin P.mJ) × Fin (bn (k3 j₀ ρ₂) X₀ X₁ (2 * U₁) P.b' j)) := by
    rw [Fintype.card_fin, Fintype.card_sigma, P.hKbun_eq]
    exact sum_congr rfl fun j _ => (Fintype.card_fin _).symm
  let eqB : ((j : Fin P.mJ) × Fin (bn (k3 j₀ ρ₂) X₀ X₁ (2 * U₁) P.b' j)) ≃ Fin P.K_bun :=
    Fintype.equivOfCardEq eB.symm
  let D : Dsg F (Fin P.K_rows) (Nk P.K_rows P.v lamN aN P.nB P.A_ty × Bool) (Fin P.Ix_n)
      ((j : Fin P.mJ) × Fin (bn (k3 j₀ ρ₂) X₀ X₁ (2 * U₁) P.b' j)) FkC :=
    { Zb := P.D.Zb
      n₁ := P.D.n₁
      lg := P.D.lg
      base := P.D.base
      hf := P.D.hf
      fz := P.D.fz
      su := P.D.su
      cu := fun r => P.D.cu (eqB r)
      pu := fun r => P.D.pu (eqB r)
      mn := P.D.mn
      ho := P.D.ho
      ce := P.D.ce
      rp := P.D.rp
      zk := P.D.zk
      tl := P.D.tl
      tq := P.D.tq
      dp := P.D.dp }
  have hcu_eq : ∀ z, (∃ r c, z = D.cu r c) ↔ (∃ r c, z = P.D.cu r c) := fun z =>
    ⟨fun ⟨r, c, h⟩ => ⟨eqB r, c, h⟩, fun ⟨r, c, h⟩ => ⟨eqB.symm r, c, by
      show z = P.D.cu (eqB (eqB.symm r)) c; rwa [eqB.apply_symm_apply]⟩⟩
  have hpu_eq : ∀ z, (∃ r, z = D.pu r) ↔ (∃ r, z = P.D.pu r) := fun z =>
    ⟨fun ⟨r, h⟩ => ⟨eqB r, h⟩, fun ⟨r, h⟩ => ⟨eqB.symm r, by
      show z = P.D.pu (eqB (eqB.symm r)); rwa [eqB.apply_symm_apply]⟩⟩
  have gk_iff : ∀ z, D.gk U₁ P.c₀ z ↔ P.D.gk U₁ P.c₀ z := fun z =>
    ⟨fun ⟨hb, hor⟩ => ⟨hb, hor.imp id fun ⟨f1, f2, f3⟩ => ⟨f1, f2, fun r' c' => by
        have h := f3 (eqB.symm r') c'
        change z ≠ P.D.cu (eqB (eqB.symm r')) c' at h
        rwa [eqB.apply_symm_apply] at h⟩⟩,
     fun ⟨hb, hor⟩ => ⟨hb, hor.imp id fun ⟨f1, f2, f3⟩ => ⟨f1, f2, fun r' c' => f3 (eqB r') c'⟩⟩⟩
  have hctr : ∀ γ : D.G, D.ctr γ = P.D.ctr γ := fun γ => by cases γ <;> rfl
  have hhd : ∀ γ : D.G, D.hd γ → P.D.hd γ := fun γ h e => h (by rw [hctr γ]; exact (hcu_eq _).2 e)
  have ok : D.Ok K U₁ P.c₀ P.m' P.ct_sp kB :=
    { z4 := P.ok.z4
      ll := P.ok.ll
      ls := P.ok.ls
      x0 := P.ok.x0
      lnk := P.ok.lnk
      con3 := P.ok.con3
      fz1 := fun x hx => by
        obtain ⟨a, b, c, d⟩ := P.ok.fz1 x hx
        exact ⟨a, b, fun r => c (eqB r), d⟩
      su1 := fun i hi => by
        obtain ⟨a, b, c, d, e⟩ := P.ok.su1 i hi
        exact ⟨a, b, c, d, fun r => e (eqB r)⟩
      su2 := P.ok.su2
      cu1 := fun r c => P.ok.cu1 (eqB r) c
      cu2 := fun r r' c c' h => let ⟨h1, h2⟩ := P.ok.cu2 (eqB r) (eqB r') c c' h; ⟨eqB.injective h1, h2⟩
      pu1 := fun r => P.ok.pu1 (eqB r)
      pu2 := fun r r' h => eqB.injective (P.ok.pu2 (eqB r) (eqB r') h)
      be := fun r e => P.ok.be (eqB r) e
      bu := fun r r' c c' h => let ⟨h1, h2⟩ := P.ok.bu (eqB r) (eqB r') c c' h; ⟨eqB.injective h1, h2⟩
      bg := fun x y hup r c => by
        obtain ⟨h1, h2⟩ := P.ok.bg x y hup (eqB r) c
        exact ⟨fun hx => (h1 hx).imp (hcu_eq y).2 (gk_iff y).2,
          fun hy => (h2 hy).imp (hcu_eq x).2 (gk_iff x).2⟩
      sm := P.ok.sm
      tight := P.ok.tight
      kid := fun y hy T hT =>
        P.ok.kid y ((gk_iff y).1 hy) T fun x hx => ⟨(hT x hx).1, fun h => (hT x hx).2 ((gk_iff x).2 h)⟩
      ho1 := fun γ h => P.ok.ho1 γ (hhd γ h)
      ho2 := fun γ γ' h h' => P.ok.ho2 γ γ' (hhd γ h) (hhd γ' h')
      ce1 := P.ok.ce1
      ce2 := P.ok.ce2
      hc := fun γ l h => P.ok.hc γ l (hhd γ h)
      rp1 := P.ok.rp1
      rp2 := P.ok.rp2
      rh := fun k hk => ⟨fun γ h => (P.ok.rh k hk).1 γ (hhd γ h), (P.ok.rh k hk).2⟩
      hm := P.ok.hm
      hn := fun v hb h => P.ok.hn v hb (hhd (.inl v) h)
      hx := P.ok.hx
      lm := P.ok.lm
      tl3 := P.ok.tl3
      tq1 := P.ok.tq1
      dp1 := P.ok.dp1
      zk1 := P.ok.zk1
      zk2 := P.ok.zk2 }
  have net : D.Net P.σ P.τ P.φ P.ps P.ru := ⟨P.net.inj, P.net.lg, P.net.c, P.net.h⟩
  have hhd_iff : ∀ γ : D.G, D.hd γ ↔ P.D.hd γ := fun γ =>
    not_congr (by rw [hctr γ]; exact hcu_eq _)
  have hsd_eq : ∀ (γ : D.G) (σ : Bool), D.sd K γ σ = P.D.sd K γ σ := fun γ σ => by
    unfold Dsg.sd
    by_cases h : ∃ r c, (D.ctr γ).1 = D.cu r c
    · have h' : ∃ r c, (P.D.ctr γ).1 = P.D.cu r c := by rw [← hctr γ]; exact (hcu_eq _).1 h
      rw [dif_pos h, dif_pos h']
      obtain ⟨c₁, hc₁⟩ := h.choose_spec
      obtain ⟨c₂, hc₂⟩ := h'.choose_spec
      have hce : P.D.cu (eqB h.choose) c₁ = P.D.cu h'.choose c₂ := by
        calc P.D.cu (eqB h.choose) c₁ = D.cu h.choose c₁ := rfl
          _ = (D.ctr γ).1 := hc₁.symm
          _ = (P.D.ctr γ).1 := congrArg Sigma.fst (hctr γ)
          _ = P.D.cu h'.choose c₂ := hc₂
      obtain ⟨hr, hc⟩ := P.ok.cu2 _ _ _ _ hce
      have hch1 : h.choose_spec.choose = c₁ := (P.ok.cu2 _ _ _ _ (h.choose_spec.choose_spec.symm.trans hc₁)).2
      have hch2 : h'.choose_spec.choose = c₂ := (P.ok.cu2 _ _ _ _ (h'.choose_spec.choose_spec.symm.trans hc₂)).2
      exact congrArg₂ F.pk (congrArg P.D.pu hr) (congrArg (fun c => 8 * P.D.Zb + 1 + K.fl (c, σ)) (hch1.trans (hc.trans hch2.symm)))
    · have h' : ¬ ∃ r c, (P.D.ctr γ).1 = P.D.cu r c := fun e => h (by rw [hctr γ]; exact (hcu_eq _).2 e)
      rw [dif_neg h, dif_neg h']
      have hmg : D.mg γ ↔ P.D.mg γ := by cases γ <;> rfl
      have hho : D.ho γ = P.D.ho γ := by cases γ <;> rfl
      have hep : D.ep γ = P.D.ep γ := by
        unfold Dsg.ep; rw [hctr γ, hho]
        by_cases hm : D.mg γ
        · rw [if_pos hm, if_pos (hmg.1 hm)]
        · rw [if_neg hm, if_neg (fun hp => hm (hmg.2 hp))]
      rw [hho, hep]
  have hZp_iff : ∀ v : F.P, D.Zp K U₁ P.c₀ v ↔ P.D.Zp K U₁ P.c₀ v := fun v => by
    unfold Dsg.Zp Dsg.Zs
    have hsk : ∀ x, D.sk U₁ P.c₀ x ↔ P.D.sk U₁ P.c₀ x := fun _ => Iff.rfl
    constructor
    · rintro ((rfl | h | ⟨γ, hs, rfl | ⟨σ, rfl⟩⟩) | ⟨γ, hf, rfl | ⟨σ, rfl⟩⟩)
      · exact .inl (.inl rfl)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr ⟨γ, by rwa [← hctr γ], .inl (hctr γ)⟩))
      · exact .inl (.inr (.inr ⟨γ, by rwa [← hctr γ], .inr ⟨σ, hsd_eq γ σ⟩⟩))
      · exact .inr ⟨γ, by rwa [← hctr γ], .inl (hctr γ)⟩
      · exact .inr ⟨γ, by rwa [← hctr γ], .inr ⟨σ, hsd_eq γ σ⟩⟩
    · rintro ((rfl | h | ⟨γ, hs, rfl | ⟨σ, rfl⟩⟩) | ⟨γ, hf, rfl | ⟨σ, rfl⟩⟩)
      · exact .inl (.inl rfl)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr ⟨γ, by rwa [hctr γ], .inl (hctr γ).symm⟩))
      · exact .inl (.inr (.inr ⟨γ, by rwa [hctr γ], .inr ⟨σ, (hsd_eq γ σ).symm⟩⟩))
      · exact .inr ⟨γ, by rwa [hctr γ], .inl (hctr γ).symm⟩
      · exact .inr ⟨γ, by rwa [hctr γ], .inr ⟨σ, (hsd_eq γ σ).symm⟩⟩
  have hhd_mg : ∀ γ : P.D.G, P.D.mg γ → P.D.hd γ := fun γ hm ⟨r, c, he⟩ => by
    have hcu := (P.ok.cu1 r c).2.2
    rcases γ with v | l
    · exact hm (by change v.1.1 = P.D.cu r c at he; change P.D.base v.1.1 ≠ none at hm; rw [he] at hm; exact absurd hcu hm)
    · obtain ⟨c', hc', _, _⟩ := P.ok.lm l hm
      have : P.D.base (P.D.cu r c) = some c' := (congrArg P.D.base he).symm.trans hc'
      rw [hcu] at this; cases this
  have hbk_eq : ∀ x z, D.bk P.m' x z = P.D.bk P.m' x z := fun x z => by
    unfold Dsg.bk
    have hmg : ∀ γ : D.G, D.mg γ ↔ P.D.mg γ := fun γ => by cases γ <;> rfl
    have hho : ∀ γ : D.G, D.ho γ = P.D.ho γ := fun γ => by cases γ <;> rfl
    by_cases h1 : ∃ γ : D.G, D.mg γ ∧ D.ho γ = (x, z)
    · have h1' : ∃ γ : P.D.G, P.D.mg γ ∧ P.D.ho γ = (x, z) := let ⟨γ, hm, hh⟩ := h1; ⟨γ, (hmg γ).1 hm, by rw [← hho γ]; exact hh⟩
      rw [dif_pos h1, dif_pos h1']
      obtain ⟨hm1, hh1⟩ := h1.choose_spec
      obtain ⟨hm2, hh2⟩ := h1'.choose_spec
      have hho1 : P.D.ho h1.choose = P.D.ho h1'.choose := (hho h1.choose).symm.trans (hh1.trans hh2.symm)
      have heq := P.ok.ho2 h1.choose h1'.choose (hhd_mg _ ((hmg _).1 hm1)) (hhd_mg _ hm2) hho1
      exact congrArg Bk.sd heq
    · have h1' : ¬ ∃ γ : P.D.G, P.D.mg γ ∧ P.D.ho γ = (x, z) := fun ⟨γ, hm, hh⟩ => h1 ⟨γ, (hmg γ).2 hm, by rw [hho γ]; exact hh⟩
      rw [dif_neg h1, dif_neg h1']
      have hgr : ((∃ γ : D.G, ¬ D.mg γ ∧ D.hd γ ∧ D.ho γ = (x, z)) ∨ ∃ l, ¬ D.mn l ∧ D.ce l = (x, z)) ↔
          ((∃ γ : P.D.G, ¬ P.D.mg γ ∧ P.D.hd γ ∧ P.D.ho γ = (x, z)) ∨ ∃ l, ¬ P.D.mn l ∧ P.D.ce l = (x, z)) := by
        refine or_congr ?_ Iff.rfl
        constructor
        · rintro ⟨γ, hnm, hh, hho'⟩; exact ⟨γ, fun hm => hnm ((hmg γ).2 hm), (hhd_iff γ).1 hh, by rw [← hho γ]; exact hho'⟩
        · rintro ⟨γ, hnm, hh, hho'⟩; exact ⟨γ, fun hm => hnm ((hmg γ).1 hm), (hhd_iff γ).2 hh, by rw [hho γ]; exact hho'⟩
      by_cases h2 : (∃ γ : D.G, ¬ D.mg γ ∧ D.hd γ ∧ D.ho γ = (x, z)) ∨ ∃ l, ¬ D.mn l ∧ D.ce l = (x, z)
      · rw [if_pos h2, if_pos (hgr.1 h2)]
      · rw [if_neg h2, if_neg (fun h => h2 (hgr.2 h))]
  let Y := D.lay K U₁ P.c₀ P.m'
  let Y0 := P.D.lay K U₁ P.c₀ P.m'
  have hzs_eq : ∀ c o k,
      (Y.zs c o k = .g ↔ Y0.zs c o k = .g) ∧ (Y.zs c o k = .z ↔ Y0.zs c o k = .z) ∧
      ((∃ r i σ, Y.zs c o k = .b r i σ) ↔ (∃ r i σ, Y0.zs c o k = .b r i σ)) ∧
      (∀ c', Y.zs c o k = .m c' ↔ Y0.zs c o k = .m c') := fun c o k => by
    unfold Lay.zs; cases o
    · exact ⟨by simp, by simp, by simp, fun _ => by simp⟩
    · dsimp only [Y, Y0, Dsg.lay]
      split_ifs <;> exact ⟨by simp, by simp, by simp, fun _ => by simp⟩
  have hst_eq : ∀ (p : F.P),
      (Y.st p = .g ↔ Y0.st p = .g) ∧ (Y.st p = .z ↔ Y0.st p = .z) ∧
      ((∃ r i σ, Y.st p = .b r i σ) ↔ (∃ r i σ, Y0.st p = .b r i σ)) ∧
      (∀ c, Y.st p = .m c ↔ Y0.st p = .m c) := fun p => by
    unfold Lay.st
    rcases hb : D.base p.1 with _ | c
    · have hb0 : P.D.base p.1 = none := hb
      rw [Lay.sa_none hb, Lay.sa_none hb0]
      dsimp only [Y, Y0, Dsg.lay, Dsg.sp]
      have h1 := hcu_eq p.1; have h3 := hZp_iff (F.pk p.1 p.2.1)
      by_cases c1 : ∃ r c', p.1 = D.cu r c'
      · rw [dif_pos c1, dif_pos (h1.1 c1)]; simp
      · rw [dif_neg c1, dif_neg (fun e => c1 (h1.2 e))]
        by_cases c2 : ∃ r, p.1 = D.pu r ∧ 8 * D.Zb + 1 ≤ p.2.1 ∧ p.2.1 < 8 * D.Zb + 1 + K.n
        · have c2' : ∃ r, p.1 = P.D.pu r ∧ 8 * P.D.Zb + 1 ≤ p.2.1 ∧ p.2.1 < 8 * P.D.Zb + 1 + K.n :=
            let ⟨r, a, b, c⟩ := c2; ⟨eqB r, a, b, c⟩
          rw [dif_pos c2, dif_pos c2']; simp
        · have c2' : ¬ ∃ r, p.1 = P.D.pu r ∧ 8 * P.D.Zb + 1 ≤ p.2.1 ∧ p.2.1 < 8 * P.D.Zb + 1 + K.n :=
            fun ⟨r, a, b, c⟩ => c2 ⟨eqB.symm r, by show p.1 = P.D.pu (eqB (eqB.symm r)); rwa [eqB.apply_symm_apply], b, c⟩
          rw [dif_neg c2, dif_neg c2']
          by_cases c3 : D.Zp K U₁ P.c₀ (F.pk p.1 p.2.1)
          · rw [if_pos c3, if_pos (h3.1 c3)]; simp
          · rw [if_neg c3, if_neg (fun e => c3 (h3.2 e))]; simp
    · have hb0 : P.D.base p.1 = some c := hb
      by_cases hk : p.2.1 < 8 * D.Zb
      · rw [Lay.sa_blk (Y := Y) hb (show p.2.1 < 8 * Y.Zb from hk),
            Lay.sa_blk (Y := Y0) hb0 (show p.2.1 < 8 * Y0.Zb from hk)]
        rw [show Y.bk = D.bk P.m' from rfl, show Y0.bk = P.D.bk P.m' from rfl, hbk_eq p.1 (p.2.1 / 8)]
        cases P.D.bk P.m' p.1 (p.2.1 / 8) with
        | sd γ =>
          have hep : Y.ep γ = Y0.ep γ := by
            change D.ep γ = P.D.ep γ
            unfold Dsg.ep
            rw [hctr γ, show D.ho γ = P.D.ho γ by cases γ <;> rfl]
            have hmg : D.mg γ ↔ P.D.mg γ := by cases γ <;> rfl
            by_cases hm : D.mg γ
            · rw [if_pos hm, if_pos (hmg.1 hm)]
            · rw [if_neg hm, if_neg (fun hp => hm (hmg.2 hp))]
          dsimp only [Lay.bs]
          rw [show Y.ep γ = Y0.ep γ from hep]
          split_ifs <;> simp
        | pl => dsimp only [Lay.bs]; simp
        | gr => dsimp only [Lay.bs]; simp
        | re _ => dsimp only [Lay.bs]; split_ifs <;> simp
      · unfold Lay.sa
        rw [show Y.base p.1 = some c from hb, show Y0.base p.1 = some c from hb0]
        simp only [if_neg (show ¬ p.2.1 < 8 * Y.Zb from hk), if_neg (show ¬ p.2.1 < 8 * Y0.Zb from hk)]
        exact hzs_eq c (D.zk p.1) (p.2.1 - 8 * D.Zb)
  have hst_g : ∀ p : F.P, Y.st p = .g ↔ Y0.st p = .g := fun p => (hst_eq p).1
  have hst_z : ∀ p : F.P, Y.st p = .z ↔ Y0.st p = .z := fun p => (hst_eq p).2.1
  have hst_b : ∀ p : F.P, (∃ r i σ, Y.st p = .b r i σ) ↔ (∃ r i σ, Y0.st p = .b r i σ) := fun p => (hst_eq p).2.2.1
  have hst_m : ∀ p c, Y.st p = .m c ↔ Y0.st p = .m c := fun p => (hst_eq p).2.2.2
  have hG0_eq : (univ.filter fun p : F.P => Y.st p = .g).card = (univ.filter fun p : F.P => Y0.st p = .g).card :=
    congrArg card (by ext p; simp only [mem_filter, mem_univ, true_and, hst_g p])
  have hS0_eq : (univ.filter fun p : F.P => Y.st p = .z).card = (univ.filter fun p : F.P => Y0.st p = .z).card :=
    congrArg card (by ext p; simp only [mem_filter, mem_univ, true_and, hst_z p])
  have hBtot_eq : (univ.filter fun p : F.P => ∃ r i σ, Y.st p = .b r i σ).card =
      (univ.filter fun p : F.P => ∃ r i σ, Y0.st p = .b r i σ).card :=
    congrArg card (by ext p; simp only [mem_filter, mem_univ, true_and, hst_b p])
  have hG0_le : ((univ.filter fun p : F.P => Y.st p = .g).card : ℝ) ≤ 2 * β * P.H := by
    rw [hG0_eq]; exact P.h_G0_le
  have hS0_le : ((univ.filter fun p : F.P => Y.st p = .z).card : ℝ) ≤ β / 10 * P.H := by
    rw [hS0_eq]; exact P.h_S0_le
  have hrest_hi : (2 * P.m' + (univ.filter fun p : F.P => Y.st p = .g).card +
      (univ.filter fun p : F.P => Y.st p = .z).card +
      (univ.filter fun p : F.P => ∃ r i σ, Y.st p = .b r i σ).card : ℝ) ≤ 4 * β * P.H := by
    rw [hG0_eq, hS0_eq, hBtot_eq]; exact P.h_rest_hi
  have ga : Gads D.ctr (D.sd K) := ok.gads (fun x y h => hK.gap x y (by omega) (by omega)) hK.flt
  have tok : D.tlt.Ok Y F D.ctr (D.sd K) := Dsg.tok D ok
  have fo : Y.Fo F D.cu D.pu (fun _ => 8 * D.Zb + 1) := ok.fo
  have hx₁' : D.gk U₁ P.c₀ P.x₁ := by
    obtain ⟨hb, hor⟩ := P.hx₁.2.2.1
    exact ⟨hb, hor.imp id fun ⟨f1, f2, f3⟩ => ⟨f1, f2, fun r' => f3 (eqB r')⟩⟩
  have rl := Dsg.rl D ok.toWk hK P.hhh_ok P.hx₁.1 P.hx₁.2.1 hx₁' P.hx₁.2.2.2.1 P.hx₁.2.2.2.2
  -- Build `jv : F.P → Fin W_row`
  have jvc : ∀ c : Fin P.K_rows, ∃ f : {p : F.P // D.base p.1 = some c} → Fin W_row, Function.Injective f := fun c => by
    refine exists_inj_le ?_
    rw [Fintype.card_fin, Fintype.card_subtype]
    exact P.hbase_card c
  choose jvf hjvf using jvc
  let jv : F.P → Fin W_row := fun p => match h : D.base p.1 with
    | none => ⟨0, hWr_pos⟩
    | some c => jvf c ⟨p, h⟩
  have hjv : Nam Y F jv := fun u v c hu hv heq => by
    have hbu := ok.lok.base_m hu
    have hbv := ok.lok.base_m hv
    have hjv_some : ∀ (p : F.P) (h : D.base p.1 = some c), jv p = jvf c ⟨p, h⟩ := fun p h => by
      dsimp only [jv]; split
      · rename_i h'; exact absurd (h'.symm.trans h) (by simp)
      · rename_i c' h'; obtain rfl := Option.some.inj (h'.symm.trans h); rfl
    rw [hjv_some u hbu, hjv_some v hbv] at heq
    exact congrArg Subtype.val (hjvf c heq)
  -- Build `sn : Fin P.Ix_n → Bool → Fin (2 * v₀) × Bool`
  let sn : Fin P.Ix_n → Bool → Fin (2 * v₀) × Bool := fun i e =>
    (⟨(P.hhIx i).2.1.1 * 2 + b2n (P.hhIx i).2.2, by
      have := (P.hhIx i).2.1.2; have := b2n_lt (P.hhIx i).2.2; have := P.h_v_lt; omega⟩, e)
  have hsn : ∀ x x' c i i' e e', D.base x = some c → D.base x' = some c →
      D.zk x = some i → D.zk x' = some i' → sn i e = sn i' e' → i = i' ∧ e = e' := by
    intro x x' c i i' e e' hbx hbx' hzx hzx' heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hv := congrArg Fin.val h1
    dsimp only [sn] at hv
    have hbi : b2n (P.hhIx i).2.2 = b2n (P.hhIx i').2.2 := by
      have := b2n_lt (P.hhIx i).2.2; have := b2n_lt (P.hhIx i').2.2; omega
    have hvi : (P.hhIx i).2.1 = (P.hhIx i').2.1 := Fin.ext (by
      have := b2n_lt (P.hhIx i).2.2; have := b2n_lt (P.hhIx i').2.2; omega)
    have hxi : x = P.hh i := ok.zk2 x (P.hh i) i hzx (P.hhh_ok i).2
    have hxi' : x' = P.hh i' := ok.zk2 x' (P.hh i') i' hzx' (P.hhh_ok i').2
    have hci : (P.hhIx i).1 = c := by
      rw [← (P.hhh_eq i).2]
      exact Option.some.inj ((P.hhh_ok i).1.symm.trans (hxi ▸ hbx))
    have hci' : (P.hhIx i').1 = c := by
      rw [← (P.hhh_eq i').2]
      exact Option.some.inj ((P.hhh_ok i').1.symm.trans (hxi' ▸ hbx'))
    exact ⟨P.hhIx_inj (Prod.ext (hci.trans hci'.symm) (Prod.ext hvi (b2n_inj hbi))), h2⟩
  -- Build `Z = Y.bulk ...`
  let Z := Y.bulk D.tlt D.ctr jv sn 500 hLpos
  have hn_eq : D.n₁ = 500 + 14 + 14 * L := P.hn₁.trans hn₁
  have hAn_eq : Fintype.card Z.An = 2 * P.Ix_n := by
    have := Dsg.Wk.card_An D ok.toWk hK hLpos hjv hsn P.hhh_ok hn_eq
    simpa [Fintype.card_fin] using this
  have hnl_eq : Z.nl = (univ.filter fun p : F.P => ∃ c, Y.mn p c).card :=
    Dsg.Wk.nl_card D ok.toWk hK hLpos hjv rl.cm
  have hrp_ok : ∀ k < P.m', ∃ c, D.base (D.rp k).1 = some c ∧ (D.rp k).2 < D.Zb ∧
      8 * D.Zb < F.len (D.rp k).1 ∧ D.bk P.m' (D.rp k).1 (D.rp k).2 = .re k := fun k hk => by
    obtain ⟨hlg, hbne, h2, hz⟩ := ok.rp1 k hk
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hbne
    exact ⟨c, hc, by omega, by have := (ok.ll _ hlg).1; omega, ok.bk_re hk⟩
  have hrp_ok' : ∀ x z k c, D.base x = some c → z < D.Zb → D.bk P.m' x z = .re k →
      8 * D.Zb < F.len x ∧ k < P.m' ∧ D.rp k = (x, z) := fun x z k _ _ _ hbk => by
    obtain ⟨hk, hrp⟩ := Dsg.Wk.bk_re' hbk
    have hlg := (ok.rp1 k hk).1
    have hx : x = (D.rp k).1 := (congrArg Prod.fst hrp).symm
    exact ⟨hx ▸ (by have := (ok.ll _ hlg).1; omega), hk, hrp⟩
  have hpart := Dsg.Wk.packet_sum D ok.toWk hK hLpos hjv hsn P.hhh_ok hn_eq rfl P.hln_sum rl.cm hrp_ok hrp_ok'
  have hEd_bd := Dsg.Wk.card_Ed_bounds D ok.toWk hK hLpos hjv hsn P.hhh_ok hn_eq rl.cm (fun γ σ u h => (rl.nbs γ σ u h).1)
  have hV1_bd := Dsg.Wk.card_V1_le (sn := sn) (q := 500) D ok.toWk hK hLpos hjv
  -- Pick `θ` and check shares
  obtain ⟨g_row', θ, _, hθ1, hθ2, hθe, _⟩ := pick_g_theta (K := P.K_rows) (L := L) (An := 2 * P.Ix_n) P.h_Krows_ge P.h_g_big
  obtain ⟨θ₀, hθ₀1, hθ₀2, hθ₀e⟩ := P.h_g_row_def
  let G₀ := (univ.filter fun p : F.P => Y.st p = .g).card
  let S₀ := univ.filter fun p : F.P => Y.st p = .z
  let Btot := (univ.filter fun p : F.P => ∃ r i σ, Y.st p = .b r i σ).card
  have hG_lo : 6 * P.m' ≤ G₀ := (card_g_bounds D ok.toWk P.hmn).1
  have hEd_hi : (Fintype.card Z.Ed : ℝ) ≤ Z.nl - (Fintype.card Z.An : ℝ) / 2 := by
    have h1 : P.Ix_n + Fintype.card Z.Ed ≤ Z.nl := by simpa [Fintype.card_fin] using hEd_bd.1
    have h2 : (P.Ix_n : ℝ) + Fintype.card Z.Ed ≤ Z.nl := by exact_mod_cast h1
    have h3 : (Fintype.card Z.An : ℝ) = 2 * P.Ix_n := by exact_mod_cast hAn_eq
    linarith
  have hEd_lo : (Z.nl : ℝ) - Fintype.card Z.Ed ≤ (Fintype.card Z.An : ℝ) / 2 + 5 * β * P.H := by
    have h1 : Z.nl ≤ Fintype.card Z.Ed + P.Ix_n + G₀ +
        (univ.filter fun x : P.X => D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ D.base y = none).card := by
      have h0 : ∀ s : Finset P.X, (∀ x ∈ s, D.base x ≠ none ∧ ∃ a, F.up x = some (.inl a)) → s.card = 0 := fun s hs =>
        card_eq_zero.2 (eq_empty_of_forall_not_mem fun x hx => by obtain ⟨h1, a, h2⟩ := hs x hx; exact h1 (ok.con3 x a h2).1)
      have h1 := hEd_bd.2.trans (Nat.add_le_add_left (h0 _ fun x hx => ((@mem_filter _ _ (_) _ _).1 hx).2).le _)
      rw [Nat.add_zero] at h1
      convert h1 using 2
      · congr 1
        · congr 1; exact (Fintype.card_fin P.Ix_n).symm
      · convert rfl
    have h2 : (Z.nl : ℝ) ≤ Fintype.card Z.Ed + P.Ix_n + G₀ +
        (univ.filter fun x : P.X => D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ D.base y = none).card := by
      exact_mod_cast h1
    have h3 : (Fintype.card Z.An : ℝ) = 2 * P.Ix_n := by exact_mod_cast hAn_eq
    linarith [hG0_le, P.h_bad_le]
  have hsh := share_bounds (u := u) (b' := P.b') (T' := P.T') (H := P.H) (L := L)
    (An := Fintype.card Z.An) (nl := Z.nl) (Ed := Fintype.card Z.Ed) (m' := P.m')
    (G₀ := G₀) (S₀c := S₀.card) (Btot := Btot)
    hu (by have := P.h_fz_card; have := P.h_even_ok.2.1; have := P.h_even_ok.2.2.2; omega)
    P.h_even_ok.2.2.2 P.h_even_ok.2.2.1 hs1 hβ0 hsβ hρ₂0 hρ₂β hbu hpart
    (by rw [hAn_eq]; exact P.h_An_lo) (by rw [hAn_eq]; exact P.h_An_hi)
    P.h_m_lo hG_lo hrest_hi hEd_hi hEd_lo
  -- Forced part: `lfr` + `lfz` + `Lay.Fr.ready`
  let N' := N₁ + 2 * U₁ + 2
  have hcon' : ∀ x c, F.up x = some (.inl c) → (c < 0 ∨ (P.H : ℤ) ≤ c) ∧ -(N' : ℤ) ≤ c ∧ c ≤ P.H + N' :=
    fun x c h => by
      obtain ⟨h1, h2, h3⟩ := P.hcon x c h
      have hNle := P.h_N_le
      exact ⟨h1, by omega, by omega⟩
  obtain ⟨rkF, upF, lwF, hfr⟩ := Dsg.lfr ok.toWk hK (H := P.H) (N := N') (x := P.x_sp) P.h_q_ok.2.2.2 hcon' P.h_sp_ok.2.2.2.2.2.2.2
  have hfz := ok.lfz
  obtain ⟨nL, dm, hn1, hn2, hnL1, hdm1⟩ := P.h_nL_bd
  have hn1' : ∀ (Q_1 : Finset F.P), (∀ p ∈ Q_1, (∃ c, Y.st p = .m c) ∧ ∃ i : {p : F.P // D.fz p.1}, F.Nbr i.1 p) → Q_1.card ≤ nL :=
    fun Q_1 hQ => hn1 Q_1 fun p hp => let ⟨⟨c, hc⟩, hi⟩ := hQ p hp; ⟨⟨c, (hst_m p c).1 hc⟩, hi⟩
  have hn2' : ∀ (i : {p : F.P // D.fz p.1}), (univ.filter fun p : F.P => (∃ c, Y.st p = .m c) ∧ F.Nbr i.1 p).card ≤ dm :=
    fun i => (le_of_eq (congrArg card (by ext p; simp only [mem_filter, mem_univ, true_and, hst_m p]; exact Iff.rfl))).trans (hn2 i)
  have hn1_f : (univ.filter fun v : F.P => (∃ c, Y.st v = .m c) ∧ ∃ i : {p : F.P // D.fz p.1}, F.Nbr (D.Wz K (i, none)) v).card ≤ nL :=
    hn1' _ fun p hp => (mem_filter.1 hp).2
  have hn2_f : ∀ i : {p : F.P // D.fz p.1}, (univ.filter fun v : F.P => (∃ c, Y.st v = .m c) ∧ F.Nbr (D.Wz K (i, none)) v).card ≤ dm :=
    fun i => by convert hn2' i
  have hb_pos : 0 < P.b' := by
    have := P.h_fz_card; omega
  obtain ⟨q₀, o, X₂, Y₁, Y₂, Z₂, hf0, hY1, hY2, hX2_lo, hX2_hi, htip, hmz, hct⟩ :=
    Lay.Fr.ready (q := 500) (L := L) (jv := jv) (sn := sn) ok.lok rl (fun x c h => (ok.con3 x c h).1) hfr hfz
      (X₀ := 10^60 * (3 * U₁ + 1) + U₁ + 10) (y := P.H - P.q_tip)
      P.h_sp_ok.1 P.h_sp_ok.2.1 P.h_sp_ok.2.2.1 (by omega)
      P.h_sp_ok.2.2.2.1 P.h_sp_ok.2.2.2.2.1 P.h_sp_ok.2.2.2.2.2.1 P.h_sp_ok.2.2.2.2.2.2.1
      (by have := P.h_even_ok.2.2.2; linarith) hu P.h_even_ok.2.1 P.h_fz_card hn1_f hn2_f hnL1 hdm1
  -- Invoke `lay3`
  have htS : Y.st (F.pk F.x₀ 0) = .z := ok.st_z.2 (.inl (.inl rfl))
  have hVs_le : (Fintype.card (Z.V 1) : ℝ) / ((20 * u * P.b' : ℕ) : ℝ) ≤ 2 / 10^4 := by
    have M0 : (0 : ℝ) < ((20 * u * P.b' : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 20 * u * P.b')
    rw [div_le_iff₀ M0]
    have h1 : (Fintype.card (Z.V 1) : ℝ) ≤ (((univ.filter fun x : P.X => D.lg x ∧ D.base x ≠ none).card * Zb : ℕ) : ℝ) := by
      have hV' : Fintype.card (Z.V 1) ≤ (univ.filter fun x : P.X => D.lg x ∧ D.base x ≠ none).card * Zb := by
        exact (by convert hV1_bd : Fintype.card (Z.V 1) ≤ (univ.filter fun x : P.X => D.lg x ∧ D.base x ≠ none).card * D.Zb).trans_eq
          (congrArg ((univ.filter fun x : P.X => D.lg x ∧ D.base x ≠ none).card * ·) P.hZb)
      exact_mod_cast hV'
    exact h1.trans (by convert P.h_V1_le using 1; exact_mod_cast rfl)
  have hM0 : (0 : ℝ) < ((20 * u * P.b' : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 20 * u * P.b')
  have hM_eq : ((20 * u * P.b' : ℕ) : ℝ) = 20 * (u : ℝ) * (P.b' : ℝ) := by push_cast; ring
  have hcard_R : (Fintype.card (Fin P.K_rows) : ℝ) ≤ r * P.b' := by
    rw [Fintype.card_fin]
    have hru : (u : ℝ) ≤ r := by exact_mod_cast (show u ≤ r by omega)
    exact P.h_Krows_le.trans (mul_le_mul_of_nonneg_right hru (Nat.cast_nonneg _))
  have hcard_St : 10 * (2 * 2^L)^(Fintype.card (Fin (2 * v₀) × Bool)) ≤ c_row := by
    have : Fintype.card (Fin (2 * v₀) × Bool) = 4 * v₀ := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    rw [this]; exact hc_st
  have hcard_J : Fintype.card (Fin W_row) + (Fintype.card (Fin W_row) + (Fintype.card (EM (Fin W_row)) +
      Fintype.card (Fin (2 * v₀) × Bool) * (Fintype.card (SV 500 L) + (Fintype.card (SL 500 L) + 1)))) ≤ r := by
    have e1 : Fintype.card (Fin W_row) = W_row := Fintype.card_fin _
    have e2 : Fintype.card (EM (Fin W_row)) = 9 * W_row^2 := by
      simp only [EM, Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; ring
    have e3 : Fintype.card (Fin (2 * v₀) × Bool) = 4 * v₀ := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    rw [e1, e2, e3]; omega
  obtain ⟨qlab, hfull, hq_S0, hmir⟩ := hlay_b (b' := P.b') (T' := P.T') (H := P.H) (I := P.I) (mJ := P.mJ)
    (N := N') (m' := P.m') (G₀ := G₀) (X' := 10^60 * (3 * U₁ + 1) + U₁ + 10) (X₂ := X₂)
    (y₂ := 5 * Fintype.card {p : F.P // D.fz p.1}) (L' := L) (g := P.K_rows * P.g_row)
    (θ := θ₀) (a₀ := Fintype.card Z.An / (20 * u * P.b' : ℕ))
    (D_sh := Fintype.card Z.Ed / (20 * u * P.b' : ℕ))
    (lam := Z.nl / (20 * u * P.b' : ℕ))
    (Vs := Fintype.card (Z.V 1) / (20 * u * P.b' : ℕ))
    P.h_even_ok.1 P.h_even_ok.2.1 P.h_even_ok.2.2.1 P.h_even_ok.2.2.2 P.h_mJ_ok.1 P.h_mJ_ok.2.1
    P.h_mJ_ok.2.2.1 P.h_mJ_ok.2.2.2 P.h_q_ok.2.2.1 hL hLpos rfl
    hθ₀1 hθ₀2 (hθ₀e.trans (congrArg (fun k : ℕ => (28 : ℝ) * L * k) (by convert hAn_eq.symm)))
    (by convert hsh.1; exact hM_eq.symm)
    (by convert hsh.2.1; exact hM_eq.symm)
    (by convert hsh.2.2.1; exact hM_eq.symm)
    (by rw [← hM_eq, div_mul_cancel₀ _ hM0.ne'])
    hsh.2.2.2.1 hsh.2.2.2.2.1 hsh.2.2.2.2.2.1 hsh.2.2.2.2.2.2.1 hsh.2.2.2.2.2.2.2.1 hsh.2.2.2.2.2.2.2.2 hVs_le
    hcard_R hcard_St hcard_J
    P.h_m_lo P.h_m_hi hG0_le
    (by simpa [Fintype.card_fin] using P.h_Ix_lo) (by simpa [Fintype.card_fin] using P.h_Ix_hi)
    (by push_cast; linarith)
    P.hln_sum hcon' ga ok.lok tok hn_eq fo rl hjv hsn P.htq_card P.htl_card (fun c => by convert P.hbase_card c) hWr_J le_rfl
    rfl htS P.h_x0_len hf0 hY1 hY2 hX2_lo hX2_hi P.h_y2_le hS0_le hmz hct
  -- Invoke `USplit.graceful`
  let cap_p : ℕ := P.W / 200
  have hcap_nn : (0 : ℤ) ≤ (2 * cap_p : ℤ) := by positivity
  let f_pos : P.X → ℤ := fun i =>
    need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ D.lg x) (fun x => shD (P.U.C x).length) D.ctr (D.sd K) i +
      (2 * P.e + 8 * (P.ln i : ℤ))
  let f_neg : P.X → ℤ := fun i =>
    -need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ D.lg x) (fun x => shD (P.U.C x).length) D.ctr (D.sd K) i +
      (2 * P.e + 8 * (P.ln i : ℤ))
  let N_net : ℤ := 7 * (2 * P.W + 1) + (2 * P.e + 8 * (3 * T_u + 7))
  let Δ_net : ℤ := 3 * (2 * P.W + 1) + 4 * (v₀ : ℤ) * (2 * P.e + 8 * (3 * T_u + 7))
  have he_nn : 0 ≤ P.e := by linarith [P.hs.he]
  have hW_nn : 0 ≤ (P.W : ℤ) := by linarith [P.hs.hW]
  have hN_nn : 0 ≤ N_net := by dsimp only [N_net]; positivity
  have hΔ_nn : 0 ≤ Δ_net := by dsimp only [Δ_net]; positivity
  have hneed_D : ∀ i : P.X,
      need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ D.lg x) (fun x => shD (P.U.C x).length) D.ctr (D.sd K) i =
      need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ P.D.lg x) (fun x => shD (P.U.C x).length) P.D.ctr (P.D.sd (fkb 1000)) i := fun i => by
    unfold need extra
    apply congr_arg₂ (fun a b => a - b) rfl
    apply Finset.sum_congr (by ext p; simp only [mem_filter, mem_univ, true_and])
    intro p _
    apply congrArg (fun t => 2 * (P.W : ℤ) + 1 + t)
    apply Finset.sum_congr (by
      ext z; simp only [mem_filter, mem_univ, true_and, hsd_eq z.1 z.2, hctr z.1]; exact Iff.rfl)
    intro z _
    rw [hctr z.1]
  have hfw : ∀ i, D.lg i → |f_pos i| ≤ N_net := fun i hi => by
    have h1 : |need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ D.lg x) (fun x => shD (P.U.C x).length) D.ctr (D.sd K) i| ≤ 7 * (2 * P.W + 1) := by
      rw [hneed_D i]; exact (P.hneed_j ⟨i, hi⟩).le
    have h2 := (P.hlg_spec i hi).2.2
    have h3 : 0 ≤ 2 * P.e + 8 * (P.ln i : ℤ) := by positivity
    have h4 : 2 * P.e + 8 * (P.ln i : ℤ) ≤ 2 * P.e + 8 * (3 * T_u + 7) := by
      have : (P.ln i : ℤ) ≤ 3 * T_u + 7 := by exact_mod_cast h2
      linarith
    have := abs_add_le (need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ D.lg x) (fun x => shD (P.U.C x).length) D.ctr (D.sd K) i) (2 * P.e + 8 * (P.ln i : ℤ))
    rw [abs_of_nonneg h3] at this
    dsimp only [f_pos, N_net]; linarith
  have hfw' : ∀ i, D.lg i → |f_neg i| ≤ N_net := fun i hi => by
    have h1 : |need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ D.lg x) (fun x => shD (P.U.C x).length) D.ctr (D.sd K) i| ≤ 7 * (2 * P.W + 1) := by
      rw [hneed_D i]; exact (P.hneed_j ⟨i, hi⟩).le
    have h2 := (P.hlg_spec i hi).2.2
    have h3 : 0 ≤ 2 * P.e + 8 * (P.ln i : ℤ) := by positivity
    have h4 : 2 * P.e + 8 * (P.ln i : ℤ) ≤ 2 * P.e + 8 * (3 * T_u + 7) := by
      have : (P.ln i : ℤ) ≤ 3 * T_u + 7 := by exact_mod_cast h2
      linarith
    have := abs_add_le (-need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ D.lg x) (fun x => shD (P.U.C x).length) D.ctr (D.sd K) i) (2 * P.e + 8 * (P.ln i : ℤ))
    rw [abs_neg, abs_of_nonneg h3] at this
    dsimp only [f_neg, N_net]; linarith
  have hcl_bd : ∀ c : Fin P.K_rows,
      ∑ x, (2 * P.e + 8 * (P.ln (P.ru (.inl (c, x))) : ℤ)) +
      ∑ y ∈ univ.filter (fun y : P.A_ty => (P.φ y).1 = c), (2 * P.e + 8 * (P.ln (P.ru (.inr y)) : ℤ)) ≤
      4 * (v₀ : ℤ) * (2 * P.e + 8 * (3 * T_u + 7)) := fun c => by
    have h1 : ∀ u' : Ru P.K_rows P.v ⊕ P.A_ty,
        2 * P.e + 8 * (P.ln (P.ru u') : ℤ) ≤ 2 * P.e + 8 * (3 * T_u + 7) := fun u' => by
      have := (P.hlg_spec (P.ru u') ((net.lg _).2 ⟨u', rfl⟩)).2.2
      have : (P.ln (P.ru u') : ℤ) ≤ 3 * T_u + 7 := by exact_mod_cast this
      linarith
    have s1 : ∑ x : Fin P.v × Bool, (2 * P.e + 8 * (P.ln (P.ru (.inl (c, x))) : ℤ)) ≤
        (2 * P.v : ℤ) * (2 * P.e + 8 * (3 * T_u + 7)) := by
      refine (sum_le_card_nsmul _ _ _ fun x _ => h1 (.inl (c, x))).trans_eq ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
    have hc_y : (univ.filter fun y : P.A_ty => (P.φ y).1 = c).card ≤ 2 * P.v := by
      rw [show 2 * P.v = Fintype.card (Fin P.v × Bool) by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm], ← card_univ]
      exact card_le_card_of_injOn (fun y => (P.φ y).2) (fun _ _ => mem_univ _) fun y hy y' hy' heq =>
        P.hφ (Prod.ext ((mem_filter.1 (mem_coe.1 hy)).2.trans (mem_filter.1 (mem_coe.1 hy')).2.symm) heq)
    have s2 : ∑ y ∈ univ.filter (fun y : P.A_ty => (P.φ y).1 = c), (2 * P.e + 8 * (P.ln (P.ru (.inr y)) : ℤ)) ≤
        (2 * P.v : ℤ) * (2 * P.e + 8 * (3 * T_u + 7)) := by
      refine (sum_le_card_nsmul _ _ _ fun y _ => h1 (.inr y)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc_y) (by positivity)
    have hv_le : (P.v : ℤ) ≤ v₀ := by exact_mod_cast P.h_v_lt.le
    have hm := Int.mul_le_mul_of_nonneg_right hv_le (by positivity : (0 : ℤ) ≤ 2 * P.e + 8 * (3 * T_u + 7))
    linarith only [s1, s2, hm]
  have hc_pos : ∀ c, ∑ x, f_pos (P.ru (.inl (c, x))) + ∑ y ∈ univ.filter (fun y => (P.φ y).1 = c), f_pos (P.ru (.inr y)) ≤ Δ_net := fun c => by
    have hnc := (abs_lt.1 (P.hneed_c c)).2.le
    rw [filter_true_of_mem fun _ _ => trivial] at hnc
    have s1 : ∑ x : Fin P.v × Bool, f_pos (P.ru (.inl (c, x))) =
        ∑ x, need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ P.D.lg x) (fun x => shD (P.U.C x).length) P.D.ctr (P.D.sd (fkb 1000)) (P.ru (.inl (c, x))) +
        ∑ x, (2 * P.e + 8 * (P.ln (P.ru (.inl (c, x))) : ℤ)) := by
      simp only [f_pos, hneed_D]; exact sum_add_distrib
    have s2 : ∑ y ∈ univ.filter (fun y : P.A_ty => (P.φ y).1 = c), f_pos (P.ru (.inr y)) =
        ∑ y ∈ univ.filter (fun y : P.A_ty => (P.φ y).1 = c), need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ P.D.lg x) (fun x => shD (P.U.C x).length) P.D.ctr (P.D.sd (fkb 1000)) (P.ru (.inr y)) +
        ∑ y ∈ univ.filter (fun y : P.A_ty => (P.φ y).1 = c), (2 * P.e + 8 * (P.ln (P.ru (.inr y)) : ℤ)) := by
      simp only [f_pos, hneed_D]; exact sum_add_distrib
    rw [s1, s2]
    dsimp only [Δ_net]
    linarith only [hnc, hcl_bd c]
  have hc_neg : ∀ c, ∑ x, f_neg (P.ru (.inl (c, x))) + ∑ y ∈ univ.filter (fun y => (P.φ y).1 = c), f_neg (P.ru (.inr y)) ≤ Δ_net := fun c => by
    have hnc := (abs_lt.1 (P.hneed_c c)).1.le
    rw [filter_true_of_mem fun _ _ => trivial] at hnc
    have s1 : ∑ x : Fin P.v × Bool, f_neg (P.ru (.inl (c, x))) =
        -(∑ x, need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ P.D.lg x) (fun x => shD (P.U.C x).length) P.D.ctr (P.D.sd (fkb 1000)) (P.ru (.inl (c, x)))) +
        ∑ x, (2 * P.e + 8 * (P.ln (P.ru (.inl (c, x))) : ℤ)) := by
      simp only [f_neg, hneed_D]; rw [sum_add_distrib, sum_neg_distrib]
    have s2 : ∑ y ∈ univ.filter (fun y : P.A_ty => (P.φ y).1 = c), f_neg (P.ru (.inr y)) =
        -(∑ y ∈ univ.filter (fun y : P.A_ty => (P.φ y).1 = c), need P.W (fun p : F.P => p.1) (fun x => ((P.U.C x).length : ℤ)) (fun x => ¬ P.D.lg x) (fun x => shD (P.U.C x).length) P.D.ctr (P.D.sd (fkb 1000)) (P.ru (.inr y))) +
        ∑ y ∈ univ.filter (fun y : P.A_ty => (P.φ y).1 = c), (2 * P.e + 8 * (P.ln (P.ru (.inr y)) : ℤ)) := by
      simp only [f_neg, hneed_D]; rw [sum_add_distrib, sum_neg_distrib]
    rw [s1, s2]
    dsimp only [Δ_net]
    linarith only [hnc, hcl_bd c]
  exact P.U.graceful hG P.S_st P.hs P.hx₀ P.hct_u (sh := fun x => ¬ D.lg x) (d := fun x => shD (P.U.C x).length)
    P.hsh_spec (fun x hx => let ⟨h1, h2, _⟩ := P.hlg_spec x (not_not.1 hx); ⟨h1, h2⟩)
    ga (fun v hv => ⟨.inl ⟨v, hv⟩, rfl⟩)
    (fun γ _ σ => not_not.2 (ok.side_lg γ σ))
    (fun γ _ => by
      by_cases hd : D.hd γ
      · rw [Dsg.sd_h hd, Dsg.sd_h hd]; rfl
      · obtain ⟨r, c, hr⟩ := not_not.1 hd
        have hsd_p : ∀ σ, (D.sd K γ σ).1 = D.pu (⟨r, c, hr⟩ : ∃ r c, (D.ctr γ).1 = D.cu r c).choose := fun σ => by
          unfold Dsg.sd
          split
          · rfl
          · rename_i hne; exact absurd ⟨r, c, hr⟩ hne
        exact (hsd_p true).trans (hsd_p false).symm)
    (net.wide ok.toWk P.hσ P.hτ P.hφ P.hp_inj (by decide : 4 ≤ lamN) P.hnB (by decide : 1 ≤ aN) true)
    (net.wide ok.toWk P.hσ P.hτ P.hφ P.hp_inj (by decide : 4 ≤ lamN) P.hnB (by decide : 1 ≤ aN) false)
    Dsg.Λk_disj (cap := cap_p)
    (fun T hT => by
      have h := net.cut ok.toWk P.hσ P.hτ P.hφ P.hp_inj f_pos f_neg (cap := (2 * cap_p : ℤ))
        hcap_nn hN_nn hfw hfw' hc_pos hc_neg
        P.h_net_cap.1 P.h_net_cap.2.1 P.h_net_cap.2.2 true T hT
      dsimp only [f_pos, f_neg] at h
      push_cast at h
      convert h)
    P.h_e_W.2 P.hln_sum P.h_q_ok.1 P.h_q_ok.2.1 hfull hmir
    (by
      change qlab (F.pk F.x₀ 0) = P.H - P.q_tip
      rw [hq_S0 _ (mem_filter.2 ⟨mem_univ _, htS⟩)]
      exact htip)

end LargeTrees.LongChains
