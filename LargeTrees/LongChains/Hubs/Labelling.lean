import LargeTrees.LongChains.Contacts.NeighbourLabels
import LargeTrees.LongChains.Contacts.Placement

/-!
# Class 4: labelling from families with hubs

The labelling side for any trials and `PalCore`, so that it applies to the families of `fams_out4h`. `cldC`, `con_usedC`, `sb_dldC`, `ct_cldC`: versions of the helpers. **`side_of4h`**: labelling side of Class 4 with hubs.
New: the labels next to placed contacts get packets of `Lg` (`LongChains/Contacts/NeighbourLabels.lean`); the other contact heads become gadgets with their reserved packets as sides.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

section con
variable {I₀ Kc A : Type} [Fintype I₀] [DecidableEq I₀] [Fintype A] {H n r : ℕ} {c p₀ : ℝ} {P : I₀ → Law A} {col : Fin 4 × Fin H → (I₀ → A) → Option Kc} {mm : ℕ} {Bc : Fin mm → ℝ} {ι : Fin mm → Kc} {y : I₀ → A}

/-- Load of a deficit by contacts. -/
def cldC {b : ℝ} (tg : Fin H → Option (Fin H)) (D : Fam P H n r c p₀ b) (x : ℕ) : ℝ := if h : 0 < x ∧ x ≤ H then (tg ⟨H - x, by omega⟩).elim 0 fun z => D.load (0, z) else 0

/-- **Deficits paid by the contacts.** -/
theorem con_usedC {C : ∀ j, Fam P H n r c p₀ (Bc j)} {tg : Fin H → Option (Fin H)} (inj : ∀ d d' z, tg d = some z → tg d' = some z → d = d') (h0 : ∀ j z, 0 ≤ (C j).load z) {s Nw : ℕ → ℕ} (hNw : ∀ j : Fin mm, Nw j ≤ n) (hW : ∀ j : Fin mm, (C j).W = winT tg (Nw j) (s j)) {Y : Finset (Fin H)} {er : Fin mm → ℝ}
    (use : ∀ j i, (∀ z, (C j).W i z → z.1 = 0) → ∑ z ∈ univ.filter ((C j).W i), (C j).load z - er j ≤ (univ.filter fun x : Fin H => (C j).W i (0, x) ∧ x ∈ Y ∧ col (0, x) y = some (ι j)).card) :
    ∃ Uc : Fin mm → Finset ℕ, (∀ j, ∀ x ∈ Uc j, ∃ d z, d.1 + x = H ∧ tg d = some z ∧ z ∈ Y ∧ col (0, z) y = some (ι j)) ∧
      ∀ j : Fin mm, ∀ i < Nw j, ∑ x ∈ Ico (i*s j) ((i+1)*s j), cldC tg (C j) x - er j ≤ ((Uc j).filter fun x => i*s j ≤ x ∧ x < (i+1)*s j).card := by
  refine ⟨fun j => (range (H+1)).filter fun x => ∃ d z, d.1 + x = H ∧ tg d = some z ∧ z ∈ Y ∧ col (0, z) y = some (ι j), fun j x hx => (mem_filter.1 hx).2, fun j i hi => ?_⟩
  have h1 := use j ⟨i, hi.trans_le (hNw j)⟩ (by rw [hW]; exact fun z h => h.2.1)
  rw [hW] at h1
  have h2 : ∑ x ∈ Ico (i*s j) ((i+1)*s j), cldC tg (C j) x ≤ ∑ z ∈ univ.filter (winT tg (Nw j) (s j) (⟨i, hi.trans_le (hNw j)⟩ : Fin n)), (C j).load z := by
    obtain ⟨R, hR⟩ : ∃ R : ℕ → Fin 4 × Fin H → Prop, R = fun x z => ∃ d, d.1 + x = H ∧ tg d = some z.2 := ⟨_, rfl⟩
    have h3 : ∀ x ∈ Ico (i*s j) ((i+1)*s j), cldC tg (C j) x ≤ ∑ z ∈ univ.filter (winT tg (Nw j) (s j) (⟨i, hi.trans_le (hNw j)⟩ : Fin n)), if R x z then (C j).load z else 0 := fun x hx => by
      have pos : 0 ≤ ∑ z ∈ univ.filter (winT tg (Nw j) (s j) (⟨i, hi.trans_le (hNw j)⟩ : Fin n)), if R x z then (C j).load z else 0 := sum_nonneg fun z _ => by split_ifs; exacts [h0 _ _, le_rfl]
      unfold cldC
      split_ifs with h
      · cases ht : tg ⟨H - x, by omega⟩ with
        | none => exact pos
        | some z =>
          have hx := mem_Ico.1 hx
          have h4 : R x ((0 : Fin 4), z) := by rw [hR]; exact ⟨_, by dsimp only; omega, ht⟩
          refine le_trans (le_of_eq (if_pos h4).symm) (single_le_sum (f := fun z => if R x z then (C j).load z else 0) (fun z _ => by dsimp only; split_ifs; exacts [h0 _ _, le_rfl]) (mem_filter.2 ⟨mem_univ _, hi, rfl, _, ht, ?_, ?_⟩))
          · dsimp only; omega
          · dsimp only; omega
      · exact pos
    refine (sum_le_sum h3).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (h0 _ _) ?_
    exact_mod_cast card_le_one.2 fun x hx x' hx' => by
      have h4 := (mem_filter.1 hx).2; have h5 := (mem_filter.1 hx').2
      rw [hR] at h4 h5
      obtain ⟨d, h6, h7⟩ := h4; obtain ⟨d', h8, h9⟩ := h5
      have := inj d d' _ h7 h9
      subst this; omega
  have h3 : (univ.filter fun x : Fin H => winT tg (Nw j) (s j) (⟨i, hi.trans_le (hNw j)⟩ : Fin n) (0, x) ∧ x ∈ Y ∧ col (0, x) y = some (ι j)).card ≤
      (((range (H+1)).filter fun x => ∃ d z, d.1 + x = H ∧ tg d = some z ∧ z ∈ Y ∧ col (0, z) y = some (ι j)).filter fun x => i*s j ≤ x ∧ x < (i+1)*s j).card := by
    have key : ∀ x : Fin H, ∃ u : ℕ, winT tg (Nw j) (s j) (⟨i, hi.trans_le (hNw j)⟩ : Fin n) (0, x) → ∃ d, tg d = some x ∧ u = H - d.1 ∧ i*s j ≤ H - d.1 ∧ H - d.1 < (i+1)*s j := fun x => by
      by_cases h : winT tg (Nw j) (s j) (⟨i, hi.trans_le (hNw j)⟩ : Fin n) (0, x)
      · obtain ⟨-, -, d, h4, h5⟩ := h; exact ⟨H - d.1, fun _ => ⟨d, h4, rfl, h5⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose u hu using key
    refine card_le_card_of_injOn u (fun x hx => ?_) fun x hx x' hx' h => ?_
    · obtain ⟨-, h4, h5, h6⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨d, h7, h8, h9⟩ := hu x h4
      have := d.2
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), d, x, by omega, h7, h5, h6⟩, by omega⟩)
    · obtain ⟨d, h7, h8, h9⟩ := hu x (mem_filter.1 (mem_coe.1 hx)).2.1
      obtain ⟨d', h7', h8', h9'⟩ := hu x' (mem_filter.1 (mem_coe.1 hx')).2.1
      have h10 : d = d' := Fin.ext (by have := d.2; have := d'.2; omega)
      subst h10
      exact Option.some.inj (h7.symm.trans h7')
  have h3' : ((univ.filter fun x : Fin H => winT tg (Nw j) (s j) (⟨i, hi.trans_le (hNw j)⟩ : Fin n) (0, x) ∧ x ∈ Y ∧ col (0, x) y = some (ι j)).card : ℝ) ≤ _ := Nat.cast_le.2 h3
  exact (sub_le_sub_right h2 _).trans (h1.trans h3')
end con

section sup
variable {I₀ J E A : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J] [DecidableEq J] [Fintype E] [Fintype A] {B : SBun J E} {H n r I σ U Aa : ℕ} {c p₀ b₁ : ℝ} {P : I₀ → Law A} {Qf : ℕ → ℕ} {η : ℕ → ℝ}

omit [DecidableEq J] in
/-- Support of the paths. -/
theorem sb_dldC (ok : B.Ok Aa) (hη : ∀ j, 0 ≤ η j) (hU : 0 < U) (hQ : ∀ j, Qf j ≤ 2^j*U) {D : Fam P H n r c p₀ b₁} {j : ℕ} (hD : ∀ z, D.load z = B.load U Qf η I σ j z) (hI : I + 2*σ = H) {x : ℕ} (h : dldC D x ≠ 0) :
    2*σ < x ∧ x ≤ 6*(Aa*(2^j*U)) + 2*σ + 2 ∧ (j = 0 ∨ 2^j*U + 2*σ ≤ x) := by
  unfold dldC at h
  split_ifs at h with h1
  · rw [hD] at h
    have h2 := loadS_win ok.bun hU hQ (sb_pos hη (lt_of_le_of_ne (SBun.load_nn hη _ _) (Ne.symm h))).ne'
    rw [if_pos rfl] at h2
    obtain ⟨h3, h4, h5⟩ := h2
    dsimp only at h3 h4 h5
    exact ⟨by omega, by omega, h5.imp id fun h => by omega⟩
  · exact absurd rfl h

/-- Support of the contacts. -/
theorem ct_cldC {Ic σc : ℕ} (hU : 0 < U) (hQ : ∀ j, Qf j ≤ 2^j*U) {D : Fam P H n r c p₀ b₁} {j : ℕ} (hD : ∀ z, D.load z = ctB.load U Qf η Ic σc j z) (hI : I + 2*σ = H) (hIc : Ic + 2*σc = H) {tg : Fin H → Option (Fin H)}
    (htg : ∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t) {x : ℕ} (h : cldC tg D x ≠ 0) :
    2*σ < x ∧ x ≤ 6*(2*(2^j*U)) + 2*σ + 2 ∧ (j = 0 ∨ 2^j*U ≤ 2*x) := by
  unfold cldC at h
  split_ifs at h with h1
  · cases ht : tg ⟨H - x, by omega⟩ with
    | none => rw [ht] at h; exact absurd rfl h
    | some z =>
      rw [ht] at h
      replace h : ctB.load U Qf η Ic σc j (0, z) ≠ 0 := by rw [← hD]; exact h
      obtain ⟨t, k1, k2, k3⟩ := htg _ z ht
      dsimp only at k2 k3
      have h3 := SBun.load_near ctB_ok hQ h
      rw [if_neg (show ¬ (0 : Fin 4) = 3 by decide)] at h3
      obtain ⟨-, h4, i, h5⟩ := h3
      rw [show ctB.sd i = true from rfl, if_pos rfl] at h5
      dsimp only at h4 h5
      have h6 : lbW U Qf 1 j t ≠ 0 := fun h7 => h (by rw [ct_tied k1 (by omega), h7, mul_zero])
      exact ⟨by omega, by omega, (lab_low hU h6).imp id fun h8 => by omega⟩
  · exact absurd rfl h
end sup

variable {V 𝓛 Γ Ix : Type} [Fintype V] [Fintype 𝓛] [Fintype Γ] [Fintype Ix] {H N : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {t : V} {rk : V → ℕ} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}
  {u b' T σ U U₁ I n r Nb sb mJ j₀ j₁ qB qZ X yc U₀ T₁ Te T₀ m nW W nF G₀ nT nS kB : ℕ} {Nw sw Qf : ℕ → ℕ} {η η' : ℕ → ℝ} {X₂ X₃ Wb nF₀ zs : ℕ} {y₂ : ℕ → ℕ} {εB : ℝ} {c p₀ εe εD δe δl ηe ηl κe κl Ee E₀ r₀ r₁ ρ c₁ qh ε e₀ : ℝ}

set_option maxHeartbeats 3200000 in
/-- **Labelling side of Class 4, any trials.** -/
theorem side_of4h {Ic σc σf oN : ℕ} (hub0 : 0 < u*b') (hb : 0 < b') (hH : 20*(u*b') + 2*T = H) (hI : I + 2*σ = H) (hIc : Ic + 2*σc = H) (hσc : σ ≤ σc) (hσf : σc ≤ σf) (hσT : 2*σc + 2 ≤ T) (hU : 0 < U) (hQ : ∀ j, Qf j ≤ 2^j*U) (hc : 0 ≤ c) (η0 : ∀ j, 0 ≤ η j) (η1 : ∀ j, 0 ≤ η' j)
    (nu : SideNum u b' T H σ U 2 n Nb sb mJ j₀ j₁ qB qZ X yc U₀ T₁ Te T₀ m nW W nF G₀ nT (Fintype.card Ix) nS kB Nw sw εe εD εB δe δl ηe ηl κe κl Ee E₀ (2*(r*c)^2) r₀ r₁ ρ c₁ qh ε e₀) (hNw : ∀ j, Nw j ≤ n) (hNb : Nb ≤ n) (hkB : 1 ≤ kB)
    (bwN : ((sb:ℝ) ≤ δe*(T-oN : ℕ) ∧ (sb : ℝ) ≤ δl*(T-oN : ℕ)) ∧ Nb*(εD*b' + qZ*(3 + yc + zs : ℕ)) ≤ ηe*(T-oN : ℕ) ∧ Nb*(εD*b' + qZ*(3 + yc + zs : ℕ)) ≤ ηl*(T-oN : ℕ))
    -- the finer windows
    (eU : U = 2*U₁) (s1 : ∀ j, (sw j : ℝ) ≤ δe*(2^j*U₁ : ℕ)) (s2 : ∀ j, j₁ ≤ j → (sw j : ℝ) ≤ δl*(2^j*U₁ : ℕ)) {ee : ℕ → ℝ} (eee : ∀ j, ee j = (if j < j₀ then εe else εB)*(2^j*U : ℕ) + qB*(5 + if X ≤ 3*(2*(2^j*U)) + σ + 1 then yc else 0 : ℕ))
    (er1 : ∀ j < mJ, Nw j*(ee j + ee j) ≤ ηe*(2^j*U₁ : ℕ)) (er2 : ∀ j < mJ, j₁ ≤ j → Nw j*(ee j + ee j) ≤ ηl*(2^j*U₁ : ℕ))
    -- the tree
    (hV : Fintype.card V = H) (fr : Frs H N a b t rk) (ga : Gads ctr sd) {S : Option (Fin mJ) → Shp} {pv : ∀ ρ : (k : Option (Fin mJ)) × (S k).R, (S ρ.1).J → Option Bool → V} {lk : ∀ ρ : (k : Option (Fin mJ)) × (S k).R, (S ρ.1).Req → 𝓛} {S₀ : Finset V} {q₀ : V → ℕ} (pk : RowPk (cutA a b S₀ q₀) (cutB a b S₀) (fS S) pv lk)
    {v : ℕ → Bool → V} {e : ℕ → 𝓛} {uh : Ix → Fin 8 → V} {ed : Ix → Fin 7 → 𝓛} {ow : Ix → (k : Option (Fin mJ)) × (S k).R} {γ₀ : Γ} {pt : V → Option (Prt ((k : Option (Fin mJ)) × (S k).R))}
    (R : Roles a b (fS S) pv S₀ v e m ctr sd hub uh ow γ₀ kB pt) {S₄ : Finset V} (ho : Holes a b S₄ uh ed)
    (hW : ∀ ρ, (univ.filter fun w => pt w = some (.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = uh i j.succ.castSucc).card ≤ wS W Wb ρ.1) (hG : (univ.filter fun w => pt w = none ∧ ¬ ∃ i, ∃ j : Fin 6, w = uh i j.succ.castSucc).card ≤ G₀)
    -- the contacts
    {tg : Fin H → Option (Fin H)} (inj : ∀ d d' z, tg d = some z → tg d' = some z → d = d') (htg : ∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t) {hd : Fin H → V} {lc : Fin H → 𝓛} {cn : Fin H → ℤ} (Tr : ConTree a b S₀ q₀ tg ctr sd hub pt hd lc cn) (tgc : ∀ d z, tg d = some z → 16*(u*b') < d.1)
    {rs : Fin H → Bool → V} (Rs : RsvT a b ctr sd hub pt tg hd rs) {Lg : V → Prop} (lg1 : ∀ d z σ, tg d = some z → Lg (rs z σ)) (lg2 : ∀ (ρ : (k : Option (Fin mJ)) × (S k).R), ρ.1 ≠ none → ∀ i σ, Act (fS S ρ) i σ → Lg (pv ρ i σ))
    -- the forced part
    (tS : t ∈ S₀) {o : ℕ} {Y₀ Y Y₂ Z₂ : Finset ℕ} (f0 : FstD H σ X X₂ X₃ Y₀ o y₂ Y Y₂ Z₂ a b S₀ q₀) (hY : Y.card + 2 ≤ yc) (oY : σc = σ ∨ ∀ w ∈ Y, w < σc ∨ H < w + σc) (hWb : Wb ≤ W) (fz : FrzD U 2 σf T j₀ qB X₂ X₃ mJ n Wb nF₀ y₂ εD εB r₀ r₁) (hZs : (Z₂.filter fun z => z + X₃ < H).card ≤ zs) (hnF : nF₀ + n*zs*W + zs ≤ nF) (hS : S₀.card ≤ nS) (mz : ∀ γ, ctr γ ∈ S₀ → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H)
    -- the families and the outcome
    {I₀ Ω : Type} [Fintype I₀] [DecidableEq I₀] [Fintype Ω] {P : I₀ → Law Ω} {base : (I₀ → Ω) → Completion.Draw H → Completion.Hue} {col : Fin 4 × Fin H → (I₀ → Ω) → Option (Option (Option (Fin (mJ+mJ))))} (pal : PalCore (16*(u*b')) base col)
    (D : ∀ k : Option (Fin mJ), Fam P H n r c p₀ (szS b' U mJ k)) (y : I₀ → Ω) (hD : ∀ k, (D k).shp = S k) (hav : ∀ k x, (D k).av x y → col x y = some (keyP mJ k)) (cq1 : Fintype.card (D none).Req ≤ qZ) (cq2 : ∀ j, Fintype.card (D (some j)).Req ≤ qB)
    (l1 : ∀ x, dldC (D none) x ≠ 0 → T < x + oN ∧ x ≤ H) (l1' : ∀ x ≤ T, dldC (D none) x ≤ 1) (l2 : ∀ (j : Fin mJ) z, (D (some j)).load z = pathB.load U Qf η I σ j z) (x1 : (D none).X₀ = bkS u b' T H) (x2 : ∀ j : Fin mJ, (D (some j)).X₀ = univ.filter fun z => 0 < pathB.load U Qf η I σ j z)
    (w1 : (D none).W = winS H Nb sb) (w2 : ∀ j : Fin mJ, (D (some j)).W = winS H (Nw j) (sw j)) (y1 : ∀ k, (D k).Done y (erS εe εD b' U j₀ mJ k))
    (C : ∀ j : Fin mJ, Fam P H n r c p₀ ((2^j.1*U : ℕ) : ℝ)) (hcv : ∀ j x, (C j).av x y → col x y = some (keyC mJ j)) (one : ∀ j ρ s, (C j).f ρ s = .no ∨ ∃ i, (C j).f ρ s = .lab 0 i) (cq3 : ∀ j, Fintype.card (C j).Req ≤ 1) (qB3 : 3 ≤ qB)
    (l3 : ∀ (j : Fin mJ) z, (C j).load z = ctB.load U Qf η' Ic σc j z) (x3 : ∀ j : Fin mJ, (C j).X₀ = univ.filter fun z => 0 < ctB.load U Qf η' Ic σc j z) (w3 : ∀ j : Fin mJ, (C j).W = winT tg (Nw j) (sw j)) (y2 : ∀ j, (C j).Done y (erS εe εD b' U j₀ mJ (some j)))
    (rcv : ∀ d z, tg d = some z → ∀ j, col (0, z) y = some (keyC mJ j) → ∀ x ∈ cl3 z, base y (false, x) = 2 ∧ col (0, x) y ≠ some (some none) ∧ col (0, x) y ≠ some none ∧ ∀ x', x ∈ cl3 x' → col (1, x') y = none) (tied : ∀ d z, tg d = some z → ∀ j, col (0, z) y = some (keyC mJ j) ↔ col (3, d) y = some (keyC mJ j))
    (li1 : ∀ h, U₀ ≤ h → 2*h ≤ H → 3*h < 5*T → r₁^2/60*h ≤ ((RS h).filter fun x => RepOk col (some none) h x y).card) (li2 : ∀ h, T₁ ≤ h → 2*h ≤ H → r₀^2/60*h ≤ ((RS h).filter fun x => RepOk col (some none) h x y).card)
    (pg : PoolGood (16*(u*b')) (kB+1) N ρ c₁ qh ε (base y))
    -- the supply
    (l4 : ∀ j x, dldC (D (some j)) x + cldC tg (C j) x ≤ 1)
    (fe : ∀ lo hi, 2*σ ≤ lo → hi ≤ Te → (Ioo lo hi).card - κe*hi - Ee ≤ ∑ x ∈ Ioo lo hi, (∑ j, (dldC (D (some j)) x + cldC tg (C j) x) + dldC (D none) x))
    (fl : ∀ lo hi, T₀ ≤ lo → hi + 16*(u*b') ≤ H → (Ioo lo hi).card - κl*hi - E₀ ≤ ∑ x ∈ Ioo lo hi, (∑ j, (dldC (D (some j)) x + cldC tg (C j) x) + dldC (D none) x)) :
    ∃ q, Full H a b q ∧ (∀ w ∈ S₀, q w = q₀ w) ∧ (∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H) ∧
      ∀ d z, tg d = some z → (∃ σ, q (rs z σ) + q (hd z) = H ∧ q (rs z !σ) + q (hd z) + 1 = H) ∨ (q (hd z) = z.1 ∧ ∀ w, q w + z.1 = H ∨ q w + z.1 + 1 = H → Lg w) := by
  obtain rfl : S = fun k => (D k).shp := funext fun k => (hD k).symm
  have e1 := nu.σT; have e2 := nu.Tu; have e3 := nu.Uσ; have e4 := nu.Te1; have e5 := nu.T0
  have b0 : (0:ℝ) < b' := by exact_mod_cast hb
  have h0H : 0 < H := by omega
  have hs8 : 4*σ + 8 ≤ H := by omega
  have hI0c : 0 < Ic := by omega
  have hI0 : 0 < I := by omega
  have er0 : ∀ k, 0 ≤ erS εe εD b' U j₀ mJ k := fun k => by
    cases k with
    | none => exact mul_nonneg nu.εD0 b0.le
    | some j => exact mul_nonneg (by split_ifs; exacts [nu.εe0, nu.εD0]) (Nat.cast_nonneg _)
  have hit2' : ∀ j : Fin mJ, (hitF (D (some j)) (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ (5 + if X ≤ 3*(2*(2^j.1*U)) + σ + 1 then Y.card else 0) + if X₂ ≤ 6*(2*(2^j.1*U)) + 2*σf + 2 then y₂ (6*(2*(2^j.1*U)) + 2*σf + 2) else 0 := fun j =>
    (f0.hit_bd pathB_ok.bun hU hQ hI le_rfl (hσc.trans hσf) (.inl rfl) hI0 (sb_sub η0 (x2 j))).trans (by have := f0.dns (6*(2*(2^j.1*U)) + 2*σf + 2); split_ifs <;> omega)
  have hit2 := fun j : Fin mJ => (hit2' j).trans (Nat.add_le_add_right (show _ ≤ 5 + if X ≤ 3*(2*(2^j.1*U)) + σ + 1 then yc else 0 by split_ifs <;> omega) _)
  have hit1 : (hitF (D none) (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ 3 + yc + zs := (f0.hit_bk hH (by omega) fz.up x1).trans (by omega)
  -- contacts whose length is used by the forced part
  obtain ⟨Fc, hFc⟩ : ∃ Fc : Finset ℕ, Fc = (univ.filter fun z : Fin H => ∃ d, tg d = some z ∧ d.1 ∈ lenS H a b S₀ q₀).image Fin.val := ⟨_, rfl⟩
  obtain ⟨Fa, hFa⟩ : ∃ Fa : Finset ℕ, Fa = (S₀.image q₀ ∪ Fc) ∪ ((S₀.image q₀).image (fun w => H - w) ∪ (S₀.image q₀).image fun w => H - 1 - w) := ⟨_, rfl⟩
  have hit3 := fun j : Fin mJ => con_hits (D := C j) f0 (show Y.card ≤ yc by omega) hI hIc hσc hσf oY hI0c hU hQ η1 htg (x3 j) hFc hFa
  have ce2 : ∀ j : Fin mJ, erS εe εD b' U j₀ mJ (some j) + (Fintype.card (D (some j)).Req)*(hitF (D (some j)) (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ ee j := fun j => by
    rw [eee]; exact fz.ce (Nat.le_succ _) (cq2 j) (hit2 j)
  have ce3 : ∀ j : Fin mJ, erS εe εD b' U j₀ mJ (some j) + (Fintype.card (C j).Req)*(hitF (C j) Fa ∅).card ≤ ee j := fun j => by
    rw [eee]; refine (add_le_add_left ?_ _).trans (fz.ce (r := 3) (Nat.le_succ _) qB3 le_rfl)
    exact_mod_cast (Nat.mul_le_mul_right _ (cq3 j)).trans ((one_mul _).trans_le (hit3 j))
  have ce1 : erS εe εD b' U j₀ mJ none + (Fintype.card (D none).Req)*(hitF (D none) (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ εD*b' + qZ*(3 + yc + zs : ℕ) := add_le_add_left (by exact_mod_cast Nat.mul_le_mul cq1 hit1) _
  have im : (S₀.image q₀).card ≤ nS := card_image_le.trans hS
  have pk' : RowPk (cutA a b S₀ q₀) (cutB a b S₀) (famF D) pv lk := pk
  have R' : Roles a b (famF D) pv S₀ v e m ctr sd hub uh ow γ₀ kB pt := R
  have pr {ρ i σ} (h : Act (famF D ρ) i σ) : pt (pv ρ i σ) = some (.row ρ) := (R'.row _ _).2 ⟨i, σ, h, rfl⟩
  have len₀ : ∀ l, Ins a b S₀ l → 16*(u*b') < llen a b q₀ l ∨ llen a b q₀ l ∈ Z₂.filter fun z => z + X₃ < H := fun l hl => by
    rcases f0.len l hl with h1 | h1
    · exact .inl (by omega)
    · by_cases h2 : llen a b q₀ l + X₃ < H
      · exact .inr (mem_filter.2 ⟨h1, h2⟩)
      · exact .inl (by have := fz.up; omega)
  have nW1 : zs ≤ nW ∧ n*((εD*b' + (3 + yc : ℕ)) + ∑ j : Fin mJ, ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ)))*W + (nF₀ + n*zs*W) ≤ (nW - zs : ℕ) := by
    have h1 : (0:ℝ) ≤ n*((εD*b' + (3 + yc : ℕ)) + ∑ j : Fin mJ, ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ)))*W := by
      have := nu.εe0; have := nu.εD0
      refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (sum_nonneg fun j _ => add_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))) (Nat.cast_nonneg _)
      split_ifs <;> assumption
    have h2 := nu.nU1
    have h3 : (nF₀:ℝ) + n*zs*W + zs ≤ nF := by exact_mod_cast hnF
    have h4 : zs ≤ nW := by
      have h5 : (nF:ℝ) ≤ nW := by linarith only [h1, h2]
      have h6 : nF ≤ nW := by exact_mod_cast h5
      omega
    refine ⟨h4, ?_⟩
    rw [Nat.cast_sub h4]; linarith only [h2, h3]
  have nW2 : ((nW - zs : ℕ):ℝ) ≤ nW := Nat.cast_le.2 (Nat.sub_le _ _)
  -- rows
  obtain ⟨M, g, q, st⟩ := rows_stateC h0H pal D (keyP_inj mJ) hav pk' y1 f0.part (fun ρ i σ h h1 => by have := (pr h).symm.trans ((R'.z _).2 h1); cases this)
  -- contacts
  obtain ⟨Yo, hYo1, hYo2⟩ := cons_allC h0H pal C (keyC_inj mJ) hcv one Fa y2
  obtain ⟨Yc, hYc⟩ : ∃ Yc, Yc = Yo.filter fun z => ∃ d, tg d = some z := ⟨_, rfl⟩
  have mYc {z} : z ∈ Yc ↔ z ∈ Yo ∧ ∃ d, tg d = some z := by rw [hYc, mem_filter]
  have hYd : ∀ z ∈ Yc, ∃ d, tg d = some z := fun z hz => (mYc.1 hz).2
  have hY1 : ∀ z ∈ Yc, z.1 ∉ Fa ∧ ∃ j, ((0 : Fin 4), z) ∈ (C j).X₀ ∧ col (0, z) y = some (keyC mJ j) := fun z hz => hYo1 z (mYc.1 hz).1
  obtain ⟨Us, u1, u2, u3, u4⟩ := rows_usedC st (keyP_inj mJ) (fun k z => (D k).load_nn z) er0 (s := sw) (Nw := Nw) (sb := sb) (Nb := Nb) (fun j => hNw j) hNb (fun j i hi z => by rw [w2 j]; exact and_iff_right hi) (fun i hi z => by rw [w1]; exact and_iff_right hi)
  obtain ⟨Uc, v1, v2⟩ := con_usedC (Y := Yc) (er := fun j => erS εe εD b' U j₀ mJ (some j) + (Fintype.card (C j).Req)*(hitF (C j) Fa ∅).card) inj (fun j z => (C j).load_nn z) (s := sw) (Nw := Nw) (fun j => hNw j) w3 (fun j i hi => (hYo2 j i hi).trans (Nat.cast_le.2 (card_le_card fun x hx => by
    obtain ⟨-, h1, h2, h3⟩ := (@mem_filter _ _ (_) _ _).1 hx
    have h4 := h1
    rw [w3 j] at h4
    obtain ⟨-, -, d, h5, -⟩ := h4
    exact (@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, h1, mYc.2 ⟨h2, d, h5⟩, h3⟩)))
  obtain ⟨q₁, p1, p2, p3, p4, p5, p6⟩ := con_stateC (k₀ := some none) (Kn := fun κ => ∃ j, κ = keyC mJ j) h0H pal st (pt := pt) (fun w hw => by
      rcases mem_union.1 hw with h | h
      · rw [(R'.z w).2 h]; simp
      · obtain ⟨ρ, -, h⟩ := mem_rowS.1 h; rw [(R'.row w ρ).2 h]; simp) inj Tr (fun k => by cases k <;> simp [keyP]) (fun ⟨j, h⟩ => by simp [keyC] at h) (fun k ⟨j, h⟩ => keyPC mJ k j h)
    (Y := Yc) (fun z hz => ⟨fun h => (hY1 z hz).1 (hFa ▸ mem_union_left _ (mem_union_left _ h)), hYd z hz, by obtain ⟨-, j, -, h⟩ := hY1 z hz; exact ⟨_, ⟨j, rfl⟩, h⟩⟩) (fun d z h κ ⟨j, hj⟩ => by rw [hj]; exact tied d z h j)
    (fun l hl d z hz h h1 => (hY1 z hz).1 (hFa ▸ mem_union_left _ (mem_union_right _ (by rw [hFc]; exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, d, h, h1 ▸ mem_lenS f0.part hl⟩)))))
  -- the contacts as labelled vertices
  have Rc := R'.con (Sc := Yc.image hd) (fun w hw => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hw; obtain ⟨d, h⟩ := hYd z hz; exact Tr.non z d h) (fun w hw => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hw; obtain ⟨d, h⟩ := hYd z hz; exact Tr.kid z d h)
    (fun w hw l hl => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hw; obtain ⟨d, h⟩ := hYd z hz; rw [Tr.sole z d h l hl]; exact (Tr.lnk z d h).1.imp (fun h => ⟨_, h⟩) fun ⟨x, h2, h3, _⟩ => ⟨x, h2, h3⟩) (fun w hw => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hw; obtain ⟨d, h⟩ := hYd z hz; exact Tr.npl z d h)
    (fun γ hw => by obtain ⟨z, hz, h1⟩ := mem_image.1 hw; obtain ⟨d, h⟩ := hYd z hz; exact Tr.ngc z d γ h h1.symm) (fun γ σ hw => by obtain ⟨z, hz, h1⟩ := mem_image.1 hw; obtain ⟨d, h⟩ := hYd z hz; exact Tr.ngs z d γ σ h h1.symm)
  have cC : ∀ γ, ctr γ ∉ Yc.image hd := fun γ hw => by obtain ⟨z, hz, h1⟩ := mem_image.1 hw; obtain ⟨d, h⟩ := hYd z hz; exact Tr.ngc z d γ h h1.symm
  have ptn : ∀ w ∈ Yc.image hd, pt w = none := fun w hw => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hw; obtain ⟨d, h⟩ := hYd z hz; exact Tr.non z d h
  have rS {ρ i σ} (hρ : ρ ∈ M) (h : Act (famF D ρ) i σ) : pv ρ i σ ∈ S₀ ∪ rowS (famF D) pv M := mem_union_right _ (mem_rowS.2 ⟨ρ, hρ, i, σ, h, rfl⟩)
  -- free labels next to the contacts
  have hi : ∀ d (z : Fin H), tg d = some z → 16*(u*b') < z.1 + σc := fun d z h => by
    obtain ⟨t', h1, h2, h3⟩ := htg d z h; have := tgc d z h; omega
  obtain ⟨Sx, fx, ix, sx, cx⟩ := rcv_fill h0H (Y := Yc) (rs := rs) (fun z hz z' hz' σ σ' h => by obtain ⟨d, h1⟩ := hYd z hz; obtain ⟨d', h2⟩ := hYd z' hz'; exact Rs.inj d d' z z' σ σ' h1 h2 h) ((S₀ ∪ Yc.image hd ∪ rowS (famF D) pv M).image q₁)
  have cvt : ∀ d z σ, tg d = some z → Rsd a b ctr sd hub (fun w => if w ∈ Yc.image hd then some .z else pt w) (rs z σ) := fun d z σ h => by
    have h1 := Rs.rsd d z σ h
    have np {w} (hw : Pln ctr sd hub w) : w ∉ Yc.image hd := fun h2 => by obtain ⟨z', hz', rfl⟩ := mem_image.1 h2; obtain ⟨d', h3⟩ := hYd z' hz'; exact Tr.npl z' d' h3 hw
    exact
      { non := (if_neg fun h2 => by obtain ⟨z', hz', h3⟩ := mem_image.1 h2; obtain ⟨d', h4⟩ := hYd z' hz'; exact Rs.nh d d' z z' σ h h4 h3.symm).trans h1.non
        npl := h1.npl
        ngc := h1.ngc
        ngs := h1.ngs
        par := fun l hl => by obtain ⟨p, g1, g2, g3⟩ := h1.par l hl; exact ⟨p, g1, g2, (if_neg (np g2)).trans g3⟩
        chi := fun l hl => by obtain ⟨g2, g3⟩ := h1.chi l hl; exact ⟨g2, (if_neg (np g2)).trans g3⟩
        one := h1.one }
  have sxd : ∀ w ∈ Sx, ∃ z ∈ Yc, ∃ d σ, tg d = some z ∧ w = rs z σ := fun w hw => by obtain ⟨z, hz, σ, h1, -⟩ := sx w hw; obtain ⟨d, h2⟩ := hYd z hz; exact ⟨z, hz, d, σ, h2, h1⟩
  have rcl : ∀ z ∈ Yc, ∀ x : Fin H, (x.1 = H - z.1 ∨ x.1 = H - 1 - z.1) → base y (false, x) = 2 ∧ col (0, x) y ≠ some (some none) ∧ col (0, x) y ≠ some none ∧ ∀ x', x ∈ cl3 x' → col (1, x') y = none := fun z hz x hx => by
    obtain ⟨d, h1⟩ := hYd z hz; obtain ⟨-, j, -, h2⟩ := hY1 z hz
    exact rcv d z h1 j h2 x (mem_cl3.2 (.inr hx))
  -- loads of a path family with its contacts
  obtain ⟨lf, lfn, lfs⟩ : ∃ lf : Option (Fin mJ) → ℕ → ℝ, (∀ x, lf none x = dldC (D none) x) ∧ ∀ j x, lf (some j) x = dldC (D (some j)) x + cldC tg (C j) x := ⟨fun k x => k.elim (dldC (D none) x) fun j => dldC (D (some j)) x + cldC tg (C j) x, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨ef, efn, efs⟩ : ∃ ef : Option (Fin mJ) → ℝ, ef none = erS εe εD b' U j₀ mJ none + (Fintype.card (D none).Req)*(hitF (D none) (S₀.image q₀) (lenS H a b S₀ q₀)).card ∧ ∀ j, ef (some j) = (erS εe εD b' U j₀ mJ (some j) + (Fintype.card (D (some j)).Req)*(hitF (D (some j)) (S₀.image q₀) (lenS H a b S₀ q₀)).card) + (erS εe εD b' U j₀ mJ (some j) + (Fintype.card (C j).Req)*(hitF (C j) Fa ∅).card) :=
    ⟨fun k => k.elim (erS εe εD b' U j₀ mJ none + (Fintype.card (D none).Req)*(hitF (D none) (S₀.image q₀) (lenS H a b S₀ q₀)).card) fun j => (erS εe εD b' U j₀ mJ (some j) + (Fintype.card (D (some j)).Req)*(hitF (D (some j)) (S₀.image q₀) (lenS H a b S₀ q₀)).card) + (erS εe εD b' U j₀ mJ (some j) + (Fintype.card (C j).Req)*(hitF (C j) Fa ∅).card), rfl, fun _ => rfl⟩
  obtain ⟨Ut, utn, uts⟩ : ∃ Ut : Option (Fin mJ) → Finset ℕ, Ut none = Us none ∧ ∀ j, Ut (some j) = Us (some j) ∪ Uc j := ⟨fun k => k.elim (Us none) fun j => Us (some j) ∪ Uc j, rfl, fun _ => rfl⟩
  have d0 : ∀ k x, 0 ≤ dldC (D k) x := fun k x => by unfold dldC; split_ifs; exacts [(D k).load_nn _, le_rfl]
  have c0 : ∀ j x, 0 ≤ cldC tg (C j) x := fun j x => by
    unfold cldC; split_ifs
    · cases tg ⟨H - x, by omega⟩ with
      | none => exact le_rfl
      | some z => exact (C j).load_nn _
    · exact le_rfl
  have ef0 : ∀ k, 0 ≤ ef k := fun k => by
    cases k with
    | none => rw [efn]; exact add_nonneg (er0 _) (by positivity)
    | some j => rw [efs]; exact add_nonneg (add_nonneg (er0 _) (by positivity)) (add_nonneg (er0 _) (by positivity))
  have sup : ∀ j : Fin mJ, ∀ x, lf (some j) x ≠ 0 → 2*σ < x ∧ x ≤ 6*(2*(2^j.1*U)) + 2*σ + 2 ∧ (j.1 = 0 ∨ 2^j.1*U ≤ 2*x) := fun j x h => by
    rw [lfs] at h
    by_cases h1 : dldC (D (some j)) x = 0
    · rw [h1, zero_add] at h; exact ct_cldC hU hQ (l3 j) hI hIc htg h
    · obtain ⟨h2, h3, h4⟩ := sb_dldC pathB_ok η0 hU hQ (l2 j) hI h1
      exact ⟨h2, h3, h4.imp id fun h => by omega⟩
  have cc {k j x} (h1 : x ∈ Us k) (h2 : x ∈ Uc j) : False := by
    obtain ⟨⟨d, h3, h4⟩, -⟩ := u2 k x h1
    obtain ⟨d', z, h5, h6, -, h7⟩ := v1 j x h2
    have h8 : d = d' := Fin.ext (by omega)
    subst h8
    rw [(tied d z h6 j).1 h7] at h4
    exact keyPC mJ k j (Option.some.inj h4).symm
  have dU : ∀ k k', k ≠ k' → Disjoint (Ut k) (Ut k') := by
    have cj {i j x} (h1 : x ∈ Uc i) (h2 : x ∈ Uc j) : i = j := by
      obtain ⟨d, z, h3, h4, -, h5⟩ := v1 i x h1
      obtain ⟨d', z', h6, h7, -, h8⟩ := v1 j x h2
      have h9 : d = d' := Fin.ext (by omega)
      subst h9
      have h10 := Option.some.inj (h4.symm.trans h7); subst h10
      exact keyC_inj mJ (Option.some.inj (h5.symm.trans h8))
    rintro (_ | i) (_ | j) hne
    · exact absurd rfl hne
    · rw [utn, uts]; exact disjoint_left.2 fun x h1 h2 => (mem_union.1 h2).elim (fun h => disjoint_left.1 (u1 _ _ hne) h1 h) fun h => cc h1 h
    · rw [utn, uts]; exact disjoint_left.2 fun x h2 h1 => (mem_union.1 h2).elim (fun h => disjoint_left.1 (u1 _ _ hne) h h1) fun h => cc h1 h
    · rw [uts, uts]
      refine disjoint_left.2 fun x h1 h2 => ?_
      rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
      · exact disjoint_left.1 (u1 _ _ hne) h1 h2
      · exact cc h1 h2
      · exact cc h2 h1
      · exact hne (congrArg some (cj h1 h2))
  have sq0 : 0 ≤ r₀^2/240 := by positivity
  have sq1 : 0 ≤ r₁^2/240 := by positivity
  have pwU : ∀ j : ℕ, 2^j*U = 2*(2^j*U₁) := fun j => by rw [eU]; ring
  have fin : ∀ q' : V → ℕ, Full H a b q' → (∀ w ∈ S₀ ∪ Yc.image hd ∪ rowS (famF D) pv M, q' w = q₁ w) → (∀ w ∈ Sx, q' w = fx w) → ∀ z ∈ Yc, ∀ w, q' w + z.1 = H ∨ q' w + z.1 + 1 = H → Lg w := fun q' fl k1 k2 z hz w hw => by
    obtain ⟨dz, tz⟩ := hYd z hz
    have hz0 := hi dz z tz
    rcases cx z hz (q' w) hw with h1 | ⟨w', h1, h2⟩
    · refine rcv_lg st p2 p6 fl k1 lg2 (fun w' hw' => ?_) (fun z' hz' => ?_) (fun x hx => ?_) hw (mem_image.1 h1)
      · have h4 := mem_image_of_mem q₀ hw'
        refine ⟨fun h => (hY1 z hz).1 (hFa ▸ mem_union_right _ (mem_union_left _ (mem_image.2 ⟨_, h4, by omega⟩))), fun h => (hY1 z hz).1 (hFa ▸ mem_union_right _ (mem_union_right _ (mem_image.2 ⟨_, h4, by omega⟩)))⟩
      · obtain ⟨d', h4⟩ := hYd z' hz'; have h5 := hi d' z' h4; omega
      · obtain ⟨r1, -, r3, r4⟩ := rcl z hz x hx; exact ⟨r1, r3, r4⟩
    · obtain rfl : w' = w := fl.inj ((k2 w' h1).trans h2)
      obtain ⟨z', -, d', σ', h3, h4⟩ := sxd w' h1
      rw [h4]; exact lg1 d' z' σ' h3
  suffices main : ∃ q', Full H a b q' ∧ (∀ w ∈ S₀ ∪ Yc.image hd ∪ rowS (famF D) pv M, q' w = q₁ w) ∧ (∀ w ∈ Sx, q' w = fx w) ∧ (∀ γ, ∃ σ, q' (sd γ σ) + q' (ctr γ) = H ∧ q' (sd γ !σ) + q' (ctr γ) + 1 = H) ∧
      ∀ z : {z : Fin H // (∃ d, tg d = some z) ∧ z ∉ Yc}, ∃ σ, q' (rs z.1 σ) + q' (hd z.1) = H ∧ q' (rs z.1 !σ) + q' (hd z.1) + 1 = H by
    obtain ⟨q', fl, k1, k2, k3, k4⟩ := main
    refine ⟨q', fl, fun w hw => (k1 w (mem_union_left _ (mem_union_left _ hw))).trans ((p2 w (mem_union_left _ hw)).trans (st.old w hw)), k3, fun d z h => ?_⟩
    by_cases hz : z ∈ Yc
    · exact .inr ⟨(k1 _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hz)))).trans (p6 z hz), fin q' fl k1 k2 z hz⟩
    · exact .inl (k4 ⟨z, ⟨d, h⟩, hz⟩)
  refine label_restC (Γ := Γ) (I := Ix) (cut := 16*(u*b')) (k₀ := some none) (D := D) (pv := pv) (S₀ := S₀) (S₁ := S₀ ∪ Yc.image hd) (q₀ := q₀) (v := v) (e := e) (m := m) (u := uh) (ed := ed) (ow := ow) (γ₀ := γ₀) (Bh := kB) (S₄ := S₄) (y := y) (er := erS εe εD b' U j₀ mJ) (ρ := ρ) (c₁ := c₁) (qh := qh) (ε := ε) (h₀ := 2*σ) (W := wS W Wb) (G₀ := G₀) (nT := nT) (nW := nW - zs) (e₀ := e₀) (N := N) (base := base) (col := col) (P := P) (H := H) (t := t) (rk := rk) (hub := hub)
    (M := M) (g := g) (q := q₁) (ν := fun h => if h ≤ Te then r₁^2/60 else r₀^2/60) (νc := fun h => if h ≤ Te then κe + 3*(2*δe + ηe) else κl + 3*(2*δl + ηl)) (E₁ := fun h => if h ≤ Te then Ee else E₀ + 2*(r*c)^2)
    (by omega) hV (by omega) (by omega) fr ga pal Rc hkB ho (fun k x hx => ?_) tS len₀ pg subset_union_left p1 (fun w hw => (p2 w (mem_union_left _ hw)).trans (st.old w hw))
    (fun ρ hρ i σ h => by rw [p2 _ (rS hρ h)]; exact st.val ρ hρ i σ h) p4 p5 (fun ρ hρ s i h x hx => st.hol ρ hρ s i h x (by rw [← p2 _ (rS hρ (show Act (famF D ρ) i none from ⟨s, 2, h⟩))]; exact hx)) st.few (fun Xm hXm => ?_) f0.low (fun γ hγ => ?_) (fun h h1 h2 => ?_) (fun h h1 h2 => ?_) ?_
    (fun ρ => (card_fm fun w hw => ?_).trans (hW ρ)) ((card_fm fun w hw => ?_).trans hG) (by have := nu.nT1; have := nW1.1; omega) ?_ (by have := nu.n1; linarith only [this, nW2]) nu.n2 nu.n3 ?_ nu.n5 nu.he
    (Γ₂ := {z : Fin H // (∃ d, tg d = some z) ∧ z ∉ Yc}) (c₂ := fun z => hd z.1) (s₂ := fun z σ => rs z.1 σ) (Sx := Sx) (fx := fx) ⟨fun z z' h => ?_, fun z σ z' σ' h => ?_, fun z z' σ h => ?_⟩ (fun z σ => ?_) (fun w hw => ?_) (fun z => ?_) ix (fun w hw => ?_)
  · -- hole ends are central
    cases k with
    | none =>
      rw [x1] at hx
      have h1 := (mem_filter.1 hx).2
      rw [if_neg (show ¬ (2 : Fin 4) = 0 by decide), if_neg (show ¬ (2 : Fin 4) = 1 by decide), if_pos (show (2 : Fin 4) = 2 by decide)] at h1
      dsimp only at h1
      exact mem_filter.2 ⟨mem_univ _, by omega, by omega⟩
    | some j =>
      rw [x2 j] at hx
      have h1 := (mem_filter.1 hx).2
      rw [SBun.load_c 2 (by decide) (by decide)] at h1; exact absurd h1 (lt_irrefl _)
  · -- missing deficits
    refine cnt_abs (H := H) (l := lf) (Us := Ut) (er := ef) (fun k x => ?_) (fun j x => by rw [lfs]; exact l4 j x) ef0 (U := U₁) (j₁ := j₁) (bb := T-oN) (sb := sb) (Nb := Nb) (Te := Te) (T₀ := T₀) (h₀ := 2*σ) (cut := 16*(u*b')) (x₀ := 2*T)
      (fun x hx hx' => ?_) (by rw [lfn]; unfold dldC; split_ifs; exacts [(D none).load_le b0 hc _, nu.C0]) nu.C0 (by omega) (s := sw) (Nw := Nw) nu.δe0 nu.δl0 nu.ηe0 nu.ηl0 nu.κe0 nu.κl0 nu.E0 (fun j => ⟨(nu.sw1 j).1, s1 j⟩) s2 ⟨nu.sb1.1, bwN.1⟩
      (fun j i hi => ?_) (fun i hi => ?_) (fun j x h => ?_) (fun x h => ?_) (fun j => ?_) (fun j hj => ?_) ?_ (fun j hj x hx => ?_) e5 dU (fun lo hi g1 g2 => ?_) (fun lo hi g1 g2 => ?_) nu.m1 (fun x hx => ?_) (fun k => ?_)
    · cases k with
      | none => rw [lfn]; exact d0 _ _
      | some j => rw [lfs]; exact add_nonneg (d0 _ _) (c0 _ _)
    · rw [lfn]
      by_cases h1 : x ≤ T
      · exact l1' x h1
      · unfold dldC; split_ifs with h2
        · refine (D none).load_one ?_
          rw [x1]
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_neg (show ¬ (3 : Fin 4) = 2 by decide)]
          dsimp only; omega
        · exact zero_le_one
    · rw [uts, efs, filter_union, card_union_of_disjoint (disjoint_left.2 fun x h1 h2 => cc (mem_filter.1 h1).1 (mem_filter.1 h2).1), sum_congr rfl fun x _ => lfs j x, sum_add_distrib]
      have h1 := u3 j i hi; have h2 := v2 j i hi
      push_cast; linarith
    · rw [utn, efn, sum_congr rfl fun x _ => lfn x]; exact u4 i hi
    · have h1 := sup j x h; have h2 := nu.wide j j.2; have h3 := pwU j
      refine ⟨by omega, ?_⟩
      rcases h1.2.2 with h4 | h4
      · rw [h4]; rw [h4] at h3; omega
      · omega
    · rw [lfn] at h; have h1 := l1 x h; have h2 := nu.wideb; exact ⟨by omega, by omega⟩
    · rw [efs]; exact (mul_le_mul_of_nonneg_left (add_le_add (ce2 j) (ce3 j)) (Nat.cast_nonneg _)).trans (er1 j j.2)
    · rw [efs]; exact (mul_le_mul_of_nonneg_left (add_le_add (ce2 j) (ce3 j)) (Nat.cast_nonneg _)).trans (er2 j j.2 hj)
    · rw [efn]; exact ⟨(mul_le_mul_of_nonneg_left ce1 (Nat.cast_nonneg _)).trans bwN.2.1, (mul_le_mul_of_nonneg_left ce1 (Nat.cast_nonneg _)).trans bwN.2.2⟩
    · refine by_contra fun h => ?_; have h1 := sup j x h; have h2 := nu.zero j hj; omega
    · refine (fe lo hi g1 g2).trans_eq (sum_congr rfl fun x _ => ?_); rw [lfn, sum_congr rfl fun j _ => lfs j x]
    · refine (fl lo hi g1 g2).trans_eq (sum_congr rfl fun x _ => ?_); rw [lfn, sum_congr rfl fun j _ => lfs j x]
    · obtain ⟨g1, g2, g3⟩ := hXm x hx
      refine ⟨not_le.1 fun g4 => ?_, g2⟩
      obtain ⟨l, g5, g6⟩ := f0.low x g1 g4
      exact g3 l (g5.mono (subset_union_left.trans subset_union_left)) (by rw [llen_congr (q' := q₀) (fun w hw => (p2 w (mem_union_left _ hw)).trans (st.old w hw)) g5]; exact g6)
    · have pay : ∀ k, ∀ x ∈ Us k, x ∉ Xm := fun k x h hx => by
        obtain ⟨-, l, h2, h3⟩ := u2 k x h
        exact (hXm x hx).2.2 l (h2.mono fun w hw => by rw [union_right_comm]; exact mem_union_left _ hw) (by rw [llen_congr p2 h2]; exact h3)
      have pay' : ∀ j, ∀ x ∈ Uc j, x ∉ Xm := fun j x h hx => by
        obtain ⟨d, z, h2, h3, h4, -⟩ := v1 j x h
        obtain ⟨h5, h6⟩ := p3 z h4 d h3
        exact (hXm x hx).2.2 (lc z) h5 (by rw [h6]; exact h2)
      refine disjoint_left.2 fun x hx h => ?_
      cases k with
      | none => rw [utn] at h; exact pay _ x h hx
      | some j => rw [uts] at h; exact (mem_union.1 h).elim (fun h => pay _ x h hx) fun h => pay' j x h hx
  · -- gadgets of the forced part
    have h1 : ctr γ ∈ S₀ := (mem_union.1 hγ).resolve_right (cC γ)
    have h2 : ∀ σ, sd γ σ ∈ S₀ := fun σ => (R'.z _).1 ((R'.gp γ σ).trans ((R'.z _).2 h1))
    have h3 : ∀ w ∈ S₀, q₁ w = q₀ w := fun w hw => (p2 w (mem_union_left _ hw)).trans (st.old w hw)
    obtain ⟨σ, h4, h5⟩ := mz γ h1
    exact ⟨σ, by rw [h3 _ (h2 σ), h3 _ h1]; exact h4, by rw [h3 _ (h2 !σ), h3 _ h1]; exact h5⟩
  · -- lists
    dsimp only
    split_ifs with h3
    · have := nu.U0; exact li1 h (by omega) (by omega) (by omega)
    · have := nu.T1; exact li2 h (by omega) (by omega)
  · -- lists are long enough
    have h3 := f0.blk hs8 h1 (by omega)
    obtain ⟨Bz, eB, hB⟩ := fz.pr h
    have h3' : (((RS h).filter fun x => x ∈ S₀.image q₀ ∨ H + x - h ∈ S₀.image q₀).card : ℝ) ≤ 7 + (if (X:ℝ) ≤ h then 2*(yc:ℝ) else 0) + Bz := by
      refine (Nat.cast_le.2 h3).trans ?_
      rw [Nat.cast_add, eB]
      refine add_le_add_right ?_ _
      have hY' : (Y.card : ℝ) ≤ yc := by exact_mod_cast (show Y.card ≤ yc by omega)
      by_cases h5 : X ≤ h
      · rw [if_pos h5, if_pos (Nat.cast_le.2 h5)]; push_cast; linarith
      · rw [if_neg h5, if_neg fun h6 => h5 (Nat.cast_le.1 h6)]; push_cast; linarith
    have h0 : ((2*σ : ℕ) : ℝ) ≤ h := by exact_mod_cast h1.le
    have hσ0 : (0:ℝ) < (2*σ : ℕ) := by exact_mod_cast nu.σ0
    dsimp only
    by_cases h4 : h ≤ Te
    · rw [if_pos h4, if_pos h4, if_pos h4]
      exact num_arith h3' (hB.imp_right And.right) h0 nu.a1 (by push_cast; exact nu.a2) (by linarith [nu.Ee0]) (fun h5 => nu.a3.trans (mul_le_mul_of_nonneg_left h5 sq1)) (Nat.cast_nonneg _)
    · rw [if_neg h4, if_neg h4, if_neg h4]
      have h5 : (Te:ℝ) ≤ h := by exact_mod_cast (not_le.1 h4).le
      have hy0 : (2:ℝ) ≤ yc := by exact_mod_cast (show 2 ≤ yc by omega)
      have h6 := nu.b2; have h7 := nu.E0; have h8 := nu.C0
      exact num_arith h3' (hB.imp_right And.left) h5 nu.b1 (by linarith) (by linarith) (fun _ => le_trans (by linarith) (mul_le_mul_of_nonneg_left h5 sq0)) (Nat.cast_nonneg _)
  · -- rows that are not placed
    refine le_trans ?_ nW1.2
    exact fz.rows hWb nu.εe0 nu.εD0 (hit := fun k => (hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) hit1 fun j => (hit2' j).trans (Nat.add_le_add_right (show _ ≤ 3 + yc by split_ifs <;> omega) _)
  · refine hw.imp (fun h => ?_) id
    by_cases h1 : w ∈ Yc.image hd
    · rw [if_pos h1] at h; cases h
    · rwa [if_neg h1] at h
  · obtain ⟨h, h2⟩ := hw
    refine ⟨?_, h2⟩
    by_cases h1 : w ∈ Yc.image hd
    · exact ptn w h1
    · rwa [if_neg h1] at h
  · refine lt_of_le_of_lt (Nat.cast_le.2 ?_) nu.big; gcongr
  · refine le_trans (Nat.cast_le.2 ?_) nu.n4; gcongr
  -- reserved packets and unplaced contacts
  · obtain ⟨z, ⟨d, h1⟩, h2⟩ := z; obtain ⟨z', ⟨d', h1'⟩, h2'⟩ := z'
    exact Subtype.ext (Tr.inj z z' d d' h1 h1' h)
  · obtain ⟨z, ⟨d, h1⟩, h2⟩ := z; obtain ⟨z', ⟨d', h1'⟩, h2'⟩ := z'
    obtain ⟨h3, h4⟩ := Rs.inj d d' z z' σ σ' h1 h1' h
    exact ⟨Subtype.ext h3, h4⟩
  · obtain ⟨z, ⟨d, h1⟩, h2⟩ := z; obtain ⟨z', ⟨d', h1'⟩, h2'⟩ := z'
    exact Rs.nh d' d z' z σ h1' h1 h.symm
  · obtain ⟨z, ⟨d, h1⟩, h2⟩ := z
    refine ⟨cvt d z σ h1, fun h => ?_⟩
    obtain ⟨z', hz', d', σ', h3, h4⟩ := sxd _ h
    exact h2 ((Rs.inj d d' z z' σ σ' h1 h3 h4).1 ▸ hz')
  · obtain ⟨z, -, d, σ', h3, rfl⟩ := sxd w hw; exact cvt d z σ' h3
  · obtain ⟨z, ⟨d, h1⟩, h2⟩ := z
    refine ⟨⟨(if_neg fun h => ?_).trans (Tr.non z d h1), Tr.npl z d h1, fun h => ?_⟩, fun γ => Tr.ngc z d γ h1, fun γ σ => Tr.ngs z d γ σ h1⟩
    · obtain ⟨z', hz', h3⟩ := mem_image.1 h
      obtain ⟨d', h4⟩ := hYd z' hz'
      exact h2 (Tr.inj z' z d' d h4 h1 h3 ▸ hz')
    · obtain ⟨z', -, d', σ', h3, h4⟩ := sxd _ h
      exact Rs.nh d' d z' z σ' h3 h1 h4.symm
  · obtain ⟨z, hz, σ', h1, h2, h3⟩ := sx w hw
    obtain ⟨d, h4⟩ := hYd z hz
    have h5 := hi d z h4; have h6 := z.2
    refine ⟨by omega, fun u hu e => h3 (e ▸ mem_image_of_mem _ hu), fun x hx => ?_⟩
    obtain ⟨r1, r2, -, -⟩ := rcl z hz x (by omega)
    exact ⟨r2, by rw [r1]; decide⟩

end LargeTrees.LongChains
