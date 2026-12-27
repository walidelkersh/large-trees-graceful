import LargeTrees.LongChains.Class3.FinishNumbers
import LargeTrees.LongChains.Class3.StageNumbers
import LargeTrees.LongChains.Class4.Labelling
import LargeTrees.LongChains.Layout.Labelling
import LargeTrees.LongChains.Rows.StringEndLaw

/-!
# Class 3: labelling of a layout with all constants chosen

**`lay3`**: `lay_all` for the bundle `fkb 1000` with the constants filled in. Order: `U₁` -> scale `s` (share of strings and holes; the start and its `ε` come between `U₁` and `s`) -> `kB` -> `ρ, β, ρ₂, X₀, X₁, u` -> bounds `r, c, W` of the rows -> `j₀, B` -> every `b ≥ B`.
`η`: share of the labels fixed in advance, before the size `r`, `W` of the rows; `zt`: bound for the links to one fixed label, after it.
What is left are conditions on the tree: shares, counts, the layout, the labels of the forced part.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

set_option maxHeartbeats 3200000 in
theorem lay3 : ∃ U₁ : ℕ, 2 ≤ U₁ ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ {kB : ℕ}, 1 ≤ kB → ∃ (u : ℕ) (ρ β ρ₂ X₀ X₁ η : ℝ), 0 < u ∧ 0 < ρ ∧ 0 < β ∧ 0 < ρ₂ ∧ 0 < η ∧ β ≤ s/10^30 ∧ ρ₂ ≤ β/1000 ∧ 3 ≤ β*u ∧ ρ₂ ≤ (β*s)^2/10^66 ∧ β ≤ ρ/1000 ∧ ρ₂ ≤ 1/10^66 ∧ 0 < X₀ ∧ X₀ < X₁ ∧ 2*X₁ + 3 ≤ ρ₂/48*(20*u) ∧ ∀ (r W : ℕ) (c : ℝ), 10^7 ≤ r → 160*u ≤ r → 2*10^23 ≤ c → 2 ≤ c*(ρ₂/1000) →
    ∃ zt : ℝ, 0 < zt ∧ ∃ j₀ B : ℕ, ∀ {b' T' H I mJ N m' G₀ X' X₂ y₂ L g : ℕ} {θ a₀ D lam Vs : ℝ}, B ≤ b' → 2*b' ≤ T' → T' ≤ 3*b' → 20*u*b' + 2*T' = H → I + 2*U₁ = H → 1 ≤ mJ → I ≤ 2^(mJ-1)*(2*U₁) → 2^mJ*(2*U₁) ≤ 4*H → 20*N ≤ H → L = 108000*1022 →
    ∀ {X R Γ Ix J₀ St : Type} [Fintype X] [Fintype R] [Fintype Γ] [Fintype Ix] [Fintype J₀] [Fintype St] {F : UF X}
      {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (bn (k3 j₀ ρ₂) X₀ X₁ (2*U₁) b' j)) (fkb 1000).J} {T : Tlt X} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {jv : F.P → J₀} {sn : Ix → Bool → St} (hL : 0 < L) {Z : Bulk R J₀ (EM J₀) St}, Z = Y.bulk T ctr jv sn 500 hL →
    -- the main rows: shares and bounds
    1/(2*10^14) ≤ θ → θ ≤ 1/10^14 → ((2*g : ℕ):ℝ)*θ = 28*L*Fintype.card Z.An → (Fintype.card Z.An : ℝ) = a₀*(20*u*b') → (Fintype.card Z.Ed : ℝ) = D*(20*u*b') → (Z.nl : ℝ) = lam*(20*u*b') → (Fintype.card (Z.V 1) : ℝ) = Vs*(20*u*b') →
    2/10^28*s ≤ a₀ + β/100 → a₀ + ρ₂ ≤ 2/10^28*s → 1 - 1000*a₀ ≤ lam + 14*L*a₀ → lam + 14*L*a₀ + 517*a₀ ≤ 1 - β/2 → 1 - 1000*a₀ ≤ D + 14*L*a₀ → D + 14*L*a₀ + 517.5*a₀ ≤ 1 - β/2 → Vs ≤ 2/10^4 →
    (Fintype.card R : ℝ) ≤ r*b' → 10*(2*2^L)^Fintype.card St ≤ c → Fintype.card J₀ + (Fintype.card J₀ + (Fintype.card (EM J₀) + Fintype.card St * (Fintype.card (SV 500 L) + (Fintype.card (SL 500 L) + 1)))) ≤ r →
    -- counts
    β/5*H ≤ m' → m' ≤ β/4*H → G₀ ≤ 2*β*H → 1/10^28*s*H ≤ Fintype.card Ix + ρ*H/24 → (Fintype.card Ix : ℝ) ≤ 1/10^28*s*H + ρ*H/48 → 10^60*(3*(U₁:ℝ)+1) + U₁ + 1 ≤ X' →
    -- the layout
    ∑ x, F.len x = H → (∀ x c, F.up x = some (.inl c) → (c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N) → Gads ctr sd → Y.Ok F ctr sd → T.Ok Y F ctr sd → Y.n₁ = 500+14+14*L →
    ∀ {cu : (j : Fin mJ) × Fin (bn (k3 j₀ ρ₂) X₀ X₁ (2*U₁) b' j) → FkC → X} {pu : (j : Fin mJ) × Fin (bn (k3 j₀ ρ₂) X₀ X₁ (2*U₁) b' j) → X} {po : (j : Fin mJ) × Fin (bn (k3 j₀ ρ₂) X₀ X₁ (2*U₁) b' j) → ℕ}, Y.Fo F cu pu po →
    ∀ {rp : ℕ → X × ℕ} {hh : Ix → X} {cr : Ix → R} {γ₀ : Γ}, Y.Rl F ctr sd (fkb 1000).bun (boV F (fkb 1000) cu pu po) rp m' hh cr γ₀ kB → Nam Y F jv →
    (∀ x x' c i i' e e', Y.base x = some c → Y.base x' = some c → Y.zk x = some i → Y.zk x' = some i' → sn i e = sn i' e' → i = i' ∧ e = e') →
    (∀ β, (univ.filter fun x => T.tq x ∧ Y.hf x = β).card = g) → (∀ β, (univ.filter fun x => T.tl x ∧ Y.hf x = β).card = g) →
    (∀ c, (univ.filter fun v : F.P => Y.base v.1 = some c).card ≤ W) → 3 * Fintype.card (fkb 1000).J ≤ W → (univ.filter fun v : F.P => Y.st v = .g).card ≤ G₀ →
    -- the forced part
    ∀ {S₀ : Finset F.P}, S₀ = (univ.filter fun v => Y.st v = .z) → ∀ {q₀ : F.P → ℕ} {y₀ o : ℕ} {Y₁ Y₂ Z₂ : Finset ℕ}, Y.st (F.pk F.x₀ 0) = .z → 1 < F.len F.x₀ → Fst H U₁ X' X₂ y₀ o Y₁ Y₂ Z₂ F.la F.lb S₀ q₀ → Y₁.card ≤ 3*U₁ → Y₂.card + 2*Z₂.card ≤ y₂ → b' ≤ 4*X₂ → 6*X₂ + 2 ≤ T' → (y₂:ℝ) ≤ η*b' → (S₀.card : ℝ) ≤ β/10*H →
    (∀ γ, ctr γ ∈ S₀ → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H) → Cts u b' T' H (conF F.la F.lb (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV 500 L)) × Option Bool)) S₀ q₀) (fun _ => none) (ρ₂/10^9) c zt →
    ∃ q, Full H F.la F.lb q ∧ (∀ v ∈ S₀, q v = q₀ v) ∧ ∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H := by
  obtain ⟨U₀, -, o1⟩ := outc_exists (10^25) (10^7) (ce := 2*10^23) (pe := 1/10^28) (εe := 1/10^46) (r₁ := 1/10^8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨U₁, hU₁⟩ : ∃ U₁, U₁ = U₀ + 10^60 + 10^22 := ⟨_, rfl⟩
  refine ⟨U₁, by omega, fun {s} s0 s1 {kB} hkB => ?_⟩
  obtain ⟨ρ, c₁, ρ0, c0, o2⟩ := o1 (q := 1/10^28*s) (by positivity) (by linarith only [s1]) (kB+1) (by omega)
  obtain ⟨β, ρ₂, X₀, X₁, u, m, P, sr, sm, sβ⟩ := pre4_scaled (U₀ + 10^60) hkB ρ0 c0 s0 s1
  rw [← hU₁] at P
  have r0 := P.r20
  have r2 := P.r21
  have r3 : ρ₂ ≤ s/10^66 := by
    have βs1 : β*s ≤ s := mul_le_of_le_one_left s0.le P.β1
    have s2 : (β*s)^2 ≤ s := by rw [pow_two]; exact (mul_le_of_le_one_left (mul_nonneg P.β0.le s0.le) (βs1.trans s1)).trans βs1
    linarith only [sr, s2]
  have β0 := P.β0
  have hU1 : 0 < U₁ := by omega
  have U1 : (10:ℝ)^60 ≤ U₁ := by exact_mod_cast (by omega : 10^60 ≤ U₁)
  have uR : (1:ℝ) ≤ u := by linarith only [P.u3, P.m1]
  have hu : 0 < u := by exact_mod_cast (zero_lt_one.trans_le uR)
  obtain ⟨n, Nl, Nb, εB, eB0, hj'⟩ := mid4_two (u := u) β0 (by positivity : 0 < ρ₂/10^12) (3 * Fintype.card (fkb 1000).J)
  obtain ⟨_, -, -, hj0⟩ := hj' 0 0 0
  obtain ⟨_, -, Q0⟩ := hj0 0
  obtain ⟨η, η0, hη⟩ := frz_num (A := 1200) (qB := Fintype.card (fkb 1000).J + Fintype.card (FkF ⊕ Fin ((fkb 1000).n-1))) (r₀ := 1/(4*10^30)*(β*s)) (r₁ := 1/10^8) (by norm_num) eB0 (by positivity) (by positivity) Q0.e4
  have hβρ : β ≤ ρ/1000 := by
    have h1 : (2700:ℝ) ≤ 300*((kB:ℝ)+2)^2 := by
      have : (1:ℝ) ≤ kB := by exact_mod_cast hkB
      nlinarith
    have h2 := P.b2
    nlinarith
  have hX0pos : 0 < X₀ := by linarith only [P.x1, P.m1]
  refine ⟨u, ρ, β, ρ₂, X₀, X₁, η, hu, ρ0, β0, r0, η0, sβ, P.r22, P.u2, sr, hβρ, P.r21, hX0pos, P.x2, P.u1, fun r W c cr c160 cc cc0 => ?_⟩
  obtain ⟨εD, e0, eDB, hj⟩ := hj' r W (3*U₁)
  obtain ⟨zt, zt0, T₁, -, go⟩ := o2 n r (c := c) (p₀ := ρ₂/10^9) (ε := εD) (r₀ := 1/(4*10^30)*(β*s)) (εq := ρ/12) (by omega) (by linarith only [cc]) (by positivity) (by linarith only [r2]) e0 (by positivity) (by positivity)
  obtain ⟨j₀, Q, QB⟩ := hj T₁
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = W*(n*((3 + 3*U₁ + 2^j₀*(2*U₁) : ℕ):ℝ) + 1) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨B₁, h1⟩ := ex_big (40*u) (by positivity : 0 < ρ₂/48)
  obtain ⟨B₂, h2⟩ := ex_big (Nb*(r*((3 + 3*U₁ : ℕ):ℝ))) (by positivity : 0 < ρ₂/200)
  obtain ⟨B₃, h3⟩ := ex_big (2*((40*(u:ℝ)+4)*(20*u) + 2*(r*c)^2) + 3 + 2*(3*U₁ : ℕ)) (by positivity : (0:ℝ) < 1/10^64*(β*s)^2)
  obtain ⟨B₄, h4⟩ := scales_small A A0 (by positivity : 0 < β/20)
  obtain ⟨B₅, h5⟩ := hη (2*U₁) U₁ j₀
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = 58982400*(2^j₀*(2*U₁)) + 2*U₁ + 2 + 4800*(2*U₁+1) := ⟨_, rfl⟩
  refine ⟨zt, zt0, j₀, B₁ + B₂ + B₃ + B₄ + B₅ + (U₁ + 1800*(2^j₀*(2*U₁)) + 2) + (3*T₀ + 6), ?_⟩
  intro b' T' H I mJ N m' G₀ X' X₂ y₂ L g θ a₀ D lam Vs hB t2 t3 hH hI hm top hJ g6 hLL X R Γ Ix J₀ St _ _ _ _ _ _ F Y T ctr sd jv sn hL Z hZ θ1 θ2 θe ha hD hlam hV a1 a2 l1 l2 d1 d2 V3 cR cS cQ g1 g2 g3 i1 i2 hX
    hlen hcon ga ok tk hn cu pu po fo rp hh cr' γ₀ rl hjv hsn hq hl w1 w2 w3 S₀ hS q₀ y₀ o Y₁ Y₂ Z₂ tS l0 f0 hY hY₂ hX₂ hX₃ hη₂ nS mz ct
  have b0 : 0 < b' := by omega
  have bR : (0:ℝ) < b' := by exact_mod_cast b0
  have p1 : 2^j₀ ≤ 2^j₀*(2*U₁) := Nat.le_mul_of_pos_right _ (by omega)
  have LR : (L:ℝ) = 108000*1022 := by rw [hLL]; norm_num
  have uT : 3*T' ≤ 2*(u*b') := by
    have h1 : (5:ℝ) ≤ u := by linarith only [P.u3, P.m1]
    have h2 : 5 ≤ u := by exact_mod_cast h1
    have h3 := Nat.mul_le_mul_right b' h2; omega
  have B3 := h1 b' (by omega)
  obtain ⟨hw, hs, Ae, Ce, τ, e₃, α, G, κ, e', K, C₀, la, ρ₀, ζL, v₀, v₁, ε, sL, sD, nu⟩ := stage3 (Z := Z) P s0 s1 sr sm sβ Q (U := 2*U₁) (g := 2*g) rfl U1 B3 b0 hH hI uT t3 (by omega) (by omega) hLL θ1 θ2 θe rfl ha hD hlam hV a1 a2 l1 l2 d1 d2 V3
  have ln := low3 P Q (U := 2*U₁) rfl U1 (b := b') t2 t3 hI (by omega) hm top
  have pn := sup3 P Q (U := 2*U₁) rfl U1 (T := T') (mJ := mJ) (T₀ := T₀) hT₀.ge
  obtain ⟨cP, cb, cp, -, cE⟩ := cen_ok (T := T') (H := H) hu b0 hH (q' := 1/10^28*s) (p₀ := ρ₂/10^9) (a := a₀) (An := Fintype.card Z.An) (by positivity) (by positivity) (by linarith only [a1, sβ, s0]) ha (by linarith only [a2, r0])
  have fn := fams3 (Z := Z) P Q (U := 2*U₁) rfl U1 (I := I) (mJ := mJ) (P₀ := cenL hu b0) (P₁ := cenL hu b0) cb cb (by rw [hZ]; exact Lay.bulk_inj ok tk.toWk ga hjv fun γ σ u h => (rl.nbs γ σ u h).1) cr cc cc0 cR c160 cS cQ
  have hE : ((Fintype.card Z.Ed : ℕ):ℝ) ≤ 20*u*b' := by
    rw [hD]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [LR] at d2; linarith only [d2, a1, s0, sβ, β0]
  have B6 : W*(n*(((3 + 3*U₁ + 2^j₀*(2*U₁) : ℕ):ℝ)*(mJ+1)) + 1) ≤ β/20*H := by
    have h5 := h4 mJ H ((Nat.le_mul_of_pos_right _ (by omega)).trans hJ) (by omega)
    refine le_trans ?_ h5
    have h6 : (0:ℝ) ≤ W*mJ := by positivity
    rw [hA]; linarith only [h6]
  obtain ⟨-, zD1, zD0, -⟩ := tier3 (ρ := ρ₂) (la := 0) (l := 0) (ε := 0) (ι := ρ₂/10^11) (f := 0) (p₀ := 0) r0 (by linarith only [r2]) le_rfl (by positivity) le_rfl (by positivity) le_rfl (by positivity) (by positivity) le_rfl (by positivity) (by positivity)
  obtain ⟨nF, fz, hF⟩ := h5 b' (by omega) e0.le eDB hX₂ hX₃ hJ hη₂
  obtain ⟨nW, nT, sn'⟩ := sid3 P s0 s1 sr Q QB (U := 2*U₁) (X := X') (T₀ := T₀) (c := c) (κl' := 1 - kb3 ρ₂*(1 + 6*(ρ₂/1000))*(fkb 1000).bun.len (ρ₂/10^11) + ρ₂/50) (εq := ρ/12) (Uo := U₀) rfl U1 (by omega) b3_card (by push_cast; exact hX) t2 t3 hH hJ (by omega) (by omega) B3 (h2 b' (by omega)) (h3 b' (by omega)) B6
    (by linarith only [zD1, r0]) (by linarith only [zD0, r0]) hE le_rfl g1 g2 g3 nS hF i1 i2
  exact lay_all (K := fkb 1000) (Y := Y) (T := T) hL hZ hu b0 hH hI hw (fkb_ok (by norm_num)) (le_trans (by positivity) θ1) (θ2.trans (by norm_num)) hs nu cP cP cp cE fn ln (by convert pn) sn' go (by linarith only [mul_le_mul P.β1 s1 s0.le zero_le_one]) (by omega) (by have := Q.j1; omega) (by have := Q.j1; omega) (Q.j1.trans p1) g6 hkB
    hlen hcon ga ok tk hn fo rl hjv hsn hq hl w1 w2 w3 hS tS l0 f0 hY hY₂ le_rfl fz mz rfl ct

end LargeTrees.LongChains
