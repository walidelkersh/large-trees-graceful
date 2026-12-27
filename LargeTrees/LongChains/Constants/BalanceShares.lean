import LargeTrees.LongChains.Stage.GeneralBoundary

/-!
# Classes 3/4: the balance conditions as inequalities between shares

`M = 20ub`. Shares: `lam` labels, `D` main lengths, `a` strings, `V` centres per place of the main window; `η`: bound of the small terms, `η₂`: finer bound of those without the list share `r₀` (the finish needs `1 - ζD` small against `r₀²`, so `ζD` may only be bounded by `η₂`). **`gen_ok`**: `GenNum` holds if
`lam + 14La + (q+14)a + 9q' + 12η ≤ 1`, `D + 14La + (q+16)a + 8q' + 16η ≤ 1` (room), `1 + η ≤ lam + 14La + Ka`, `1 + 10η ≤ D + 14La + 2(q+10)a` (enough), and `L` is large against `K`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
/-- The total weight of the profile is almost `2N`. -/
theorem tw_rat {u : ℕ} {X₀ X₁ η : ℝ} (hu : 0 < u) (x0 : 0 < X₀) (x2 : X₀ < X₁) (η0 : 0 < η) (η1 : η ≤ 1/10) (e1 : 2*X₁ + 3 ≤ η*(20*u)) :
    0 < tw (20*u) X₀ X₁ ∧ tw (20*u) X₀ X₁ ≤ 2*(20*u) ∧ 2*(20*u) ≤ (1+η)*tw (20*u) X₀ X₁ := by
  have u0 : (1:ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨t1, t2⟩ := tw_bounds (N := 20*u) (X₀ := X₀) (X₁ := X₁) x0 x2 (by omega)
  have cN : ((20*u : ℕ) : ℝ) = 20*u := by push_cast; ring
  rw [cN] at t1 t2
  have h1 : (2-η)*(20*u) ≤ tw (20*u) X₀ X₁ := by linarith only [t1, e1]
  have h2 : (0:ℝ) < (2-η)*(20*u) := mul_pos (by linarith only [η1]) (by linarith only [u0])
  refine ⟨h2.trans_le h1, by linarith only [t2], ?_⟩
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith only [η0] : 0 ≤ 1+η)
  have h4 : 0 ≤ (η - η*η)*(20*u) := mul_nonneg (by nlinarith only [η0, η1]) (by linarith only [u0])
  linarith only [h3, h4]

theorem mul_rat {x r η : ℝ} (hx : 0 ≤ x) (h1 : 1 ≤ r) (h2 : r ≤ 1 + η) : x ≤ x*r ∧ x*r ≤ x + η*x :=
  ⟨le_mul_of_one_le_right hx h1, (mul_le_mul_of_nonneg_left h2 hx).trans_eq (by ring)⟩

/-- A string factor. -/
theorem str_rat {u b a M x η : ℝ} (u0 : 1 ≤ u) (b0 : 0 < b) (MN : M = 20*u*b) (ha : 0 ≤ a) (hx : 0 ≤ x) (h : 1 ≤ η*(20*u)) (η1 : η ≤ 1/10) :
    a*x ≤ (a*M)*(2*x/((40*u-1)*b)) ∧ (a*M)*(2*x/((40*u-1)*b)) ≤ a*x + η*(a*x) := by
  have w0 : (0:ℝ) < 40*u-1 := by linarith only [u0]
  have e : (a*M)*(2*x/((40*u-1)*b)) = a*x*(40*u/(40*u-1)) := by rw [MN]; field_simp; ring
  rw [e]
  exact mul_rat (mul_nonneg ha hx) ((one_le_div w0).2 (by linarith only [])) ((div_le_iff₀ w0).2 (by linarith only [h, η1]))

/-- The terms of `BalNum.eb`. -/
theorem eb_eq {N b M x l g V mm lam B : ℝ} (hN : 0 < N) (hb : 0 < b) (hM : M = N*b) (hm : 0 < mm) :
    (3*(lam*M)*(1/N*l) + 3*g*(1/N*x + B*(1/N*l)) + V*M*(8*(1/N)/mm))/b = 3*lam*l + 3*(g/M)*(x + B*l) + 8*V/mm := by
  rw [hM]; field_simp; ring

/-- The terms of `GenNum.ce`. -/
theorem ce_eq {N b M W V x : ℝ} (hN : 0 < N) (hb : 0 < b) (hM : M = N*b) (hW : 0 < W) : V*M*((4/W + 1/N*x)/b) = V*(2*(2*M/(W*b))) + V*x := by
  rw [hM]; field_simp; ring

theorem e3_eq {N b M g l x : ℝ} (hN : 0 < N) (hb : 0 < b) (hM : M = N*b) : g*(1/N*l)*x/b = g*l*x/M := by
  rw [hM]; field_simp
variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St}

omit [DecidableEq St] in
set_option maxHeartbeats 1000000 in
/-- **`GenNum` from inequalities between the shares.** -/
theorem gen_ok {u b T H m q L g Nc : ℕ} {θ X₀ X₁ p₁ q' p₀ pe r₀ r₁ la lo ζL ζD a D lam V η η₂ η₃ l Kc M Θ Ξ : ℝ} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hT : 3*T ≤ 2*(u*b)) (hT3 : T ≤ 3*b) (hM : M = 20*u*b)
    (x1 : 1 ≤ X₀) (x2 : X₀ < X₁) (x4 : X₁ ≤ 4*u-1) (hL : 1 ≤ L) (l0 : 0 ≤ l) (hθ : 0 < θ) (θe : g*θ = 28*L*Fintype.card Z.An)
    (Θ0 : 0 ≤ Θ) (Ξ0 : 0 ≤ Ξ) (hθ2 : θ ≤ 1/2) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) (1/(20*u : ℕ)) (1/(20*u : ℕ)*l))
    -- shares
    (ha : (Fintype.card Z.An : ℝ) = a*M) (hD : (Fintype.card Z.Ed : ℝ) = D*M) (hlam : (Z.nl : ℝ) = lam*M) (hV : (Fintype.card (Z.V 1) : ℝ) = V*M) (a0 : 0 < a)
    -- small terms
    (η20 : 0 < η₂) (η23 : η₂ ≤ η₃) (η3 : η₃ ≤ η) (η1 : η ≤ 1/10) (e1f : 2*X₁ + 3 ≤ η₂*(20*u)) (e3 : 14*L*a*Θ ≤ η*θ) (e4f : g*l*Ξ ≤ η₂*M)
    (e5 : 3*lam*l + 3*(g/M)*(12*θ^2 + 4/(2*m+1) + 19*l) + 8*V/(2*m+1) ≤ η) (e6f : 40*u ≤ η₂*b) (e7s : ζL*la + r₀ + 4*((Nc+1)*p₀) ≤ η₃) (e7f : ζD*la + (Nc+1)*p₀ ≤ η₂) (e8 : 12*θ^2 + 4/(2*m+1) + 17*l ≤ 1/2)
    (hp1 : p₁*M ≤ 10) (p0 : 0 ≤ p₀) (pp : p₀ ≤ pe) (r0 : 0 ≤ r₀) (r1 : 0 ≤ r₁) (la0 : 0 ≤ la) (L0 : 0 ≤ ζL) (L1 : ζL ≤ 1) (D0 : 0 ≤ ζD) (q0 : 0 < q') (q1 : q' < 1/10000)
    -- room and supply
    (h1 : lam + 14*L*a + (q+14)*a + 12*η ≤ 1) (h1s : lam + 14*L*a + (q+13)*a + 8*q' + 5*η₃ ≤ 1) (h2 : 1 + η ≤ lam + 14*L*a + Kc*a) (h3 : D + 14*L*a + (q+14)*a + 12*η ≤ 1) (h3s : D + 14*L*a + (q+14)*a + 7*q' + 8*η₂ ≤ 1) (h4 : 1 + 10*η ≤ D + 14*L*a + 2*(q+10)*a)
    (h5 : 900*q' + (q+30)*a + 10*η ≤ Kc*a) (h5' : 2*(q+11) ≤ Kc) (h6 : 14*L*a ≤ D) (h7 : ζL + 14*L*a ≤ 1) (h8 : ζD + 6*η₂ ≤ 1) (h8' : 1 + 10*η ≤ ζD + 2*(q+10)*a) (h9 : 3*V + pe ≤ 0.001) (h10 : lo + 808*q' + r₁ + 4*((Nc+1)*pe) ≤ 1) (h11 : 108000*Kc ≤ L) :
    ∃ Ae Ce τ e₃ α G κ e K C₀ ρ₀ v₀ v₁ ε sL sD : ℝ, GenNum Z u b T H m q L g Nc θ (1/(20*u : ℕ)) (1/(20*u : ℕ)*l) X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e p₁ K C₀ q' p₀ pe r₀ r₁ la lo ρ₀ ζL ζD v₀ v₁ ε sL sD := by
  have u0 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have b0 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have b1 : (0:ℝ) < b := by linarith only [b0]
  have cN : ((20*u : ℕ) : ℝ) = 20*u := by push_cast; ring
  have cM : ((20*(u*b) : ℕ) : ℝ) = M := by rw [hM]; push_cast; ring
  have cM' : ((16*(u*b) : ℕ) : ℝ) = 4/5*M := by rw [hM]; push_cast; ring
  have N0 : (0:ℝ) < 20*u := by linarith only [u0]
  have M0 : 0 < M := by rw [hM]; exact mul_pos N0 b1
  have η2 : η₂ ≤ η := η23.trans η3
  have η0 : 0 < η := η20.trans_le η2
  have e7 : ζL*la + r₀ + 4*((Nc+1)*p₀) ≤ η := e7s.trans η3
  have e1 : 2*X₁ + 3 ≤ η*(20*u) := e1f.trans (mul_le_mul_of_nonneg_right η2 N0.le)
  have e4 : g*l*Ξ ≤ η*M := e4f.trans (mul_le_mul_of_nonneg_right η2 M0.le)
  have e6 : 40*u ≤ η*b := e6f.trans (mul_le_mul_of_nonneg_right η2 b1.le)
  have e7' : ζD*la + (Nc+1)*p₀ ≤ η := e7f.trans η2
  have LL : (1:ℝ) ≤ L := by exact_mod_cast hL
  have La : 0 ≤ 14*(L:ℝ)*a := by positivity
  have qa : 0 ≤ (q:ℝ)*a := by positivity
  have mm : (0:ℝ) < 2*m+1 := by positivity
  have D1 : 0 ≤ D := La.trans h6
  have V0 : 0 ≤ V := nonneg_of_mul_nonneg_left (hV ▸ Nat.cast_nonneg _ : 0 ≤ V*M) M0
  have lam0 : 0 ≤ lam := nonneg_of_mul_nonneg_left (hlam ▸ Nat.cast_nonneg _ : 0 ≤ lam*M) M0
  have g0 : (0:ℝ) ≤ g := Nat.cast_nonneg _
  have ρ0 : 0 ≤ (Nc+1)*p₀ := by positivity
  have x10 : 0 ≤ X₁ := by linarith only [x1, x2]
  obtain ⟨W0, W1, W2⟩ := tw_rat hu (by linarith only [x1]) x2 η0 η1 e1
  obtain ⟨r, hr⟩ : ∃ r, r = 2*M/(tw (20*u) X₀ X₁*b) := ⟨_, rfl⟩
  have Wb : 0 < tw (20*u) X₀ X₁*b := mul_pos W0 b1
  have r1' : 1 ≤ r := by rw [hr, le_div_iff₀ Wb, hM]; linarith only [mul_le_mul_of_nonneg_right W1 b1.le]
  have r2 : r ≤ 1 + η := by rw [hr, div_le_iff₀ Wb, hM]; linarith only [mul_le_mul_of_nonneg_right W2 b1.le]
  have hN1 : 1 ≤ η*(20*u) := by linarith only [e1, x10]
  -- shares are at most 1
  have s1 : D ≤ 1 := by linarith only [h3, La, qa, a0, q0, η0]
  have s2 : 14*(L:ℝ)*a ≤ 1 := by linarith only [h3, D1, qa, a0, q0, η0]
  have s4 : lam ≤ 1 := by linarith only [h1, La, qa, a0, q0, η0]
  have s5 : a ≤ 1/14 := by linarith only [h3, La, D1, qa, a0, q0, η0]
  have s6 : a*((q:ℝ)+15) ≤ 1 := by linarith only [h3, La, mul_le_mul_of_nonneg_right LL a0.le, D1, a0, q0, η0]
  have s7 : a*((q:ℝ)+12) ≤ 1 := by linarith only [s6, a0]
  have s8 : a*((q:ℝ)+11) ≤ 1 := by linarith only [s6, a0]
  have t1 : η*D ≤ η := mul_le_of_le_one_right η0.le s1
  have t2 : η*(14*(L:ℝ)*a) ≤ η := mul_le_of_le_one_right η0.le s2
  have t4 : η*lam ≤ η := mul_le_of_le_one_right η0.le s4
  have t5 : η*a ≤ η*(1/14) := mul_le_mul_of_nonneg_left s5 η0.le
  have t6 : η*(a*((q:ℝ)+15)) ≤ η := mul_le_of_le_one_right η0.le s6
  have t7 : η*(a*((q:ℝ)+12)) ≤ η := mul_le_of_le_one_right η0.le s7
  have t8 : η*(a*((q:ℝ)+11)) ≤ η := mul_le_of_le_one_right η0.le s8
  have ηη : η*η ≤ η*(1/10) := mul_le_mul_of_nonneg_left η1 η0.le
  -- the constants
  have gθ : g*θ = 28*L*(a*M) := by rw [θe, ha]
  obtain ⟨Ae, hAe⟩ : ∃ x : ℝ, x = 2*Fintype.card Z.Ed/(tw (20*u) X₀ X₁*b) := ⟨_, rfl⟩
  obtain ⟨Ce, hCe⟩ : ∃ x : ℝ, x = g*θ/(tw (20*u) X₀ X₁*b) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ x : ℝ, x = g*Θ/(tw (20*u) X₀ X₁*b) := ⟨_, rfl⟩
  obtain ⟨e₃, he₃⟩ : ∃ x : ℝ, x = g*(1/(20*u : ℕ)*l)*Ξ/b := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ x : ℝ, x = 2*Fintype.card Z.An/(tw (20*u) X₀ X₁*b) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ x : ℝ, x = Fintype.card Z.An * (2*((q:ℝ)+11)/((40*u-1)*b)) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = 2*Z.nl/(tw (20*u) X₀ X₁*b) := ⟨_, rfl⟩
  have A' : Ae = D*r := by rw [hAe, hr, hD]; ring
  have C' : Ce = 14*L*a*r := by rw [hCe, hr, gθ]; ring
  have α' : α = a*r := by rw [hα, hr, ha]; ring
  have κ' : κ = lam*r := by rw [hκ, hr, hlam]; ring
  have aA := mul_rat D1 r1' r2; have aC := mul_rat La r1' r2; have aα := mul_rat a0.le r1' r2; have aκ := mul_rat lam0 r1' r2
  rw [← A'] at aA; rw [← C'] at aC; rw [← α'] at aα; rw [← κ'] at aκ
  have τ' : τ ≤ 1.1*η := by
    obtain ⟨X, hX⟩ : ∃ X, X = 14*L*a*Θ/θ := ⟨_, rfl⟩
    have h : τ = X*r := by
      have hg : (g:ℝ) = 28*L*(a*M)/θ := by rw [eq_div_iff hθ.ne', gθ]
      rw [hτ, hr, hg, hX]; ring
    have h2 : X ≤ η := by rw [hX]; exact (div_le_iff₀ hθ).2 e3
    have h3 : 0 ≤ X := by rw [hX]; positivity
    rw [h]; linarith only [(mul_rat h3 r1' r2).2, h2, mul_le_mul_of_nonneg_left h2 η0.le, ηη]
  have e₃' : e₃ ≤ η := by rw [he₃, e3_eq (M := M) (by rw [cN]; exact N0) b1 (by rw [cN]; exact hM)]; exact (div_le_iff₀ M0).2 e4
  have e₃f : e₃ ≤ η₂ := by rw [he₃, e3_eq (M := M) (by rw [cN]; exact N0) b1 (by rw [cN]; exact hM)]; exact (div_le_iff₀ M0).2 e4f
  have G1 := str_rat u0 b1 hM a0.le (by positivity : (0:ℝ) ≤ (q:ℝ)+11) hN1 η1
  rw [← ha, ← hG] at G1
  have G12 := (str_rat u0 b1 hM a0.le (by positivity : (0:ℝ) ≤ (q:ℝ)+12) hN1 η1).2
  have G15 := (str_rat u0 b1 hM a0.le (by positivity : (0:ℝ) ≤ (q:ℝ)+15) hN1 η1).2
  have Cn : 0 ≤ Ce := La.trans aC.1
  have αn : 0 ≤ α := a0.le.trans aα.1
  have κn : 0 ≤ κ := lam0.trans aκ.1
  have C1 : Ce ≤ 1.1 := by linarith only [aC.2, t2, s2, η1]
  have αC : α + Ce ≤ 1.2 := by linarith only [aα.2, t5, s5, C1, η1]
  have κ1 : κ ≤ 1.1 := by linarith only [aκ.2, t4, s4, η1]
  -- small terms
  have E' : 2*(D*M)/(b:ℝ)^2 ≤ η := by
    have h : 2*(D*M)/(b:ℝ)^2 = D*(40*u/b) := by rw [hM]; field_simp; ring
    have h2 : 40*u/(b:ℝ) ≤ η := (div_le_iff₀ b1).2 e6
    rw [h]; linarith only [mul_le_mul_of_nonneg_left h2 D1, t1]
  have E0 : 0 ≤ 2*(D*M)/(b:ℝ)^2 := by positivity
  have Ef : 2*(D*M)/(b:ℝ)^2 ≤ η₂ := by
    have h : 2*(D*M)/(b:ℝ)^2 = D*(40*u/b) := by rw [hM]; field_simp; ring
    have h2 : 40*u/(b:ℝ) ≤ η₂ := (div_le_iff₀ b1).2 e6f
    rw [h]; linarith only [mul_le_mul_of_nonneg_left h2 D1, mul_le_of_le_one_right η20.le s1]
  have bM : (b:ℝ) ≤ M := by rw [hM]; linarith only [mul_le_mul_of_nonneg_right (by linarith only [u0] : (1:ℝ) ≤ 20*u) b1.le]
  have M1 : 40 ≤ η*M := by linarith only [mul_le_mul_of_nonneg_left bM η0.le, e6, u0]
  have bX : b*(2*X₁+3) ≤ η*M := by rw [hM]; linarith only [mul_le_mul_of_nonneg_left e1 b1.le]
  have b5 : (b:ℝ) ≤ η*M := by linarith only [bX, mul_nonneg b1.le x10, b1]
  have ξ1 : X₁/(20*u) ≤ η*(1/2) := by rw [div_le_iff₀ N0]; linarith only [e1]
  have ξ0 : 0 ≤ X₁/(20*(u:ℝ)) := by positivity
  have ξ3 : (2*X₁+3)/(20*u) ≤ η := by rw [div_le_iff₀ N0]; exact e1
  have y1 : 2*(α+Ce)*(X₁/(20*u)) ≤ 1.2*η := by
    have h := mul_le_mul αC ξ1 ξ0 (by norm_num); linarith only [h]
  have y1f : 2*(α+Ce)*(X₁/(20*u)) ≤ 1.2*η₂ := by
    have h1 : X₁/(20*u) ≤ η₂*(1/2) := by rw [div_le_iff₀ N0]; linarith only [e1f]
    have h := mul_le_mul αC h1 ξ0 (by norm_num); linarith only [h]
  have y2 : Ce*(2*X₁+3)/(20*u) ≤ 1.1*η := by
    rw [mul_div_assoc]; linarith only [mul_le_mul_of_nonneg_left ξ3 Cn, mul_le_mul_of_nonneg_right C1 η0.le]
  have y3 : 2*(a*M)/(20*u*b) = 2*a := by rw [← hM]; field_simp; ring
  have y4 : a*M*(14*L/M) = 14*L*a := by field_simp; ring
  have y5 : a*M*(2/M) = 2*a := by field_simp; ring
  have y6 : a*M*p₁ ≤ 10*a := by linarith only [mul_le_mul_of_nonneg_left hp1 a0.le]
  have bXf : b*(2*X₁+3) ≤ η₂*M := by rw [hM]; linarith only [mul_le_mul_of_nonneg_left e1f b1.le]
  have b5f : 5*(b:ℝ) ≤ η₂*M := by linarith only [bXf, mul_le_mul_of_nonneg_left (x1.trans x2.le) b1.le]
  have qH : q'*H ≤ q'*M + η₂*M/1000 := by
    have h : (H:ℝ) ≤ M + 6*b := by
      have h1 : (20:ℝ)*u*b + 2*T = H := by exact_mod_cast hH
      have h2 : (T:ℝ) ≤ 3*b := by exact_mod_cast hT3
      rw [hM]; linarith only [h1, h2]
    have h3 := mul_le_mul_of_nonneg_left h q0.le
    have h4 := mul_le_mul_of_nonneg_right q1.le b1.le
    linarith only [h3, h4, b5f, b1]
  have qM : 0 ≤ q'*M := mul_nonneg q0.le M0.le
  have ηM : 0 ≤ η*M := mul_nonneg η0.le M0.le
  have ηMf : 0 ≤ η₂*M := mul_nonneg η20.le M0.le
  have η3M := mul_le_mul_of_nonneg_right η23 M0.le
  have M1f : 40 ≤ η₂*M := by linarith only [mul_le_mul_of_nonneg_left bM η20.le, e6f, u0]
  have aM : 0 ≤ a*M := mul_nonneg a0.le M0.le
  have z1 : ζL*(b*(2*X₁+3)/2) ≤ η₂*M/2 := by
    have h : 0 ≤ b*(2*X₁+3)/2 := by positivity
    linarith only [mul_le_of_le_one_left h L1, bXf]
  have z2 : κ*b*(2*X₁+3)/2 ≤ 0.55*(η₂*M) := by
    have h : 0 ≤ b*(2*X₁+3) := by positivity
    linarith only [mul_le_mul_of_nonneg_right κ1 h, bXf]
  have z3 := mul_le_mul_of_nonneg_right e7s M0.le
  have z4 := mul_le_mul_of_nonneg_right e7f M0.le
  have z5 : 32*u*(D*M)/b ≤ η₂*M := by
    have h : 32*u*(D*M)/(b:ℝ) = 0.8*((40*u/b)*D)*M := by ring
    have h2 : 40*u/(b:ℝ) ≤ η₂ := (div_le_iff₀ b1).2 e6f
    have h3 : (40*u/(b:ℝ))*D ≤ η₂ := by linarith only [mul_le_mul_of_nonneg_right h2 D1, mul_le_of_le_one_right η20.le s1]
    rw [h]; linarith only [mul_le_mul_of_nonneg_right h3 M0.le, ηMf]
  have z6 := mul_le_mul_of_nonneg_right Ef M0.le
  have h1M := mul_le_mul_of_nonneg_right h1s M0.le
  have h3M := mul_le_mul_of_nonneg_right h3s M0.le
  have pe0 : 0 ≤ pe := p0.trans pp
  refine ⟨Ae, Ce, τ, e₃, α, G, κ, η, Kc*a, 3*Kc, (Nc+1)*p₀, ζL*la + 808*q' + r₀ + 4*((Nc+1)*p₀), ζD*la + 896*q' + (Nc+1)*p₀, ζD*la + (Nc+1)*p₀ + 2*Fintype.card Z.Ed/(b:ℝ)^2,
    8*(q'*H) + ζL*(b*(2*X₁+3)/2) + (ζL*la + r₀ + 4*((Nc+1)*p₀))*(20*(u*b) : ℕ), 7*(q'*H) + (ζD*la + (Nc+1)*p₀)*(16*(u*b) : ℕ), rfl, rfl, rfl, rfl, rfl, rfl, ?_,
    fun nd ok lb no => ⟨lb.cov hu hb hH ok hθ.le hθ2 hw hs hκ ?_, fun D hD => by rw [hAe, hCe, hτ, he₃]; exact no.near D hD, no.nn, no.far, no.tot⟩, p0, pp, r0, r1, la0, L0, D0, x1, x2, ?_, q0, q1, h10, ?_, ?_, ?_⟩
  · refine ⟨⟨hAe, hCe, by rw [hτ]; positivity, by rw [he₃]; positivity, hα, hG, θe, x4, by exact_mod_cast hL⟩, hκ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [h5, qa, a0, q0, η0]
    · rw [ha, cM, mul_add, mul_add, y4]; linarith only [aκ.2, t4, e7, G12, t7, y6, h1, h5, qa, a0, q0, η0]
    · rw [ha, cM, mul_add, mul_add, y4]; linarith only [e7, G12, t7, y6, h7, h5, qa, a0, q0, η0]
    · rw [ha, cM, y4]; linarith only [aκ.1, h2]
    · rw [ha, hlam, cM]; linarith only [h1M, qH, z1, z2, z3, M1f, qM, η3M, ηMf, aM]
    · rw [hD]; positivity
    · linarith only [h8, η20]
    · rw [hD, cN]; linarith only [aA.2, t1, aC.2, t2, τ', aα.2, t5, e₃', y1, e7', E', h3, qa, a0, q0, η0]
    · rw [hD, cN]; linarith only [e₃f, y1f, e7f, Ef, h8, η20]
    · rw [ha, cN, y3]; linarith only [τ', e₃', y2, G1.1, aA.1, aC.1, h4, η0]
    · rw [ha, cN, y3]; linarith only [e₃', y2, G1.1, h8', η0]
    · rw [A', C']; exact mul_le_mul_of_nonneg_right h6 (by linarith only [r1'])
    · rw [hD, ha, cM, mul_add, y5]; linarith only [aA.2, t1, aC.2, t2, τ', e₃', aα.2, t5, E', G15, t6, e7', h3, h5, qa, a0, q0, η0]
    · rw [ha, cN, y3]; linarith only [τ', e₃', y2, aA.1, aC.1, h4, mul_le_mul_of_nonneg_right h5' a0.le, η0]
    · rw [hD, ha, cM, cM']; linarith only [h3M, qH, z4, z5, z6, bXf, b5f, M1f, qM, ηMf, aM]
    · linarith only [G1.2, t8, h5, a0, q0, η0]
    · rw [ha, hM]; push_cast; linarith only []
    · linarith only [h11]
    · have h : (0:ℝ) < Fintype.card Z.An := by rw [ha]; exact mul_pos a0 M0
      exact_mod_cast h
  · rw [hlam, hV, eb_eq (M := M) (by rw [cN]; exact N0) b1 (by rw [cN]; exact hM) mm]; exact e5
  · have := Nat.mul_pos hu hb; rw [mul_assoc] at hH; omega
  · linarith only [e7', q1, η1]
  · rw [hD]; linarith only [e7f, Ef, h8, η20]
  · have h : (1/(20*u : ℕ) : ℝ)*(12*θ^2 + 4/(2*m+1)) + 17*(1/(20*u : ℕ)*l) = 1/(20*u : ℕ)*(12*θ^2 + 4/(2*m+1) + 17*l) := by ring
    rw [hV, h, ce_eq (M := M) (by rw [cN]; exact N0) b1 (by rw [cN]; exact hM) W0, ← hr]
    linarith only [mul_le_mul_of_nonneg_left e8 V0, mul_le_mul_of_nonneg_left r2 V0, mul_le_mul_of_nonneg_left η1 V0, h9, V0]

end LargeTrees.LongChains
