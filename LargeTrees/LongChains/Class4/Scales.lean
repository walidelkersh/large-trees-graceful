import LargeTrees.LongChains.Class4.FamilyNumbers
import LargeTrees.LongChains.Class4.Losses
import LargeTrees.LongChains.Constants.FirstConstants

/-!
# Class 4: scales, windows and families for the chosen constants

**`scal4`**: `S4Num`, `LowNum`, `Sup4Num`; **`wins4`**: windows; **`fams4`**: `FamNum`.
-/

noncomputable section
namespace LargeTrees.LongChains

theorem Mid4.big {u r W yc n Nl Nb T₁ j₀ U : ℕ} {β ρ₂ εD : ℝ} (Q : Mid4 u r W yc n Nl Nb T₁ j₀ β ρ₂ εD) (r0 : 0 < ρ₂) (r2 : ρ₂ ≤ 1/10^66) (hU : 1 ≤ U) :
    1/(ρ₂/1000) + 1 ≤ ρ₂/1000*(2^j₀*U : ℕ) ∧ 5 ≤ ρ₂/1000*(2^j₀*U : ℕ) ∧ 4/((2^j₀*U : ℕ) : ℝ) ≤ ρ₂/1000 := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ((2^j₀*U : ℕ) : ℝ) := ⟨_, rfl⟩
  have w1 : (2:ℝ)^j₀ ≤ w := by rw [hw]; exact_mod_cast Nat.le_mul_of_pos_right _ hU
  have w0 : 0 < w := lt_of_lt_of_le (by positivity) w1
  have h1 := Q.j2.trans (mul_le_mul_of_nonneg_left w1 (sq_nonneg ρ₂))
  have h2 : 1/(ρ₂/1000) ≤ ρ₂/1000*w - 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [h1, r2]
  have h3 : 4 ≤ 1/(ρ₂/1000) := by rw [le_div_iff₀ (by positivity)]; linarith only [r2]
  rw [← hw]
  exact ⟨by linarith only [h2], by linarith only [h2, h3], by rw [div_le_iff₀ w0]; linarith only [h2, h3]⟩

/-- The late loss is at most half of `ρ`. -/
theorem tier_half {ρ l l₂ ε : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (a2 : l ≤ ρ/1000) (a3 : l₂ ≤ ρ/1000) (a4 : ε ≤ ρ/1000) : 1 - 3/8*(1 - ρ/4)*(1 + 6*(ρ/1000))*(8/3 + 2*(ρ/1000)) + los4 (ρ/1000) (ρ/1000) ε l l₂ ≤ ρ/2 := by
  have e : 3/8*(1 - ρ/4)*(1 + 6*(ρ/1000))*(8/3 + 2*(ρ/1000)) = (1 - ρ/4)*((1 + 6*(ρ/1000))*(1 + 3/4*(ρ/1000))) := by ring
  have f1 : 1 ≤ (1 + 6*(ρ/1000))*(1 + 3/4*(ρ/1000)) := by nlinarith only [h0]
  have g1 := mul_le_mul_of_nonneg_left f1 (by linarith only [h1] : 0 ≤ 1 - ρ/4)
  rw [e]; unfold los4; linarith only [g1, a2, a3, a4, h0]

/-- **`S4Num`, `LowNum`, `Sup4Num` for the chosen constants.** -/
theorem scal4 {kB U₀ U₁ u m : ℕ} {ρ c₁ β ρ₁ ρ₂ X₀ X₁ : ℝ} (P : Pre4 kB U₀ U₁ u m ρ c₁ β ρ₁ ρ₂ X₀ X₁) {r W yc n Nl Nb T₁ j₀ : ℕ} {εD : ℝ} (Q : Mid4 u r W yc n Nl Nb T₁ j₀ β ρ₂ εD) {U b T H I mJ σc : ℕ} (eU : U = 2*U₁) (hσ : U₁ ≤ σc)
    (t2 : 2*b ≤ T) (t3 : T ≤ 3*b) (hI : I + 2*U₁ = H) (B1 : σc + 6*(2^j₀*U) + 2 ≤ b) (hm : 1 ≤ mJ) (top : I ≤ 2^(mJ-1)*U) :
    S4Num u b T I σc U (qT U j₀ (ρ₁/1000) (ρ₂/1000)) (tier (j₀+4) (3/8*(1 - ρ₁/4)) (3/8*(1 - ρ₂/4))) (tier j₀ (ρ₁/10^4) (ρ₂/10^5)) X₀ X₁ (3/8*(1 - ρ₂/4)) (ρ₂/1000) (ρ₁/1000) (ρ₂/1000)
      (Real.log (6*(2:ℕ)) / Real.log (X₁/X₀)) (3/8*(1 - ρ₂/4)*(1 + 6*(ρ₁/1000))*(5/2)*(1 + Real.log (6*(2:ℕ)) / Real.log (X₁/X₀))) (3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(5/2)) (3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(8/3 + 2*(ρ₂/1000))) (ρ₂/10^5) (ρ₁/10^4) ∧
    LowNum u b T I U₁ H U 2 mJ (qT U j₀ (ρ₁/1000) (ρ₂/1000)) X₀ X₁ ∧
    ∃ κs κt : ℝ, 0 ≤ κs ∧ κs ≤ ρ₁ ∧ 0 ≤ κt ∧ 0 ≤ 1 - 3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(8/3 + 2*(ρ₂/1000)) ∧ 1 - 3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(8/3 + 2*(ρ₂/1000)) + κt ≤ ρ₂/2 ∧
      ∀ T₀, 96*(2^j₀*U) + 2*U₁ + 2 + 8*(U+1) ≤ T₀ → Sup4Num U U₁ T I mJ T T₀ (qT U j₀ (ρ₁/1000) (ρ₂/1000)) (tier (j₀+4) (3/8*(1 - ρ₁/4)) (3/8*(1 - ρ₂/4))) X₀ X₁ (3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(8/3 + 2*(ρ₂/1000))) κs κt := by
  have r0 := P.r20
  have r2 := P.r21
  have r1 := P.r1
  have U1 : (10:ℝ)^22 ≤ U₁ := by exact_mod_cast (Nat.le_add_left _ _).trans P.U01
  have UR : (U:ℝ) = 2*U₁ := by rw [eU]; push_cast; ring
  have hU1 : 1 ≤ U₁ := le_trans (by omega) P.U01
  have hU : 0 < U := by omega
  obtain ⟨m0, m5, m4⟩ := Q.big (U := U) r0 r2 hU
  have X1 : 40 ≤ X₀ := by linarith only [P.x1, P.m1]
  obtain ⟨a0, a1⟩ := P.ln (6*(2:ℕ)) (by norm_num) (by push_cast; linarith only [X1])
  obtain ⟨b0, b1⟩ := P.ln (X₀+1) (by linarith only [X1]) le_rfl
  obtain ⟨c0, c1⟩ := P.ln 2 (by norm_num) (by linarith only [X1])
  have r12 : ρ₂ ≤ ρ₁ := by rw [r1]; linarith only [r2]
  have r10 : 0 < ρ₁ := by rw [r1]; norm_num
  have U4 : 4/(U:ℝ) ≤ ρ₁/1000 := by
    rw [UR, r1, div_le_iff₀ (by linarith only [U1])]; linarith only [U1]
  have t1 := tier_exp (ρ := ρ₁) (la := Real.log (6*(2:ℕ)) / Real.log (X₁/X₀)) (l := Real.log (X₀+1) / Real.log (X₁/X₀)) (l₂ := Real.log 2 / Real.log (X₁/X₀)) (ε := 4/(U:ℝ)) (p₀ := ρ₂/10^5) (pe := ρ₁/10^4) r10 (by rw [r1]; norm_num) a0 (by linarith only [a1, r12]) (by linarith only [b1, r12]) (by linarith only [c1, r12]) U4 (by linarith only [r12, r0]) (by linarith only [])
  have t0 := tier_exp (ρ := ρ₂) (la := Real.log (6*(2:ℕ)) / Real.log (X₁/X₀)) (l := Real.log (X₀+1) / Real.log (X₁/X₀)) (l₂ := Real.log 2 / Real.log (X₁/X₀)) (ε := 4/((2^j₀*U : ℕ):ℝ)) (p₀ := ρ₂/10^5) (pe := ρ₂/10^5) r0 (r2.trans (by norm_num)) a0 a1 b1 c1 m4 (by linarith only [r0]) (by linarith only [r0])
  have k0 : 0 ≤ 3/8*(1 - ρ₁/4) := by rw [r1]; norm_num
  have k12 : 3/8*(1 - ρ₁/4) ≤ 3/8*(1 - ρ₂/4) := by linarith only [r12]
  have k2 : 3/8*(1 - ρ₂/4) ≤ 3/8 := by linarith only [r0]
  have M1 : 1/(ρ₁/1000) + 1 ≤ ρ₁/1000*U := by rw [r1, UR]; norm_num; linarith only [U1]
  have M5 : (4:ℝ) + 1 ≤ ρ₁/1000*U := by rw [r1, UR]; linarith only [U1]
  have θ0 : 0 ≤ ρ₂/1000 := by positivity
  have θ1 : ρ₂/1000 ≤ ρ₁/1000 := by linarith only [r12]
  have θ2 : ρ₁/1000 ≤ 1 := by rw [r1]; norm_num
  have l1 : ∀ {ϑ ι ε l l₂ : ℝ}, 0 ≤ ϑ → 0 ≤ ι → 0 ≤ ε → 0 ≤ l → 0 ≤ l₂ → 0 ≤ los4 ϑ ι ε l l₂ := fun h1 h2 h3 h4 h5 => by unfold los4; positivity
  have bR : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  refine ⟨s4_ok hU k0 k12 θ0 θ1 θ2 (by positivity) θ1 M1 m0 (by positivity) (by rw [r1]; linarith only [r2]) (by omega) (by omega) ?_ (by linarith only [X1]) P.x2 t1.1 t0.1,
    low_ok hI (by omega) hU θ0 θ1 θ2 M5 (by linarith only [m5]) hm (by linarith only [X1]) P.x2 ?_ ?_ top, _, _, ?_, t1.2.1, l1 θ0 θ0 (by positivity) b0 c0, by linarith only [t0.2.2.1, r0], tier_half r0 (r2.trans (by norm_num)) b1 c1 m4, fun T₀ hT => sup4_ok hU k0 k12 k2 θ0 θ1 (by rw [r1]; norm_num) (by positivity) θ1 (by rw [r1]; norm_num) M1 m0 (by linarith only [X1]) P.x2 (by omega) ?_ (by omega) top⟩
  · have h1 : ((20*u*b + 2*(T-σc) : ℕ):ℝ) + 2*σc = 20*u*b + 2*T := by exact_mod_cast (by omega : 20*u*b + 2*(T-σc) + 2*σc = 20*u*b + 2*T)
    have h2 : 2*(σc:ℝ) + 1 ≤ 2*T := by exact_mod_cast (by omega : 2*σc + 1 ≤ 2*T)
    have h3 : 12*X₁ ≤ 20*u := by
      have h4 : ρ₂/48*(20*(u:ℝ)) ≤ 1/6*(20*u) := mul_le_mul_of_nonneg_right (by linarith only [r2]) (by positivity)
      linarith only [P.u1, h4]
    have h5 := mul_le_mul_of_nonneg_right h3 (zero_le_one.trans bR)
    have h6 : 6*((2:ℕ):ℝ)*X₁*b = 12*X₁*b := by push_cast; ring
    rw [h6]; linarith only [h1, h2, h5]
  · have h1 : 2*((T-U₁ : ℕ):ℝ) ≤ 6*b := by exact_mod_cast (by omega : 2*(T-U₁) ≤ 6*b)
    have h2 := mul_le_mul_of_nonneg_right X1 (zero_le_one.trans bR)
    linarith only [h1, h2, bR]
  · have h0 : U ≤ 2^j₀*U := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have h1 : (U:ℝ) ≤ b := by exact_mod_cast (by omega : U ≤ b)
    have h2 := mul_le_mul_of_nonneg_right X1 (zero_le_one.trans bR)
    linarith only [h1, h2, bR]
  · have h1 := l1 (ϑ := ρ₁/1000) (ι := ρ₁/1000) (by positivity) (by positivity) (by positivity : 0 ≤ 4/(U:ℝ)) b0 c0
    linarith only [h1, r10]
  · have h0 := qT_U (U := U) (j₀ := j₀) θ0 θ1 θ2 0
    rw [pow_zero, one_mul] at h0; omega

/-- **Windows of the scales** for the chosen constants. -/
theorem wins4 {kB U₀ U₁ u m : ℕ} {ρ c₁ β ρ₁ ρ₂ X₀ X₁ : ℝ} (P : Pre4 kB U₀ U₁ u m ρ c₁ β ρ₁ ρ₂ X₀ X₁) {r W yc n Nl Nb T₁ j₀ : ℕ} {εD : ℝ} (Q : Mid4 u r W yc n Nl Nb T₁ j₀ β ρ₂ εD) {U X : ℕ} (eU : U = 2*U₁) (hX : 10^22*((yc:ℝ)+1) + U₁ + 1 ≤ X) :
    (∀ j, 0 < swT U₁ (j₀+4) (1/10^8) (ρ₂/100) j ∧ (swT U₁ (j₀+4) (1/10^8) (ρ₂/100) j : ℝ) ≤ 1/10^8*(2^j*U₁ : ℕ)) ∧ (∀ j, j₀+4 ≤ j → (swT U₁ (j₀+4) (1/10^8) (ρ₂/100) j : ℝ) ≤ ρ₂/100*(2^j*U₁ : ℕ)) ∧ (∀ j, 6*(2*(2^j*U)) + 2*U₁ + 2 < nwT (j₀+4) (10^10) Nl j * swT U₁ (j₀+4) (1/10^8) (ρ₂/100) j) ∧
      (∀ j, nwT (j₀+4) (10^10) Nl j*(eeT U U₁ X yc j₀ (1/10^19) εD j + eeT U U₁ X yc j₀ (1/10^19) εD j) ≤ 1/10^8*(2^j*U₁ : ℕ)) ∧ ∀ j, j₀+4 ≤ j → nwT (j₀+4) (10^10) Nl j*(eeT U U₁ X yc j₀ (1/10^19) εD j + eeT U U₁ X yc j₀ (1/10^19) εD j) ≤ ρ₂/100*(2^j*U₁ : ℕ) := by
  have r0 := P.r20
  have r2 := P.r21
  have U1 : (10:ℝ)^22 ≤ U₁ := by exact_mod_cast (Nat.le_add_left _ _).trans P.U01
  have hU1 : 1 ≤ U₁ := le_trans (by omega) P.U01
  have w1 : (2:ℝ)^j₀ ≤ ((2^(j₀+4)*U₁ : ℕ) : ℝ) := by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : j₀ ≤ j₀+4)).trans (Nat.le_mul_of_pos_right _ hU1)
  have h3 := Q.j3.trans (mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ ρ₂/100))
  have hl := Q.nl
  have Nl1 : (1:ℝ) ≤ Nl := by
    by_contra h; push_neg at h
    have : Nl = 0 := by have : Nl < 1 := by exact_mod_cast h
                        omega
    rw [this, Nat.cast_zero, zero_mul] at hl; linarith only [hl]
  have y0 : (0:ℝ) ≤ yc := Nat.cast_nonneg _
  have h4 : 2 ≤ ρ₂/100*((2^(j₀+4)*U₁ : ℕ) : ℝ) := by
    have := mul_nonneg (zero_le_one.trans Nl1) y0
    linarith only [this, h3, Nl1]
  refine win4_ok (s₁ := 1) eU hU1 (by omega) (by omega) (by positivity) (by linarith only [r2]) Q.e1 (by positivity) (by linarith only [r2]) (by linarith only [U1]) h4 (by push_cast; norm_num) (by push_cast; linarith only [hl]) (by push_cast; norm_num) (by push_cast; linarith only [U1]) (by push_cast; linarith only [hX, y0]) Q.e2 h3

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St}
open Finset RandomTree.Colour

omit [DecidableEq J₀] [DecidableEq St] in
/-- **`FamNum`** for the chosen constants. -/
theorem fams4 {kB U₀ U₁ u m : ℕ} {ρ c₁ β ρ₁ ρ₂ X₀ X₁ : ℝ} (P : Pre4 kB U₀ U₁ u m ρ c₁ β ρ₁ ρ₂ X₀ X₁) {r W yc n Nl Nb T₁ j₀ : ℕ} {εD : ℝ} (Q : Mid4 u r W yc n Nl Nb T₁ j₀ β ρ₂ εD) {U b I q L mJ : ℕ} {c : ℝ} {P₀ P₁ : Law (Fin (20*(u*b)))} (eU : U = 2*U₁)
    (m0 : ∀ x, P₀.mass x ≤ 1/b) (m1 : ∀ x, P₁.mass x ≤ 1/b)
    (hinj : ∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → (Z.D ρ).ed e = some ((i, σ), (j, τ)) → (Z.D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')))
    (cr : 144 ≤ r) (cc : 2*10^10 ≤ c) (cc0 : 2 ≤ c*(ρ₂/1000)) (cR : (Fintype.card R : ℝ) ≤ r*b) (cu : 160*u ≤ r) (cS : 10*(2*2^L)^Fintype.card St ≤ c) (cQ : Fintype.card J₀ + (Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV q L) + (Fintype.card (SL q L) + 1)))) ≤ r) :
    FamNum Z pathB.bun (10^10) 144 n r u b I U₁ q L U 2 mJ j₀ 1 Nb (nwT (j₀+4) (10^10) Nl) (qT U j₀ (ρ₁/1000) (ρ₂/1000)) (fun j => 2*tier (j₀+4) (3/8*(1 - ρ₁/4)) (3/8*(1 - ρ₂/4)) j) (tier j₀ (ρ₁/10^4) (ρ₂/10^5)) (2*10^10) (ρ₁/10^4) c (ρ₂/10^5) P₀ P₁ := by
  have r0 := P.r20
  have r2 := P.r21
  have r1 := P.r1
  have U1 : (10:ℝ)^22 ≤ U₁ := by exact_mod_cast (Nat.le_add_left _ _).trans P.U01
  have hU1 : 1 ≤ U₁ := le_trans (by omega) P.U01
  have UR : (U:ℝ) = 2*U₁ := by rw [eU]; push_cast; ring
  have r12 : ρ₂ ≤ ρ₁ := by rw [r1]; linarith only [r2]
  obtain ⟨-, m5, -⟩ := Q.big (U := U) r0 r2 (by omega)
  exact fam_ok4 (by norm_num) Q.n1 cr cc (by rw [r1]; linarith only [r2]) (by norm_num) (by norm_num) m0 m1 hinj cR cu cS cQ (by linarith only [r12]) (by linarith only [r0]) (by positivity) (by linarith only [r12]) (by omega) (by rw [r1, UR]; linarith only [U1]) (by linarith only [m5]) (by rw [r1]; norm_num) cc0 le_rfl Q.N1 Q.N2

end LargeTrees.LongChains
