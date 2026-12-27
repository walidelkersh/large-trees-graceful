import LargeTrees.LeafParents.Site
import LargeTrees.LeafParents.Slopes
import LargeTrees.Place.HubEndsFit

/-!
# The layout of a site
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows LargeTrees.Struct
open scoped Classical

variable {m n H L w : ℕ} {Cx Tx V ρ : Type} [Fintype Cx] [DecidableEq Cx] [Fintype Tx]
variable {E : Env m H} {X Rz O : Finset (Fin (m+1))} {rep : Fin (m+1) → Fin (m+1)} {A : ℕ} {rm : Fin (m+1) → ρ}
  {Rr : Finset (Fin (m+1))} {nb : Fin (m+1) → Fin (m+1)} {e : Cx → V → Fin (m+1)} {cr : Cx → ρ} {D₀ : Finset (Fin (m+1))}
  {μ : Fin (m+1) → Fin (m+1)} {r J₀ Jc C lam : ℕ} {d β ρR ρS γ η ν K₀ : ℝ}

section count
variable {cl : Fin (m+1) → Bool} {D : Finset (Fin (m+1))} {T : Tilt n} {s b l J₁ : ℕ}

/-- Lengths of distinguished parents and size of the bulk. -/
theorem Frame.sizes (hF : Frame E X Rz O rep L A) (hm : 0 < m) (l1 : E.C.q*m - 1 ≤ E.Λ.card) (l2 : (E.Λ.card : ℝ) ≤ E.C.q*m)
    (xc : (X.card : ℝ) ≤ η*m) (oc : ((Omt X O rep).card : ℝ) ≤ η*m) (z2 : (Rz.card : ℝ) ≤ ρR*m) :
    (0 ≤ qc E (slab E X Rz O rep cl D μ T s b l J₁) ∧ qc E (slab E X Rz O rep cl D μ T s b l J₁) ≤ E.C.q) ∧
    (slab E X Rz O rep cl D μ T s b l J₁).Mo E ≤ m ∧
    |((slab E X Rz O rep cl D μ T s b l J₁).Mo E : ℝ) - (1 - E.C.q - qc E (slab E X Rz O rep cl D μ T s b l J₁))*m| ≤
      (3*η + 2*ρR + 2/m)*m := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have q0 := E.C.q0
  obtain ⟨e1, e2⟩ := hF.mo_sum (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=s) (b:=b) (l:=l) (J₁:=J₁)
  have n1 := hF.nc_le (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=s) (b:=b) (l:=l) (J₁:=J₁)
  have n2 := hF.nc_eq (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=s) (b:=b) (l:=l) (J₁:=J₁)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = qc E (slab E X Rz O rep cl D μ T s b l J₁) := ⟨_, rfl⟩
  rw [← hQ]
  generalize (slab E X Rz O rep cl D μ T s b l J₁).Mo E = Mo at *
  have hQN : 0 ≤ Q ∧ Q ≤ E.C.q ∧ |Q*m - (slab E X Rz O rep cl D μ T s b l J₁).Nc E| ≤ 1 := by
    unfold qc at hQ
    split at hQ
    next hd =>
      rw [hQ, n2 hd]
      refine ⟨q0.le, le_rfl, ?_⟩
      rw [abs_le]; constructor <;> linarith only [l1, l2]
    next hd =>
      have h1 : ((slab E X Rz O rep cl D μ T s b l J₁).Nc E : ℝ) ≤ E.C.q*m := le_trans (by exact_mod_cast n1) l2
      rw [hQ]
      refine ⟨by positivity, (div_le_iff₀ m0).2 h1, ?_⟩
      rw [div_mul_cancel₀ _ m0.ne', sub_self, abs_zero]; exact zero_le_one
  generalize (slab E X Rz O rep cl D μ T s b l J₁).Nc E = Nc at *
  obtain ⟨q1, q2, q3⟩ := hQN
  refine ⟨⟨q1, q2⟩, by omega, ?_⟩
  have e1' : (Mo:ℝ) + Nc + E.Λ.card ≤ m := by exact_mod_cast e1
  have e2' : (m:ℝ) ≤ Mo + Nc + E.Λ.card + X.card + 2*(Rz.card + (Omt X O rep).card) := by exact_mod_cast e2
  obtain ⟨q4, q5⟩ := abs_le.1 q3
  have h2 : (2/m : ℝ)*m = 2 := div_mul_cancel₀ _ m0.ne'
  have h3 : 0 ≤ (Rz.card : ℝ) := Nat.cast_nonneg _
  have h4 : 0 ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have h5 : 0 ≤ ((Omt X O rep).card : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith only [e1', e2', q4, q5, h2, h3, h4, h5, xc, oc, z2, l1, l2]
end count

omit [DecidableEq Cx] in
/-- **A site has a layout.** -/
theorem Site.layout (h : Site E X Rz O rep L A rm Rr nb e cr D₀ μ Tx w r J₀ Jc C lam d β ρR ρS γ η ν K₀)
    {b l J J₂ J₁ : ℕ} {τ K ρ₁ κ b₂ ηs ζ : ℝ} (m0 : 0 < m) (w3 : 100 ≤ w) (wn : 1000*w^2 ≤ n) (mn : m + 2 = n + w) (l0 : 0 < l)
    (hJ₁ : J₁ = J₀ + A + A + w + 3) (c2 : J₁ + 2*A + 4*w + 20 ≤ b) (c3 : 4*b ≤ n) (bB : E.C.B ≤ b) (j1 : J + 5 ≤ b)
    (j2 : J₁ + A + 2*w ≤ J₂) (j3 : J₂ ≤ J) (j4 : Jc ≤ J₂) (jC : C ≤ J₂) (dm : 2*(2^(l+2)*b) ≤ m)
    (bβ : ((2^l*b : ℕ) : ℝ) ≤ β*m) (q8 : E.C.q ≤ 1/300) (τ0 : 0 ≤ τ) (K0 : 0 ≤ K) (τ1 : τ + K*τ^2 ≤ 1/4) (dp : 0 < d)
    (sl1 : 8*E.C.q*τ/d ≤ 1/100) (nD : 3*ρR + 2*η + 4*E.C.q ≤ d/2) (nq : 3*E.C.q*m + 2 ≤ d/4*m) (nb2 : b₂*m + 2 ≤ β*m)
    (hζ : (2*A + 4*w + 4 : ℝ)/n ≤ ζ) (ζ1 : ζ ≤ 1)
    (hκ : 3*η + 2*ρR + 2/m + (40/w + 200*(8*E.C.q*τ/d)^2) + E.C.q*τ*ζ ≤ κ) (κ8 : κ ≤ 1/8) (κ2 : κ ≤ E.C.q*(K*τ^2)/2)
    (η0 : 0 ≤ η) (ρR0 : 0 ≤ ρR) (ny : ρS*m ≤ ρ₁/4*J) (nρ : ρR + η ≤ ρ₁/8) (ρ0 : 0 ≤ ρ₁)
    (a0 : 3/l + E.th ≤ b₂ ∧ 3/l + E.th ≤ 3*E.C.q) (aT : 14/l + 2*(8*E.C.q*τ/d) + 4/w + H*E.C.θ ≤ E.C.q/2)
    (a1 : 2*E.C.q*τ*(2^l*b) ≤ κ*m) (a2 : 2*κ + 6/l + E.th ≤ E.C.q*(K*τ^2)) (a3 : 6/l + 1/m + E.th ≤ E.C.q*(K*τ^2)/2)
    (a4 : J₂ + 25*(4*(A+w : ℕ)+4) + lam + (E.th + 1/m) ≤ ρ₁/32*J) (a4' : E.th + 1/m ≤ ρ₁/32)
    (a4'' : (2^(l+2)*b : ℕ) ≤ ρ₁/64*m) (a5 : J₂ + (E.th + 1/m)*J + lam ≤ Jc + ηs/2*m)
    (a6 : w + 2*(2^l*b) + 25*(4*(A+w : ℕ)+4) ≤ ρ₁/8*m) (a7 : 1 + 2*J₁ + w ≤ ρ₁/4*J) :
    ∃ (cl : Fin (m+1) → Bool) (D : Finset (Fin (m+1))) (T : Tilt n) (ε₁ ε₂ : ℕ → ℝ) (R : Tiles m Cx Tx V), R.e = e ∧
      (∀ c τ, Sub E.G ((R.A τ).image (e c))) ∧ (∀ τ k, R.g τ k ≤ 1) ∧
      Layout E (slab E X Rz O rep cl D μ T (A+w) b l J₁) R w L r A J₀ Jc A (2^l*b) J J₂ (8*E.C.q*τ/d) ε₁ ε₂ τ K ρ₁ ηs κ lam b₂ := by
  have m0' : (0:ℝ) < m := by exact_mod_cast m0
  have q0 := E.C.q0
  have w0 : 0 < w := by omega
  have n0 : 0 < n := by have := Nat.le_mul_of_pos_right 1000 (pow_pos w0 2); omega
  have n0' : (0:ℝ) < n := by exact_mod_cast n0
  have b0 : 0 < b := by omega
  have qτ : 0 ≤ E.C.q*τ := mul_nonneg q0.le τ0
  have Kτ : 0 ≤ K*τ^2 := by positivity
  have τ4 : τ ≤ 1/4 := by linarith only [τ1, Kτ]
  have qτ1 : E.C.q*τ ≤ 1/8 := by
    have := mul_le_mul q8 τ4 τ0 (by norm_num)
    linarith only [this]
  obtain ⟨cl, D, D1, D2, D3, D4⟩ := h.F.exists_D (D₀:=D₀) (μ:=μ) (fun v hv => ⟨(h.dx v hv).1, (h.dx v hv).2.1, (h.dx v hv).2.2.1⟩) h.di
  have Dc : d/4*m ≤ D.card := by
    have h1 : (D₀.card : ℝ) ≤ 2*D.card + 3*Rz.card + 2*(Omt X O rep).card + 4*E.Λ.card := by exact_mod_cast D4
    have h2 := mul_le_mul_of_nonneg_right nD m0'.le
    linarith only [h1, h2, h.d0, h.z2, h.oc, h.l2]
  have D0 : 0 < D.card := by
    have : (0:ℝ) < D.card := lt_of_lt_of_le (by positivity) Dc
    exact_mod_cast this
  obtain ⟨T, ε₁, ε₂, s1, s2, s3⟩ := h.F.exists_slope (n:=n) (cl:=cl) (D:=D) (μ:=μ) (σ:=E.C.q*τ) (e:=8*E.C.q*τ/d)
    (fun v hv => ⟨(D3 v hv).1, (D3 v hv).2.1, (D3 v hv).2.2.1, (D3 v hv).2.2.2.2.2.2, (h.dx v (D1 hv)).2.2.2, (h.dx v (D1 hv)).2.2.1⟩) D0
    qτ (by
      have h1 : 0 ≤ 8*E.C.q*τ/d := by positivity
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left Dc h1)
      field_simp; ring) sl1 n0 m0 (h.mode.imp (fun g v hv => g v (D1 hv)) fun g v hv => g v (D1 hv))
  obtain ⟨S, hS⟩ : ∃ S, S = slab E X Rz O rep cl D μ T (A+w) b l J₁ := ⟨_, rfl⟩
  have good : S.Good E w L A J₀ A (8*E.C.q*τ/d) ε₁ ε₂ := by
    rw [hS]
    exact h.F.good D2 (fun v hv => ⟨(D3 v hv).1, (D3 v hv).2.1, (D3 v hv).2.2.1, (D3 v hv).2.2.2.1, (D3 v hv).2.2.2.2.1, (D3 v hv).2.2.2.2.2.1,
      (h.dx v (D1 hv)).2.2.1⟩) (h.di.mono fun v hv => D1 hv) w0 mn s1 s2 sl1 l0 (by omega) c2 c3 le_rfl
  obtain ⟨z1, z2, z3⟩ := h.F.sizes (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=A+w) (b:=b) (l:=l) (J₁:=J₁) m0 h.l1 h.l2 h.xc h.oc h.z2
  have slope : ∀ d, 1 ≤ d → d + J ≤ m → |S.tot E w ε₁ ε₂ 0 d - S.Mo E + E.C.q*τ*m*(1 - 2*d/m)| ≤ E.C.q*τ*m*ζ := fun d _ hd => by
    rw [hS]
    refine (s3 (hS ▸ good) d (by omega)).trans (mul_le_mul_of_nonneg_left hζ (by positivity))
  rw [← hS] at z1 z2 z3
  have th0 : 0 ≤ E.th := mul_nonneg (by positivity) E.C.th0.le
  have Sb : S.b = b := by rw [hS]; rfl
  have Sl : S.l = l := by rw [hS]; rfl
  have Ss : S.s = A+w := by rw [hS]; rfl
  have SJ : S.J₁ = J₁ := by rw [hS]; rfl
  have prof := endp_prof (E:=E) (S:=S) (J:=J) (τ:=τ) z1 (by have : (0:ℝ) ≤ 3/l := by positivity
                                                            linarith only [a0.2, this]) τ0 (by linarith only [τ4])
    (by linarith only [q8]) (by omega) (by omega) (by omega)
  rw [Sb, Sl] at prof
  obtain ⟨R, r1, r2, r3, hR, r4, r5, r6, r7, r8⟩ := h.ends n b l J₂ _ mn b0 l0 prof bβ jC
  have er0 : 0 ≤ 40/w + 200*(8*E.C.q*τ/d)^2 := by positivity
  have t1 : 0 ≤ 3*η + 2*ρR + 2/m := by positivity
  have ζ0 : 0 ≤ ζ := le_trans (by positivity) hζ
  have t2 : 0 ≤ E.C.q*τ*ζ := mul_nonneg qτ ζ0
  have Mo2 : (m:ℝ)/2 ≤ S.Mo E := by
    have h1 := (abs_le.1 z3).1
    have h2 : (3*η + 2*ρR + 2/m)*m ≤ 1/8*m := mul_le_mul_of_nonneg_right (by linarith only [hκ, κ8, er0, t2]) m0'.le
    have h3 : qc E S*m ≤ 1/300*m := mul_le_mul_of_nonneg_right (z1.2.trans q8) m0'.le
    have h4 : E.C.q*m ≤ 1/300*m := mul_le_mul_of_nonneg_right q8 m0'.le
    linarith only [h1, h2, h3, h4, m0']
  have sg := fun d (hd1 : 1 ≤ d) (hd : d + J ≤ m) => Slab.slope_goal (S:=S) (E:=E) (κ:=κ) (κ':=E.C.q*(K*τ^2)/2) m0 (by omega : d ≤ m) qτ qτ1 er0
    (by linarith only [hκ, κ8, t1, t2]) ζ1 (slope d hd1 hd) z2 Mo2 z3 hκ (hκ.trans κ2)
  have hBc : ((Blk E X Rz O rep).card : ℝ) + E.Λ.card + Rz.card + X.card ≤ m + 1 := by exact_mod_cast h.F.c1
  have hX1 : (1:ℝ) ≤ X.card := by exact_mod_cast card_pos.2 h.F.xne
  refine ⟨cl, D, T, ε₁, ε₂, R, r1, r2, r3, ?_⟩
  rw [← hS]
  exact
  { hS := good
    hR := hR
    hE := h.good
    cross := fun k c v => by
      rw [r1]
      obtain ⟨g1, _, g2⟩ := h.hl.cz c v
      have g3 {u} (hu : u ∈ S.Z k) : u ∈ Blk E X Rz O rep := by rw [hS] at hu; exact (Frame.mem_Z.1 hu).1
      exact ⟨fun h1 => (Frame.mem_blk.1 (g3 h1)).2.1 g1, fun u hu ha => (g2 u ha.symm).elim (Frame.mem_blk.1 (g3 hu)).2.1
        (Frame.mem_blk.1 (g3 hu)).1⟩
    kx := h.F.kx
    c0 := h.cx0
    cm := h.cx1
    g1 := r3
    gs := r4
    ctj := fun v hv j hj => by
      obtain ⟨y, hy, h1⟩ := h.F.ctj v hv j hj
      exact ⟨y, h.F.xy hy, h1⟩
    dep0 := fun hd k v hv => h.F.pi_nbs hd (mem_inter.1 hv).2
    pi1 := by
      have h1 := h.F.pi_sum (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=A+w) (b:=b) (l:=l) (J₁:=J₁)
      rw [← hS] at h1
      have h2 : ∑ k, ((S.Z k ∩ E.PI).card : ℝ) = E.Λ.card := by exact_mod_cast h1
      rw [h2]; exact h.l1
    pi2 := by
      have h1 := h.F.pi_sum (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=A+w) (b:=b) (l:=l) (J₁:=J₁)
      rw [← hS] at h1
      have h2 : ∑ k, ((S.Z k ∩ E.PI).card : ℝ) = E.Λ.card := by exact_mod_cast h1
      rw [h2]; exact h.l2
    no := by
      have h1 := h.F.no_sum (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=A+w) (b:=b) (l:=l) (J₁:=J₁)
      rw [← hS] at h1
      have h2 : ∑ k, (((S.Z k).filter fun v => v ∉ E.PI).card : ℝ) + E.Λ.card = (Blk E X Rz O rep).card := by exact_mod_cast h1
      linarith only [h2, hBc, hX1, h.l1, h.z1, nb2]
    nl := by
      have h1 := h.F.nl_sum (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=A+w) (b:=b) (l:=l) (J₁:=J₁)
        (fun v hv => ⟨(D3 v hv).2.2.1, (D3 v hv).2.2.2.1, (h.dx v (D1 hv)).2.2.2⟩) (h.di.mono fun v hv => D1 hv)
      rw [← hS] at h1
      have h2 : ∑ j, ∑ k, (((S.Z k).filter fun v => v ∉ E.PI ∧ E.ct v = some j).card : ℝ) + E.Λ.card + D.card ≤
        (Blk E X Rz O rep).card := by exact_mod_cast h1
      have h3 : (0:ℝ) ≤ Rz.card := Nat.cast_nonneg _
      linarith only [h2, h3, hBc, hX1, h.l1, Dc, nq]
    mo := z2
    t1 := by rw [Sb, Sl]; exact r5
    t2 := by rw [Sb, Sl]; exact r6
    t3 := r7
    t4 := r8
    s1 := fun d hd1 hd => (sg d hd1 hd).1
    s2 := fun d hd1 hd => (sg d hd1 hd).2
    y0 := h.y0.trans ny
    la := by have := mul_nonneg ρ0 m0'.le; linarith only [h.l2, this]
    lf := by
      have h1 : E.Λᶜ \ E.Y₀ ⊆ Blk E X Rz O rep ∪ Rz ∪ Omt X O rep := fun v hv => by
        obtain ⟨h2, h3⟩ := mem_sdiff.1 hv
        have h4 : v ∉ X := fun h4 => h3 (h.F.xy h4)
        have h5 := mem_compl.1 h2
        simp only [mem_union, Frame.mem_blk, Frame.mem_omt]; tauto
      have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have h3 : ((E.Λᶜ \ E.Y₀).card : ℝ) ≤ (Blk E X Rz O rep).card + Rz.card + (Omt X O rep).card := by exact_mod_cast h2
      have h4 := Frame.sum_Z (E:=E) (X:=X) (Rz:=Rz) (O:=O) (rep:=rep) (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=A+w) (b:=b) (l:=l) (J₁:=J₁) fun _ => 1
      simp only [← card_eq_sum_ones] at h4
      rw [← hS] at h4
      have h5 : ∑ k, ((S.Z k).card : ℝ) = (Blk E X Rz O rep).card := by exact_mod_cast h4
      have h6 := mul_le_mul_of_nonneg_right nρ m0'.le
      rw [h5]; linarith only [h3, h6, h.z2, h.oc]
    cov₀ := h.cov
    hw3 := w3
    hwn := wn
    bB := by rw [Sb]; exact bB
    j1 := by rw [Sb]; exact j1
    j2 := by rw [SJ]; exact j2
    j3 := j3
    j4 := j4
    j5 := by omega
    dm := by rw [Sb, Sl]; exact dm
    q8 := by linarith only [q8]
    τ0 := τ0
    K0 := K0
    τ1 := τ1
    a0 := by rw [Sl]; exact a0
    aT := by rw [Sl]; exact aT
    a1 := by rw [Sb, Sl]; exact a1
    a2 := by rw [Sl]; exact a2
    a3 := by rw [Sl]; exact a3
    a4 := by rw [Ss]; exact a4
    a4' := a4'
    a4'' := by rw [Sb, Sl]; exact a4''
    a5 := a5
    a6 := by rw [Sb, Sl, Ss]; exact a6
    a7 := by rw [SJ]; exact a7 }

end LargeTrees.Place
