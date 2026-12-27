import LargeTrees.LongChains.Constants.FamilyAllotments
import LargeTrees.LongChains.Contacts.BundleSides
import LargeTrees.LongChains.Contacts.SideLoads
import LargeTrees.LongChains.Stage.GeneralBoundary
import LargeTrees.LongChains.Stage.SlotLoads

/-!
# Class 4: loads of paths and contacts

Families `0 ≤ j < m`: paths `pathB` of the scale `j`; families `m + j`: contacts `ctB` of the scale `j` with twice the number of rows. The load of a contact at a length is its load at the tied label (`ls4`).
**`sb_lab`**, **`con_le`**: total loads of labels and of tied lengths; `sb_cnt`: number of active scales; **`bnd4`**: paths and contacts satisfy the hypotheses `Bnd` of `stage_caps`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] {B : SBun J E} {U m A N b T H I σ : ℕ} {Q : ℕ → ℕ} {κ η : ℕ → ℝ} {X₀ X₁ : ℝ}

/-- The bundle without fixed sides. -/
def SBun.bun (B : SBun J E) : Bun J E := ⟨B.a, B.sd, fun _ => False, B.l, B.r, fun _ => none, fun _ => none⟩

omit [Fintype J] [DecidableEq J] [Fintype E] in
theorem SBun.Ok.bun (ok : B.Ok A) : B.bun.Ok A := ⟨ok.a1, ok.ne, fun e => by simpa [SBun.bun] using ok.side e, ok.inj⟩

omit [DecidableEq J] in
theorem sb_pos (hη : ∀ j, 0 ≤ η j) {j : ℕ} {z : Fin 4 × Fin H} (h : 0 < B.load U Q η I σ j z) : 0 < B.bun.loadS U Q η I σ j z := by
  obtain ⟨c, x⟩ := z
  by_cases h3 : c = 3
  · subst h3
    rw [SBun.load_len] at h; rw [loadS_len]
    split_ifs at h ⊢ with h1
    · rw [load_c3]
      refine h.trans_le (sum_le_sum fun e _ => le_of_eq ?_)
      show _ = be1 U Q η (B.a (B.l e)) (B.a (B.r e)) j (dfc I none none false x) (dfc I none none true x)
      rw [dfc_none, dfc_none]; unfold be1; ring
    · exact absurd h (lt_irrefl _)
  by_cases h0 : c = 0
  · subst h0
    rw [SBun.load_lab] at h; rw [loadS_lab (by decide)]
    split_ifs at h ⊢ with h1
    · have h2 : B.bun.load U Q η I j (0, ⟨x.1-σ, h1.2⟩) = ∑ i, bl1 U Q η I (B.a i) j (x.1-σ) := by
        unfold Bun.load; rw [if_pos rfl]
        exact sum_congr rfl fun i _ => by rw [ch_of (show ¬ B.bun.ce i from not_false), one_mul]; rfl
      rw [h2]
      have h4 : ∑ i, η j * lbW U Q (B.a i) j (if B.sd i then I-1-(x-σ) else x-σ) ≤ 2 * ∑ i, bl1 U Q η I (B.a i) j (x.1-σ) := by
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        have e1 := mul_nonneg (hη j) (lbW_nn (U := U) (Q := Q) (B.a i) j (x-σ))
        have e2 := mul_nonneg (hη j) (lbW_nn (U := U) (Q := Q) (B.a i) j (I-1-(x-σ)))
        unfold bl1
        split_ifs <;> linarith
      linarith
    · exact absurd h (lt_irrefl _)
  · rw [SBun.load_c c h3 h0] at h; exact absurd h (lt_irrefl _)

omit [DecidableEq J] in
/-- Number of active scales. -/
theorem sb_cnt (ok : B.Ok A) (hA : 1 ≤ A) (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) (hη : ∀ j, 0 ≤ η j) (z : Fin 4 × Fin H) : ((range m).filter fun j => 0 < B.load U Q η I σ j z).card ≤ 52*A := by
  refine (card_le_card (monotone_filter_right _ fun j h => sb_pos hη h)).trans ?_
  unfold Bun.loadS
  by_cases h3 : z.1 = 3
  · by_cases h : z.2.1 < I
    · simp only [if_pos h3, dif_pos h]; exact bd_cnt ok.bun hA hU hQ m _
    · simp only [if_pos h3, dif_neg h, lt_irrefl, filter_False, card_empty]; exact Nat.zero_le _
  · by_cases h : σ ≤ z.2.1 ∧ z.2.1 - σ < I
    · simp only [if_neg h3, dif_pos h]; exact bd_cnt ok.bun hA hU hQ m _
    · simp only [if_neg h3, dif_neg h, lt_irrefl, filter_False, card_empty]; exact Nat.zero_le _

omit [DecidableEq J] in
/-- **Labels of a bundle on fixed sides.** At each label only the variables of the nearer side count. -/
theorem sb_lab (ok : B.Ok A) (hA : 1 ≤ A) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) (k0 : ∀ j, 0 ≤ κ j) (h0 : 0 < X₀) (h1 : X₀ < X₁) (hb : 0 < b) (hT : b ≤ T) (hH : N*b + 2*T = I)
    (hX : 6*A*X₁*b + 1 ≤ I) {x : Fin H} (hx : σ ≤ x.1 ∧ x.1 - σ < I) {y ϑ : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (h : ∀ j < m, min (x.1-σ) (I-1-(x.1-σ)) ≤ 3*(A*(2^j*U)) → κ j ≤ y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) :
    ∑ j ∈ range m, B.load U Q (eta U (bn κ X₀ X₁ U b)) I σ j (0, x) ≤ y * (ulE N X₀ X₁ b T (x-σ) + Real.log (6*A) / Real.log (X₁/X₀)) * (1 + 6*ϑ) * ∑ i, if B.sd i = decide (I ≤ 2*(x.1-σ)+1) then 1/(B.a i : ℝ) else 0 := by
  rw [sum_congr rfl fun j _ => by rw [SBun.load_lab, if_pos hx], sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hc : B.sd i = decide (I ≤ 2*(x.1-σ)+1)
  · rw [if_pos hc]
    refine (one_lab (ok.a1 i) hA hU hQ0 hQ k0 h0 h1 hb hT hH hX hx.2 (x' := if B.sd i then I-1-(x.1-σ) else x.1-σ) (by split_ifs; exacts [.inr rfl, .inl rfl]) hy hϑ h).trans_eq (by ring)
  · rw [if_neg hc, mul_zero]
    refine le_of_eq (sum_eq_zero fun j _ => ?_)
    have h2 : I ≤ 2*(if B.sd i then I-1-(x.1-σ) else x.1-σ) + 1 := by
      have hx2 := hx.2
      cases hs : B.sd i
      · rw [hs] at hc
        have : I ≤ 2*(x.1-σ)+1 := by by_contra h3; exact hc (decide_eq_false h3).symm
        simpa using this
      · rw [hs] at hc
        have : ¬ I ≤ 2*(x.1-σ)+1 := fun h3 => hc (decide_eq_true h3).symm
        simp only [if_true]; omega
    by_cases h3 : 3*(A*(2^j*U)) ≤ (if B.sd i then I-1-(x.1-σ) else x.1-σ)
    · rw [show lbW U Q (B.a i) j _ = 0 from labW_zero (fun t ht => by
        rw [mem_Ico] at ht; have := hQ j
        calc B.a i*(t+Q j) ≤ A*(3*(2^j*U)) := Nat.mul_le_mul (ok.a1 i).2 (by omega)
          _ = _ := by ring) h3, mul_zero]
    · unfold eta
      rw [bn_far h0 h1 hb hA hX (by omega), Nat.cast_zero, zero_div, zero_mul]

/-- **Tied lengths from above.** `t`: depth of the label tied to the length `d`. -/
theorem con_le (hA : 1 ≤ A) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) (k0 : ∀ j, 0 ≤ κ j) (h0 : 0 < X₀) (h1 : X₀ < X₁) (hb : 0 < b) (hT : b ≤ T) (hH : N*b + 2*T = H) {d t : ℕ} (hd : d < H) (ht : H-2-d ≤ 2*t)
    {y ϑ : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (h : ∀ j < m, Rel U j t → κ j ≤ y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) :
    ∑ j ∈ range m, eta U (bn κ X₀ X₁ U b) j * lbW U Q 1 j t ≤ y * (itp b (uwE N X₀ X₁) d + Real.log (6*A) / Real.log (X₁/X₀)) * (1 + 6*ϑ) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have A1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  have l0 : 0 ≤ Real.log (6*A) / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos ((one_lt_div h0).2 h1)).le
  have u0 : ∀ D, 0 ≤ uwE N X₀ X₁ D := fun D => by unfold uwE; split_ifs; exacts [uw_nn _, zero_le_one]
  refine (scales_lab le_rfl hU hQ0 hQ (fun j => eta_nn hU _ j) (mul_nonneg hy (add_nonneg (itp_ge hb (u0 _) (u0 _)) l0)) hϑ (fun j hjm hr => ?_) _).trans_eq (by rw [Nat.cast_one, div_one])
  rw [Nat.div_one] at hr
  refine ⟨?_, (h j hjm hr).2⟩
  have hj : H-2-d ≤ 6*(A*(2^j*U)) := by
    have h2 := hr.2; have h3 := Nat.le_mul_of_pos_left (2^j*U) hA; omega
  refine (bn_eta hU k0 j).1.trans (mul_le_mul (h j hjm hr).1 ?_ prof_nn hy)
  rw [← sub_le_iff_le_add]
  have key : ∀ D, d/b ≤ D → prof X₀ X₁ (((2^j*U : ℕ) : ℝ)/b) - Real.log (6*A) / Real.log (X₁/X₀) ≤ uwE N X₀ X₁ D := fun D hD => by
    unfold uwE
    split_ifs with hDN
    swap
    · linarith [prof_le (X₀ := X₀) (X₁ := X₁) (x := ((2^j*U : ℕ) : ℝ)/b)]
    have h3 : d < (D+1)*b := by
      have h4 := Nat.div_add_mod' d b; have h5 := Nat.mod_lt d hb; have h6 := Nat.mul_le_mul_right b hD
      rw [Nat.succ_mul]; omega
    have h4 : (N-D)*b ≤ H-2-d := by
      have h5 : (N-D)*b + D*b = N*b := by rw [← add_mul, Nat.sub_add_cancel hDN.le]
      rw [Nat.succ_mul] at h3; omega
    have h5 : 0 < (N-D)*b := Nat.mul_pos (by omega) hb
    have h6 := prof_length h0 h1 hb hA hDN h4
    have h7 : prof X₀ X₁ (((2^j*U : ℕ) : ℝ)/b) ≤ prof X₀ X₁ (((H-2-d : ℕ) : ℝ)/(6*A*b)) := by
      have h8 : ((H-2-d : ℕ) : ℝ) ≤ 6*(A*((2^j*U : ℕ):ℝ)) := by exact_mod_cast hj
      have h9 : (0:ℝ) < (H-2-d : ℕ) := by exact_mod_cast h5.trans_le h4
      refine prof_anti h0 h1 (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) b0]
      have := mul_le_mul_of_nonneg_right h8 b0.le
      linarith
    linarith
  exact itp_ge hb (key _ le_rfl) (key _ (Nat.le_succ _))

/-- Loads of a contact family. -/
def ctL (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (I σ : ℕ) {H : ℕ} (tg : Fin H → Option (Fin H)) (j : ℕ) (z : Fin 4 × Fin H) : ℝ :=
  if z.1 = 3 then (tg z.2).elim 0 fun y => ctB.load U Q η I σ j (0, y) else ctB.load U Q η I σ j z

/-- Loads of all boundary families of Class 4: paths on the interval `(I, σ)`, contacts on `(Ic, σc)`. -/
def ls4 (U : ℕ) (Q : ℕ → ℕ) (η η' : ℕ → ℝ) (I σ Ic σc : ℕ) {H : ℕ} (tg : Fin H → Option (Fin H)) (m j : ℕ) (z : Fin 4 × Fin H) : ℝ := if j < m then pathB.load U Q η I σ j z else ctL U Q η' Ic σc tg (j-m) z

def ff4 (ff : ℕ → ℝ) (m j : ℕ) : ℝ := ff (if j < m then j else j-m)

/-- Numerical conditions for the loads; `σ`: first label of the contacts. -/
structure S4Num (u b T I σ U : ℕ) (Q : ℕ → ℕ) (kf ff : ℕ → ℝ) (X₀ X₁ kb ϑ₀ ϑ₁ ι₀ la lo ζL ζD p₀ pe : ℝ) : Prop where
  lae : la = Real.log (6*(2:ℕ)) / Real.log (X₁/X₀)
  ζLe : ζL = kb*(1 + 6*ϑ₀)*(5/2)
  ζDe : ζD = kb*(1 + 6*ϑ₀)*(8/3 + 2*ι₀)
  loe : lo = kb*(1 + 6*ϑ₁)*(5/2)*(1 + la)
  k0 : 0 ≤ kb
  t0 : 0 ≤ ϑ₀
  t1 : 0 ≤ ϑ₁
  i0 : 0 ≤ ι₀
  U1 : 0 < U
  all : ∀ j, (0 ≤ kf j ∧ kf j ≤ kb) ∧ (0 < Q j ∧ Q j ≤ 2^j*U) ∧ (Q j : ℝ) ≤ ϑ₁*((2^j*U : ℕ) : ℝ) ∧ 0 ≤ ff j ∧ ff j ≤ pe
  late : ∀ j, T-σ-1 ≤ 3*(2*(2^j*U)) → (Q j : ℝ) ≤ ϑ₀*((2^j*U : ℕ) : ℝ) ∧ 1/(Q j : ℝ) ≤ ι₀ ∧ ff j ≤ p₀
  bT : b ≤ T-σ
  X6 : 6*(2:ℕ)*X₁*b + 1 ≤ ((20*u*b + 2*(T-σ) : ℕ) : ℝ)
  X1 : 1 ≤ X₀
  X2 : X₀ < X₁
  gr : ∀ d < I, 20*(u*b) ≤ d → ∃ y ϑ ι f : ℝ, (0 ≤ y ∧ 0 ≤ ϑ ∧ 0 ≤ ι ∧ 0 ≤ f) ∧ (∀ j, I-2-d ≤ 6*(2*(2^j*U)) → (j = 0 ∨ 2^j*U ≤ 2*(I-d)) → (kf j ≤ y ∧ (Q j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) ∧ 1/(Q j : ℝ) ≤ ι ∧ ff j ≤ f) ∧
    y*(1 + la)*(1 + 6*ϑ)*(8/3 + 2*ι) + (208 : ℕ)*f + p₀ ≤ 1

variable {u Ic σc : ℕ} {kf ff : ℕ → ℝ} {kb ϑ₀ ϑ₁ ι₀ la lo ζL ζD p₀ pe : ℝ}

theorem ls4_sum (η' : ℕ → ℝ) (tg : Fin H → Option (Fin H)) (z : Fin 4 × Fin H) : ∑ j ∈ range (m+m), ls4 U Q η η' I σ Ic σc tg m j z = ∑ j ∈ range m, pathB.load U Q η I σ j z + ∑ j ∈ range m, ctL U Q η' Ic σc tg j z := by
  rw [sum_range_add]
  refine congrArg₂ _ (sum_congr rfl fun j hj => if_pos (mem_range.1 hj)) (sum_congr rfl fun j _ => ?_)
  unfold ls4; rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem ct_tied {y : Fin H} {t j : ℕ} (hy : y.1 = σ + (I-1-t)) (ht : t < I) : ctB.load U Q η I σ j (0, y) = η j * lbW U Q 1 j t := by
  rw [SBun.load_lab, if_pos ⟨by omega, by omega⟩, univ_unique, sum_singleton]
  show η j * lbW U Q 1 j (I-1-(y.1-σ)) = _
  rw [show I-1-(y.1-σ) = t by omega]

/-- A label of depth `t` is reached only by scales below `2t`. -/
theorem lab_low (hU : 0 < U) {j t : ℕ} (h : lbW U Q 1 j t ≠ 0) : j = 0 ∨ 2^j*U < 2*t := by
  by_contra hc
  push_neg at hc
  refine h (sum_eq_zero fun t' _ => ?_)
  by_cases ht : t' ≤ t
  · have h0 : wt U j (t' : ℝ) = 0 := wt_low hU hc.1 (by exact_mod_cast (by omega : 2*t' ≤ 2^j*U))
    show wt U j (t' : ℝ) * _ = 0
    rw [h0, zero_mul]
  · rw [filter_false_of_mem fun c _ => by omega, card_empty, Nat.cast_zero, zero_div, mul_zero]

set_option maxHeartbeats 1000000 in
/-- **Paths and contacts are admissible boundary families.** -/
theorem bnd4 (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hI : I + 2*σ = H) (hIc : Ic + 2*σc = H) (hσ : σ ≤ σc) (nu : S4Num u b T I σc U Q kf ff X₀ X₁ kb ϑ₀ ϑ₁ ι₀ la lo ζL ζD p₀ pe)
    (tg : Fin H → Option (Fin H)) (htg : ∀ d y, tg d = some y → ∃ t, y.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t) :
    Bnd u b T H (m+m) 208 X₀ X₁ (ls4 U Q (eta U (bn kf X₀ X₁ U b)) (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) I σ Ic σc tg m) (ff4 ff m) ζL ζD la lo p₀ pe := by
  have hU := nu.U1
  have hbTc := nu.bT
  have hbT : b ≤ T-σ := by omega
  have eM : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  have hN : 1 ≤ 20*u := by omega
  have hTI : 20*u*b + 2*(T-σ) = I := by omega
  have hTIc : 20*u*b + 2*(T-σc) = Ic := by omega
  have X6c : 6*(2:ℕ)*X₁*b + 1 ≤ Ic := by have h := nu.X6; rwa [hTIc] at h
  have X6 : 6*(2:ℕ)*X₁*b + 1 ≤ I := X6c.trans (by exact_mod_cast (by omega : Ic ≤ I))
  have X00 : 0 < X₀ := by linarith [nu.X1]
  have k0 : ∀ j, 0 ≤ kf j := fun j => (nu.all j).1.1
  have k2 : ∀ j, 0 ≤ 2*kf j := fun j => mul_nonneg zero_le_two (k0 j)
  have Q0 : ∀ j, 0 < Q j := fun j => (nu.all j).2.1.1
  have QU : ∀ j, Q j ≤ 2^j*U := fun j => (nu.all j).2.1.2
  have Q1 : ∀ j, (Q j : ℝ) ≤ ϑ₁*((2^j*U : ℕ) : ℝ) := fun j => (nu.all j).2.2.1
  have la0 : 0 ≤ la := by rw [nu.lae]; exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos ((one_lt_div X00).2 nu.X2)).le
  obtain ⟨η, hη⟩ : ∃ η, η = eta U (bn kf X₀ X₁ U b) := ⟨_, rfl⟩
  obtain ⟨η', hη'⟩ : ∃ η', η' = eta U (bn (fun j => 2*kf j) X₀ X₁ U b) := ⟨_, rfl⟩
  rw [← hη, ← hη']
  have η0 : ∀ j, 0 ≤ η j := hη ▸ eta_nn hU _
  have η1 : ∀ j, 0 ≤ η' j := hη' ▸ eta_nn hU _
  have c0 (j z) : 0 ≤ ctL U Q η' Ic σc tg j (z : Fin 4 × Fin H) := by
    unfold ctL; split_ifs
    · cases tg z.2 with
      | none => exact le_rfl
      | some y => exact SBun.load_nn η1 _ _
    · exact SBun.load_nn η1 _ _
  -- labels
  have lab {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (x : Fin H) (hx : σ ≤ x.1 ∧ x.1 - σ < I) (h : ∀ j < m, min (x.1-σc) (Ic-1-(x.1-σc)) ≤ 3*(2*(2^j*U)) → (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) :
      ∑ j ∈ range (m+m), ls4 U Q η η' I σ Ic σc tg m j (0, x) ≤ kb*(1 + 6*ϑ)*(5/2)*(ulE (20*u) X₀ X₁ b (T-σ) (x-σ) + la) := by
    have p1 := sb_lab (m := m) pathB_ok one_le_two hU Q0 QU k0 X00 nu.X2 hb hbT hTI X6 hx nu.k0 hϑ fun j hj hh => ⟨(nu.all j).1.2, h j hj (by omega)⟩
    rw [← hη, ← nu.lae] at p1
    have u0 : 0 ≤ ulE (20*u) X₀ X₁ b (T-σ) (x-σ) := by unfold ulE; split_ifs; exacts [(ul_mem _ _).1, zero_le_one]
    have w0 : 0 ≤ kb*(ulE (20*u) X₀ X₁ b (T-σ) (x-σ) + la)*(1 + 6*ϑ) := mul_nonneg (mul_nonneg nu.k0 (add_nonneg u0 la0)) (by positivity)
    have e2 : ∑ j ∈ range m, ctL U Q η' Ic σc tg j (0, x) = ∑ j ∈ range m, ctB.load U Q η' Ic σc j (0, x) := sum_congr rfl fun j _ => if_neg (by decide : ¬ (0 : Fin 4) = 3)
    have p2 : ∑ j ∈ range m, ctB.load U Q η' Ic σc j (0, x) ≤ 2*(kb*(ulE (20*u) X₀ X₁ b (T-σ) (x-σ) + la)*(1 + 6*ϑ)) * if I ≤ 2*(x.1-σ)+1 then 1 else 0 := by
      by_cases hxc : σc ≤ x.1 ∧ x.1 - σc < Ic
      · have p2 := sb_lab (m := m) ctB_ok one_le_two hU Q0 QU k2 X00 nu.X2 hb hbTc hTIc X6c hxc (mul_nonneg zero_le_two nu.k0) hϑ fun j hj hh => ⟨mul_le_mul_of_nonneg_left (nu.all j).1.2 zero_le_two, h j hj hh⟩
        rw [← hη', ← nu.lae, univ_unique, sum_singleton, show ctB.sd default = true from rfl, show ctB.a default = 1 from rfl] at p2
        have w3 : ulE (20*u) X₀ X₁ b (T-σc) (x-σc) = ulE (20*u) X₀ X₁ b (T-σ) (x-σ) := by
          have e : x.1-σc-(T-σc) = x.1-σ-(T-σ) := by omega
          unfold ulE; rw [e]; exact if_congr (by omega) rfl rfl
        rw [w3] at p2
        refine p2.trans (le_of_eq ?_)
        by_cases hc : I ≤ 2*(x.1-σ)+1
        · rw [if_pos hc, decide_eq_true (by omega : Ic ≤ 2*(x.1-σc)+1), if_pos rfl]; push_cast; ring
        · rw [if_neg hc, decide_eq_false (by omega : ¬ Ic ≤ 2*(x.1-σc)+1), if_neg (by decide)]; ring
      · refine (sum_eq_zero fun j _ => ?_).trans_le (by split_ifs <;> linarith)
        rw [SBun.load_lab, if_neg hxc]
    rw [ls4_sum, e2]
    rw [Fintype.sum_option, Fintype.sum_bool] at p1
    have s1 : pathB.sd none = true := rfl
    have s2 : ∀ i, pathB.sd (some i) = false := fun i => rfl
    have s3 : pathB.a none = 2 := rfl
    have s4 : ∀ i, pathB.a (some i) = 1 := fun i => rfl
    rw [s1, s2, s2, s3, s4, s4] at p1
    by_cases hc : I ≤ 2*(x.1-σ)+1
    · rw [decide_eq_true hc] at p1; rw [if_pos hc] at p2; norm_num at p1 p2; linarith
    · rw [decide_eq_false hc] at p1; rw [if_neg hc] at p2; norm_num at p1 p2; linarith
  have wn (x : Fin H) (h1 : T ≤ x.1) (h2 : x.1 < T + 20*(u*b)) : (σ ≤ x.1 ∧ x.1 - σ < I) ∧ T-σc ≤ min (x.1-σc) (Ic-1-(x.1-σc)) ∧ ulE (20*u) X₀ X₁ b (T-σ) (x-σ) = ulE (20*u) X₀ X₁ b T x := by
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    unfold ulE
    rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨h1, by omega⟩, show x.1-σ-(T-σ) = x.1-T by omega]
  -- lengths
  have len {y ϑ ι : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hι : 0 ≤ ι) (d : Fin H) (hd : d.1 < I) (h : ∀ j, I-2-d ≤ 6*(2*(2^j*U)) → (j = 0 ∨ 2^j*U ≤ 2*(I-d)) → (kf j ≤ y ∧ (Q j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) ∧ 1/(Q j : ℝ) ≤ ι) :
      ∑ j ∈ range (m+m), ls4 U Q η η' I σ Ic σc tg m j (3, d) ≤ y*(itp b (uwE (20*u) X₀ X₁) d + la)*(1 + 6*ϑ)*(8/3 + 2*ι) := by
    have u0 : 0 ≤ itp b (uwE (20*u) X₀ X₁) d := by
      have u0 : ∀ D, 0 ≤ uwE (20*u) X₀ X₁ D := fun D => by unfold uwE; split_ifs; exacts [uw_nn _, zero_le_one]
      exact itp_ge hb (u0 _) (u0 _)
    have w0 : 0 ≤ y*(itp b (uwE (20*u) X₀ X₁) d + la)*(1 + 6*ϑ) := mul_nonneg (mul_nonneg hy (add_nonneg u0 la0)) (by positivity)
    have p1 := bn_len (m := m) (E := Bool) (fun _ => 2) (fun _ => 1) (fun _ => ⟨one_le_two, le_rfl⟩) (fun _ => ⟨le_rfl, one_le_two⟩) (fun _ => none) (fun _ => none) one_le_two hU Q0 QU k0 X00 nu.X2 hb hbT hTI hd hy hϑ hι
      fun j _ hj => h j hj.1 (hj.2.imp id fun h2 => by omega)
    rw [← hη, ← nu.lae, Fintype.sum_bool] at p1
    have e1 : ∑ j ∈ range m, pathB.load U Q η I σ j (3, d) = ∑ j ∈ range m, ∑ _e : Bool, be1 U Q η 2 1 j (dfc I none none false d) (dfc I none none true d) := sum_congr rfl fun j _ => by
      rw [SBun.load_len, if_pos hd]
      refine sum_congr rfl fun e _ => ?_
      rw [dfc_none, dfc_none]; unfold be1
      show η j * lnW U Q 2 1 j (I-1-d) = _
      ring
    have p2 : ∑ j ∈ range m, ctL U Q η' Ic σc tg j (3, d) ≤ 2*y*(itp b (uwE (20*u) X₀ X₁) d + la)*(1 + 6*ϑ) := by
      cases ht : tg d with
      | none =>
        refine (sum_eq_zero fun j _ => ?_).trans_le (by linarith)
        unfold ctL; rw [if_pos rfl]; dsimp only; rw [ht]; rfl
      | some z =>
        obtain ⟨t, h1, ⟨h0, h2⟩, h3⟩ := htg d z ht
        have p3 := con_le (m := m) (A := 2) (κ := fun j => 2*kf j) (t := t) one_le_two hU Q0 QU k2 X00 nu.X2 hb hbT hTI hd (by omega) (mul_nonneg zero_le_two hy) hϑ fun j _ hr => by
          have h4 := hr.2
          have h5 := (h j (by omega) (hr.1.imp id fun h6 => by omega)).1
          exact ⟨mul_le_mul_of_nonneg_left h5.1 zero_le_two, h5.2⟩
        rw [← hη', ← nu.lae] at p3
        refine (sum_congr rfl fun j _ => ?_).trans_le p3
        unfold ctL; rw [if_pos rfl]; dsimp only; rw [ht]
        exact ct_tied h1 h0
    rw [ls4_sum, e1]
    refine (add_le_add p1 p2).trans_eq ?_
    push_cast; ring
  have len0 (d : Fin H) (hd : ¬ d.1 < I) (j : ℕ) : ls4 U Q η η' I σ Ic σc tg m j (3, d) = 0 := by
    unfold ls4 ctL
    split_ifs
    · rw [SBun.load_len, if_neg hd]
    · dsimp only
      cases ht : tg d with
      | none => rfl
      | some z => obtain ⟨t, h1, h2, h3⟩ := htg d z ht; omega
    · exact absurd rfl ‹¬ (3 : Fin 4) = 3›
  -- supports
  have supL (j : ℕ) (x : Fin H) (h : ls4 U Q η η' I σ Ic σc tg m j (0, x) ≠ 0) : min (x.1-σc) (Ic-1-(x.1-σc)) ≤ 3*(2*(2^(if j < m then j else j-m)*U)) := by
    unfold ls4 ctL at h
    split_ifs at h ⊢ with h1 h2
    · have h3 := SBun.load_near pathB_ok QU h
      rw [if_neg (show ¬ (0 : Fin 4) = 3 by decide)] at h3
      obtain ⟨-, h4, i, h5⟩ := h3
      dsimp only at h4 h5
      split_ifs at h5 <;> omega
    · exact absurd h2 (show ¬ (0 : Fin 4) = 3 by decide)
    · have h3 := SBun.load_near ctB_ok QU h
      rw [if_neg (show ¬ (0 : Fin 4) = 3 by decide)] at h3
      obtain ⟨-, h4, i, h5⟩ := h3
      dsimp only at h4 h5
      split_ifs at h5 <;> omega
  have supD (j : ℕ) (d : Fin H) (h : ls4 U Q η η' I σ Ic σc tg m j (3, d) ≠ 0) : d.1 < I ∧ I-2-d ≤ 6*(2*(2^(if j < m then j else j-m)*U)) ∧ ((if j < m then j else j-m) = 0 ∨ 2^(if j < m then j else j-m)*U ≤ 2*(I-d)) := by
    refine ⟨by_contra fun h1 => h (len0 d h1 j), ?_⟩
    unfold ls4 ctL at h
    split_ifs at h ⊢ with h1 h2
    · have h3 := loadS_win pathB_ok.bun hU QU (sb_pos η0 (lt_of_le_of_ne (SBun.load_nn η0 _ _) (Ne.symm h))).ne'
      rw [if_pos rfl] at h3
      obtain ⟨-, h4, h5⟩ := h3
      dsimp only at h4 h5
      exact ⟨h4, h5.imp id fun h6 => by omega⟩
    · dsimp only at h
      cases ht : tg d with
      | none => rw [ht] at h; exact absurd rfl h
      | some z =>
        rw [ht] at h
        obtain ⟨t, k1, ⟨k0, k2⟩, k3⟩ := htg d z ht
        have h3 := SBun.load_near ctB_ok QU (show ctB.load U Q η' Ic σc (j-m) (0, z) ≠ 0 from h)
        rw [if_neg (show ¬ (0 : Fin 4) = 3 by decide)] at h3
        obtain ⟨-, h4, i, h5⟩ := h3
        have s5 : ctB.sd i = true := rfl
        rw [s5, if_pos rfl] at h5
        dsimp only at h4 h5
        have h6 : lbW U Q 1 (j-m) t ≠ 0 := fun h7 => h (show ctB.load U Q η' Ic σc (j-m) (0, z) = 0 by rw [ct_tied k1 k0, h7, mul_zero])
        exact ⟨by omega, (lab_low hU h6).imp id fun h8 => by omega⟩
    · exact absurd rfl h2
  refine ⟨fun j z => ?_, fun j => (nu.all _).2.2.2.1, fun j => (nu.all _).2.2.2.2, fun j x => ?_, fun j x => ?_, fun z => ?_, fun x h1 h2 => ?_, fun j x h1 h2 h => ?_, fun x hx => ?_, fun d hd => ?_, fun j d hd h => ?_, fun d hd => ?_⟩
  · unfold ls4; split_ifs; exacts [SBun.load_nn η0 _ _, c0 _ _]
  · unfold ls4 ctL; rw [if_neg (by decide : ¬ (1 : Fin 4) = 3), SBun.load_c 1 (by decide) (by decide), SBun.load_c 1 (by decide) (by decide), ite_self]
  · unfold ls4 ctL; rw [if_neg (by decide : ¬ (2 : Fin 4) = 3), SBun.load_c 2 (by decide) (by decide), SBun.load_c 2 (by decide) (by decide), ite_self]
  · -- number of families
    have e1 : ((range (m+m)).filter fun j => 0 < ls4 U Q η η' I σ Ic σc tg m j z).card = ((range m).filter fun j => 0 < pathB.load U Q η I σ j z).card + ((range m).filter fun j => 0 < ctL U Q η' Ic σc tg j z).card := by
      rw [card_filter, card_filter, card_filter, sum_range_add]
      refine congrArg₂ _ (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun j _ => ?_)
      · unfold ls4; rw [if_pos (mem_range.1 hj)]
      · unfold ls4; rw [if_neg (show ¬ m + j < m by omega), Nat.add_sub_cancel_left]
    have e2 : ((range m).filter fun j => 0 < ctL U Q η' Ic σc tg j z).card ≤ 52*2 := by
      unfold ctL
      by_cases h3 : z.1 = 3
      · simp only [if_pos h3]
        cases tg z.2 with
        | none => simp
        | some y => exact sb_cnt ctB_ok one_le_two hU QU η1 (0, y)
      · simp only [if_neg h3]; exact sb_cnt ctB_ok one_le_two hU QU η1 z
    have e3 := sb_cnt (m := m) (I := I) (σ := σ) pathB_ok one_le_two hU QU η0 z
    omega
  · obtain ⟨w1, w2, w3⟩ := wn x h1 h2
    have h := lab nu.t0 x w1 fun j _ hj => (nu.late j (by omega)).1
    rw [w3] at h
    refine h.trans_eq ?_
    rw [nu.ζLe]; ring
  · have w2 := (wn x h1 h2).2.1
    exact (nu.late _ (by have := supL j x h; omega)).2.2
  · have k5 : 0 ≤ kb*(1 + 6*ϑ₁)*(5/2) := by have := nu.k0; have := nu.t1; positivity
    by_cases hx' : σ ≤ x.1 ∧ x.1 - σ < I
    · have h := lab nu.t1 x hx' fun j _ _ => Q1 j
      have ul1 : ulE (20*u) X₀ X₁ b (T-σ) (x-σ) ≤ 1 := by unfold ulE; split_ifs; exacts [(ul_mem _ _).2, le_rfl]
      rw [nu.loe]
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right ul1 la) k5)
    · refine (sum_eq_zero fun j _ => ?_).trans_le (by rw [nu.loe]; exact mul_nonneg k5 (by linarith))
      unfold ls4 ctL
      rw [if_neg (by decide : ¬ (0 : Fin 4) = 3), SBun.load_lab, SBun.load_lab, if_neg hx', if_neg (show ¬ (σc ≤ x.1 ∧ x.1 - σc < Ic) by omega), ite_self]
  · have h := len nu.k0 nu.t0 nu.i0 d (by omega) fun j hj _ => by have h2 := nu.late j (by omega); exact ⟨⟨(nu.all j).1.2, h2.1⟩, h2.2.1⟩
    refine h.trans_eq ?_
    rw [nu.ζDe]; ring
  · have h1 := supD j d h
    have h2 := h1.2.1
    exact (nu.late _ (by omega)).2.2
  · by_cases hdI : d.1 < I
    swap
    · refine ⟨0, le_rfl, fun j h => absurd (len0 d hdI j) h, ?_⟩
      rw [sum_eq_zero fun j _ => len0 d hdI j]
      obtain ⟨y, ϑ, ι, f, ⟨y0, ϑ0, i0, f0⟩, -, h2⟩ := nu.gr (I-1) (by omega) (by omega)
      have h3 : 0 ≤ y*(1 + la)*(1 + 6*ϑ)*(8/3 + 2*ι) := by positivity
      have h4 : 0 ≤ ((208 : ℕ) : ℝ)*f := by positivity
      linarith
    obtain ⟨y, ϑ, ι, f, ⟨y0, ϑ0, i0, f0⟩, h1, h2⟩ := nu.gr d hdI hd
    refine ⟨f, f0, fun j h => by have h3 := supD j d h; exact (h1 _ h3.2.1 h3.2.2).2.2, le_trans (add_le_add_right (add_le_add_right (?_ : _ ≤ y*(1 + la)*(1 + 6*ϑ)*(8/3 + 2*ι)) _) _) h2⟩
    refine (len y0 ϑ0 i0 d hdI fun j a b => ⟨(h1 j a b).1, (h1 j a b).2.1⟩).trans ?_
    have uw1 : itp b (uwE (20*u) X₀ X₁) d ≤ 1 := by
      have h : ∀ D, uwE (20*u) X₀ X₁ D ≤ 1 := fun D => by unfold uwE; split_ifs; exacts [uw_le _, le_rfl]
      exact itp_leC hb (h _) (h _)
    gcongr
end LargeTrees.LongChains
