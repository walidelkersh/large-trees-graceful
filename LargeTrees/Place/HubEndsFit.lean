import LargeTrees.Place.HubEnds
import LargeTrees.Place.Layout

/-!
# Ends next to hubs satisfy the conditions of a layout
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

/-- A decreasing function loses little by a shift. -/
theorem shift_sum {f : ℕ → ℝ} (h0 : ∀ h, 0 ≤ f h) (h1 : ∀ h, f h ≤ 1) (M δ : ℕ) :
    ∑ h ∈ range M, (f h - f (h+δ)) ≤ δ := by
  have e1 := sum_range_add f M δ
  have e2 := sum_range_add f δ M
  rw [add_comm δ M, e1] at e2
  have e3 : ∑ h ∈ range M, f (h+δ) = ∑ h ∈ range M, f (δ+h) := sum_congr rfl fun h _ => by rw [add_comm]
  have e4 : 0 ≤ ∑ h ∈ range δ, f (M+h) := sum_nonneg fun _ _ => h0 _
  have e5 : ∑ h ∈ range δ, f h ≤ δ := by
    refine (sum_le_sum fun h _ => h1 h).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [sum_sub_distrib, e3]
  linarith only [e2, e4, e5]

/-- Total loss from pointwise bounds after a shift. -/
theorem shift_loss {f g : ℕ → ℝ} {m J₂ c δ : ℕ} (h0 : ∀ h, 0 ≤ f h) (h1 : ∀ h, f h ≤ 1) (ha : Antitone f) (hJ : c ≤ J₂)
    (hg : ∀ d, 1 ≤ d → d ≤ m → d + c ≤ m → f (m-d+δ) ≤ g d) :
    ∑ d ∈ (Icc 1 m).filter (fun d => d + J₂ ≤ m), (f (m-d) - g d) ≤ δ := by
  refine (sum_le_sum (g:=fun d => f (m-d) - f (m-d+δ)) fun d hd => ?_).trans ?_
  · obtain ⟨h2, h3⟩ := mem_filter.1 hd
    obtain ⟨h4, h5⟩ := mem_Icc.1 h2
    exact sub_le_sub_left (hg d h4 h5 (by omega)) _
  have h2 : ∑ d ∈ (Icc 1 m).filter (fun d => d + J₂ ≤ m), (f (m-d) - f (m-d+δ)) =
      ∑ h ∈ ((Icc 1 m).filter (fun d => d + J₂ ≤ m)).image (fun d => m-d), (f h - f (h+δ)) := by
    symm
    apply sum_image
    intro d hd d' hd' he
    have he : m - d = m - d' := he
    have := mem_Icc.1 (mem_filter.1 hd).1
    have := mem_Icc.1 (mem_filter.1 hd').1
    omega
  rw [h2]
  refine (sum_le_sum_of_subset_of_nonneg (t:=range m) (fun h hh => ?_) fun h _ _ =>
    sub_nonneg.2 (ha (Nat.le_add_right _ _))).trans (shift_sum h0 h1 m δ)
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hh
  have := mem_Icc.1 (mem_filter.1 hd).1
  exact mem_range.2 (by omega)

variable {m n H w : ℕ} {Kx Cx : Type} [Fintype Kx] [DecidableEq Kx] [Fintype Cx] [DecidableEq Cx]
  {E : Env m H} {S : Slab m n Kx}

omit [DecidableEq Kx] in
/-- The profile of a layout is decreasing. -/
theorem endp_prof {J : ℕ} {τ : ℝ} (hqc : 0 ≤ qc E S ∧ qc E S ≤ E.C.q) (hth : E.th ≤ 3*E.C.q) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hq : E.C.q ≤ 1/8) (hJ : J ≤ S.b) (hl : 0 < S.l) (hb : 0 < S.b) :
    Prof (endp E S J τ) S.b S.l := by
  have th0 : 0 ≤ E.th := mul_nonneg (by positivity) E.C.th0.le
  have q0 := E.C.q0
  have h1 : 0 ≤ E.C.q*τ := mul_nonneg q0.le hτ
  have h2 : E.C.q*τ ≤ E.C.q := mul_le_of_le_one_right q0.le hτ1
  have x0 : 0 ≤ 1 - E.C.q + E.C.q*τ - qc E S - E.th := by linarith only [h1, hqc.2, hth, hq]
  have P0 (h : ℕ) := prof_nn S.b S.l h
  have P1 (h : ℕ) : 0 ≤ 1 - prof S.b S.l h := sub_nonneg.2 (prof_le_one _ _ _)
  refine ⟨fun h h' hh => ?_, fun h => ?_, fun h => ?_, fun h hh => ?_⟩
  · have h3 : 1 - prof S.b S.l h' ≤ 1 - prof S.b S.l h := sub_le_sub_left (prof_mono hh) _
    show endp E S J τ h' ≤ endp E S J τ h
    unfold endp
    split <;> split
    · exact le_rfl
    · omega
    · refine (mul_le_of_le_one_right x0 (sub_le_self _ (P0 h'))).trans ?_
      linarith only [h2]
    · exact mul_le_mul_of_nonneg_left h3 x0
  · unfold endp; split
    · linarith only [hqc.2, hth, hq]
    · exact mul_nonneg x0 (P1 h)
  · unfold endp; split
    · rw [prof_zero (by omega), sub_zero]
      linarith only [hqc.1, th0]
    · exact mul_le_of_le_one_left (P1 h) (by linarith only [hqc.1, th0, h2])
  · have h3 : S.b ≤ 2^S.l*S.b := Nat.le_mul_of_pos_left _ (by positivity)
    unfold endp
    rw [if_neg (by omega), prof_one hl hb hh, sub_self, mul_zero]

variable {e : Cx → Bool → Fin (m+1)} {y : Cx → Fin (m+1)} {Eh : ℕ → ℝ} {A₀ J₀ c b l s₀ r L hm J₂ : ℕ}

/-- **Loads of the ends next to hubs.** -/
theorem CellsI.ends (h : CellsI E e y A₀ J₀) (hR : (tI E.C.q Eh J₀ c e).Good E w L r A₀ J₀ s₀ hm) (hP : Prof Eh b l)
    (q1 : E.C.q ≤ 1/300) (hc : c = J₀ + 60 + 96*w + A₀) (hN : 2^l*b + 24 ≤ Fintype.card Cx) (hmn : m < 24*n)
    (hmb : 2*(2^l*b) ≤ m) (hct : ∀ k j, E.ct (e k true) ≠ some j) (hJ₂ : c ≤ J₂) :
    (∑ τ, ∑ k ∈ range n, (tI (m:=m) E.C.q Eh J₀ c e).g τ k ≤ Fintype.card Cx) ∧
    (∀ x ≤ m, (E.fam w ((tI E.C.q Eh J₀ c e).part n w)).LV (fun v => v ∉ E.PI) x ≤
      (1 - 5*E.C.q)*(1 - prof b l (min x (m-x)))) ∧
    (∃ tq : Fin H → ℝ, (∀ j, 0 ≤ tq j) ∧ ∑ j, tq j ≤ 1 - 5*E.C.q ∧ ∀ j, ∀ x ≤ m,
      (E.fam w ((tI E.C.q Eh J₀ c e).part n w)).LV (fun v => v ∉ E.PI ∧ E.ct v = some j) x ≤
        tq j*(1 - prof b l (min x (m-x)))) ∧
    (∀ d, 1 ≤ d → d ≤ m → (E.fam w ((tI E.C.q Eh J₀ c e).part n w)).LD hR.hw
      (E.fam w ((tI E.C.q Eh J₀ c e).part n w)).new d ≤ Eh (m-d)) ∧
    ∑ d ∈ (Icc 1 m).filter (fun d => d + J₂ ≤ m), (Eh (m-d) - (E.fam w ((tI E.C.q Eh J₀ c e).part n w)).LD hR.hw
      (E.fam w ((tI E.C.q Eh J₀ c e).part n w)).new d) ≤ 60 + 96*w + A₀ := by
  have q0 := E.C.q0
  have N0 : 0 < Fintype.card Cx := by omega
  have N0' : (0:ℝ) < Fintype.card Cx := by exact_mod_cast N0
  have q6 : 0 ≤ 1 - 6*E.C.q := by linarith only [q1]
  have hE1 (h) : Eh h ≤ 1 := (hP.le h).trans (sub_le_self _ (prof_nn _ _ _))
  have hD (d) (hd : d ≤ m) := h.LD_bd hR hP q0.le q1 hc N0 hmn hd
  have pr (x) : 1 - prof b l (m-x) ≤ 1 - prof b l (min x (m-x)) := sub_le_sub_left (prof_mono (min_le_right _ _)) _
  have pl (x) : 1 - prof b l x ≤ 1 - prof b l (min x (m-x)) := sub_le_sub_left (prof_mono (min_le_left _ _)) _
  have p0 (x) : 0 ≤ 1 - prof b l (min x (m-x)) := sub_nonneg.2 (prof_le_one _ _ _)
  refine ⟨?_, fun x hx => ?_, ?_, fun d _ hd => (hD d hd).1, ?_⟩
  · refine (tI_sum hP q0.le).trans ?_
    exact_mod_cast hN
  · have h1 := CellsI.LV_bd (n:=n) hR hP q0.le q1 hc hx (fun v => v ∉ E.PI)
    refine (h1.trans (?_ : _ ≤ (1-6*E.C.q)*Eh (m-x) + 288*E.C.q*Eh x)).trans ?_
    · rw [div_le_iff₀ N0']
      refine (sum_le_card_nsmul univ _ _ fun k _ => ?_).trans (le_of_eq ((nsmul_eq_mul _ _).trans (mul_comm _ _)))
      rw [if_pos (h.sub k false).2.2, if_pos (h.sub k true).2.2]
    rcases le_or_lt (2^l*b) x with h3 | h3
    · rw [hP.zero x h3, mul_zero, add_zero]
      refine (mul_le_mul_of_nonneg_left ((hP.le _).trans (pr x)) q6).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [q0]) (p0 x)
    · rw [hP.zero (m-x) (by omega), mul_zero, zero_add]
      refine (mul_le_mul_of_nonneg_left ((hP.le _).trans (pl x)) (by linarith only [q0])).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [q1]) (p0 x)
  · let Nj (j : Fin H) : ℝ := ∑ k : Cx, (if E.ct (e k false) = some j then (1:ℝ) else 0)
    have Nj0 (j) : 0 ≤ Nj j := sum_nonneg fun k _ => by split <;> norm_num
    refine ⟨fun j => (1-6*E.C.q)*(Nj j/Fintype.card Cx), fun j => mul_nonneg q6 (div_nonneg (Nj0 j) N0'.le), ?_, fun j x hx => ?_⟩
    · rw [← mul_sum, ← sum_div]
      have h1 : ∑ j, Nj j ≤ Fintype.card Cx := by
        rw [sum_comm]
        refine (sum_le_sum fun k _ => sum_if_le zero_le_one (fun j => E.ct (e k false) = some j) fun i j h1 h2 =>
          Option.some.inj (h1.symm.trans h2)).trans (le_of_eq ?_)
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      have h2 : (∑ j, Nj j)/Fintype.card Cx ≤ 1 := (div_le_one N0').2 h1
      refine (mul_le_of_le_one_right q6 h2).trans ?_
      linarith only [q0]
    · have h1 := CellsI.LV_bd (n:=n) hR hP q0.le q1 hc hx (fun v => v ∉ E.PI ∧ E.ct v = some j)
      refine h1.trans ?_
      have h2 : (1-6*E.C.q)*(Nj j/Fintype.card Cx)*(1 - prof b l (min x (m-x))) =
          (∑ k : Cx, (if E.ct (e k false) = some j then (1-6*E.C.q)*(1 - prof b l (min x (m-x))) else 0))/Fintype.card Cx := by
        have h3 : ∑ k : Cx, (if E.ct (e k false) = some j then (1-6*E.C.q)*(1 - prof b l (min x (m-x))) else 0) =
            Nj j*((1-6*E.C.q)*(1 - prof b l (min x (m-x)))) := by
          rw [sum_mul]; exact sum_congr rfl fun k _ => by rw [ite_mul, one_mul, zero_mul]
        rw [h3]; ring
      rw [h2]
      refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) N0'.le
      rw [if_neg (show ¬ (e k true ∉ E.PI ∧ E.ct (e k true) = some j) from fun h3 => hct k j h3.2), add_zero]
      by_cases h3 : E.ct (e k false) = some j
      · rw [if_pos ⟨(h.sub k false).2.2, h3⟩, if_pos h3]
        exact mul_le_mul_of_nonneg_left ((hP.le _).trans (pr x)) q6
      · rw [if_neg fun h4 => h3 h4.2, if_neg h3]
  · refine shift_loss (f:=Eh) hP.nn hE1 hP.anti hJ₂ (δ:=60 + 96*w + A₀) (fun d _ hd hdc => (hD d hd).2 hdc) |>.trans ?_
    push_cast; exact le_rfl

end LargeTrees.Place
