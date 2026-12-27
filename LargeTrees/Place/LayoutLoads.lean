import LargeTrees.Place.BulkEnds
import LargeTrees.Place.Demand
import LargeTrees.Place.Layout

/-!
# The load inequalities of a layout
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

theorem Fam.LV_big {m H n w r : ℕ} {I ι : Type} [Fintype I] [Fintype ι] [DecidableEq ι] {F : Fam m H n w I ι}
    (h : F.Fit r) (T : Fin (m+1) → Prop) {x : ℕ} (hx : m < x) : F.LV T x = 0 := by
  unfold Fam.LV
  refine sum_eq_zero fun i _ => sum_eq_zero fun U _ => ?_
  by_cases hφ : F.φ i U = 0
  · rw [hφ, zero_mul]
  rw [sum_eq_zero, mul_zero]
  intro v hv
  have h1 := h.fit i U hφ v (mem_filter.1 hv).1
  refine if_neg fun ⟨j, hj, h2⟩ => ?_
  have h3 : F.step i*(j+1) ≤ F.step i*w := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_add, Nat.mul_one] at h3
  have := (h.stp i).1
  omega

variable {m n H w : ℕ} {Kx Cx Tx V : Type} [Fintype Kx] [DecidableEq Kx] [Fintype Cx] [DecidableEq Cx] [Fintype Tx]
  {E : Env m H} {S : Slab m n Kx} {R : Tiles m Cx Tx V} {L r A J₀ Jc s₀ hm J J₂ : ℕ}
  {e : ℝ} {ε₁ ε₂ : ℕ → ℝ} {τ K ρ₁ η κ lam b₂ : ℝ}

omit [DecidableEq Kx] in
theorem Slab.lost_nn (hw : 0 < w) (d : ℕ) : 0 ≤ S.lost E hw d :=
  sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => prob_nn _ _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => prob_nn _ _)

/-- Contacts of distinguished parents that are paid with their labels. -/
theorem Slab.Good.anc_ge (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (hdep : E.C.dep = true)
    (h0 : ∀ k, ∀ v ∈ S.Z k ∩ E.PI, ∀ y ∈ E.nbs v, (E.f₀ y).val = 0) (d : ℕ) :
    S.pc E h.hw d/m ≤ (E.fam w (S.part E.PI)).LD h.hw
      (fun i => ((E.fam w (S.part E.PI)).new i).filter ((E.fam w (S.part E.PI)).anc i)) d := by
  have hz (z : Kx × Bool) (g : ℕ → ℝ) (hg : ∀ U, 0 ≤ g U) :
      (∑ v ∈ S.Z z.1 ∩ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw g v (E.f₀ y) d)/m ≤
      ∑ U : Fin n, g U/m * ∑ a ∈ ((E.fam w (S.part E.PI)).new z).filter ((E.fam w (S.part E.PI)).anc z),
        prob (offs (Fin (m+1)) w h.hw) (fun X => (E.fam w (S.part E.PI)).len z U X a = d) := by
    have hsub : S.Z z.1 ∩ E.PI ⊆ (S.part E.PI).Z z := by
      obtain ⟨k, o⟩ := z
      cases o
      · exact subset_rfl
      · exact inter_subset_left
    have h1 (U : Fin n) : ∑ v ∈ S.Z z.1 ∩ E.PI, ∑ y ∈ E.nbs v, cont h.hw (S.tl v) (S.cl v) (E.f₀ y) v d U ≤
        ∑ a ∈ ((E.fam w (S.part E.PI)).new z).filter ((E.fam w (S.part E.PI)).anc z),
          prob (offs (Fin (m+1)) w h.hw) (fun X => (E.fam w (S.part E.PI)).len z U X a = d) := by
      rw [sum_filter, sum_new (F:=E.fam w (S.part E.PI)) (h.disj z)]
      refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun a _ => by
        split; exacts [prob_nn _ _, le_rfl]))
      refine le_trans (sum_le_sum fun v hv => ?_) (sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
        sum_nonneg fun y _ => by split; exacts [prob_nn _ _, le_rfl])
      refine sum_le_sum fun y hy => ?_
      have hy' := mem_filter.1 hy
      have h2 : (E.fam w (S.part E.PI)).anc z s(v, y) :=
        ⟨v, hsub hv, (mem_inter.1 hv).2, y, rfl, hy'.1, Or.inl ⟨(mem_inter.1 hv).2, hdep, h0 z.1 v hv y hy⟩⟩
      rw [if_pos h2]
      have h3 (X) : (E.fam w (S.part E.PI)).len z U X s(v, y) = _ := h.len_ct (hsub hv) hy'.1
      simp only [h3]
      exact le_rfl
    refine le_trans (le_of_eq ?_) (sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (h1 U)
      (div_nonneg (hg U) (Nat.cast_nonneg _)))
    simp only [mul_sum]
    rw [sum_div, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_div, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    unfold Slab.ct
    rw [← Fin.sum_univ_eq_sum_range (fun U => g U * cont h.hw (S.tl v) (S.cl v) (E.f₀ y) v d U) n, sum_div]
    exact sum_congr rfl fun U _ => by ring
  unfold Fam.LD Slab.pc
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_le_sum fun k _ => ?_
  rw [Fintype.sum_bool]
  simp only [sum_add_distrib]
  rw [add_div]
  exact add_le_add (hz (k, true) S.full Slab.full_nn) (hz (k, false) S.rest Slab.rest_nn)

namespace Layout

/-- Length loads of bulk and tiles. -/
def bl (E : Env m H) (S : Slab m n Kx) (hw : 0 < w) (d : ℕ) : ℝ :=
  (E.fam w (S.part E.PI)).LD hw (E.fam w (S.part E.PI)).new d
def tl (E : Env m H) (R : Tiles m Cx Tx V) (n : ℕ) (hw : 0 < w) (d : ℕ) : ℝ :=
  (E.fam w (R.part n w)).LD hw (E.fam w (R.part n w)).new d

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem new_eq (hw : 0 < w) (d : ℕ) : (E.all S R w).LD hw (E.all S R w).new d = bl E S hw d + tl E R n hw d :=
  join_LD hw d

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem Nc_dep (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) (hdep : E.C.dep = true) :
    E.C.q*m - 1 ≤ S.Nc E := by
  have h1 : (S.Nc E : ℝ) = ∑ k, ((S.Z k ∩ E.PI).card : ℝ) := by
    unfold Slab.Nc; push_cast
    refine sum_congr rfl fun k _ => ?_
    rw [card_eq_sum_ones]; push_cast
    exact sum_congr rfl fun v hv => by rw [(h.dep0 hdep k v hv).2, Nat.cast_one]
  rw [h1]; exact h.pi1

/-- Part of the demand that is not a load. -/
def ex (E : Env m H) (S : Slab m n Kx) (hw : 0 < w) (d : ℕ) : ℝ :=
  if E.C.dep = true then E.C.q - S.pc E hw d/m else 0

theorem dem_bd (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) (d : ℕ) :
    (E.all S R w).dem h.hS.hw d ≤ bl E S h.hS.hw d + tl E R n h.hS.hw d + E.th + ex E S h.hS.hw d := by
  have h1 := Fam.dem_le (F:=E.all S R w) h.hS.hw h.fit (fun _ v _ hv j hj => h.ctj v hv j hj) d
  have h2 := Fam.LD_split (F:=E.all S R w) h.hS.hw d
  rw [new_eq] at h2
  have h3 : (E.all S R w).LD h.hS.hw (fun i => ((E.all S R w).new i).filter ((E.all S R w).anc i)) d =
      (E.fam w (S.part E.PI)).LD h.hS.hw
        (fun i => ((E.fam w (S.part E.PI)).new i).filter ((E.fam w (S.part E.PI)).anc i)) d +
      (E.fam w (R.part n w)).LD h.hS.hw
        (fun i => ((E.fam w (R.part n w)).new i).filter ((E.fam w (R.part n w)).anc i)) d := by
    unfold Fam.LD
    rw [Fintype.sum_sum_type]
    rfl
  have h4 := Fam.LD_nn (F:=E.fam w (S.part E.PI)) h.hS.hw (h.hS.fit h.hE).nn
    (fun i => ((E.fam w (S.part E.PI)).new i).filter ((E.fam w (S.part E.PI)).anc i)) d
  have h5 := Fam.LD_nn (F:=E.fam w (R.part n w)) h.hS.hw (h.hR.fit (n:=n) h.hE).nn
    (fun i => ((E.fam w (R.part n w)).new i).filter ((E.fam w (R.part n w)).anc i)) d
  have h6 : (E.all S R w).dem h.hS.hw d = (E.all S R w).LD h.hS.hw (E.all S R w).free d +
      ∑ j, (E.all S R w).LQ j (d + (E.all S R w).C.a j) + (if E.C.dep = true then E.C.q else 0) + E.th := rfl
  rw [h6]
  unfold ex
  by_cases hdep : E.C.dep = true
  · have h7 := h.hS.anc_ge hdep (fun k v hv => (h.dep0 hdep k v hv).1) d
    rw [if_pos hdep, if_pos hdep]
    linarith only [h1, h2, h3, h5, h7]
  · rw [if_neg hdep, if_neg hdep]
    linarith only [h1, h2, h3, h4, h5]

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem ex_up (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) {d : ℕ} (hd : 1 ≤ d) :
    S.pc E h.hS.hw d/m + ex E S h.hS.hw d ≤ qc E S := by
  unfold ex qc
  split
  · linarith only
  · rw [add_zero]
    exact div_le_div_of_nonneg_right (h.hS.pc_bd hd).2.1 (Nat.cast_nonneg _)

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem ex_low (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) {d : ℕ}
    (hd : 2^(S.l+2)*S.b ≤ d) (hdJ : d + J₂ ≤ m) :
    qc E S - 1/m ≤ S.pc E h.hS.hw d/m ∧ ex E S h.hS.hw d ≤ 1/m := by
  have hm := h.m0
  have c2 := h.hS.c₂
  have hn := h.hS.hn
  have j2 := h.j2
  have hD : S.b ≤ 2^(S.l+2)*S.b := Nat.le_mul_of_pos_left _ (by positivity)
  have h1 := (h.hS.pc_bd (d:=d) (by omega)).2.2 (by omega) (by omega)
  have h2 : (0:ℝ) ≤ 1/m := by positivity
  have h3 : (S.Nc E : ℝ)/m ≤ S.pc E h.hS.hw d/m := div_le_div_of_nonneg_right h1 hm.le
  unfold ex qc
  split
  next hdep =>
    have h4 : E.C.q - 1/m ≤ S.Nc E/m := by
      rw [le_div_iff₀ hm, sub_mul, div_mul_cancel₀ _ hm.ne']
      exact h.Nc_dep hdep
    constructor <;> linarith only [h3, h4]
  · exact ⟨by linarith only [h2, h3], h2⟩

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem prf (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) {d : ℕ} (hd : d ≤ m) :
    0 ≤ 1 - E.C.q + E.C.q*τ - goal m E.C.q τ d ∧
      (1 - prof S.b S.l (m-d))*(1 - E.C.q + E.C.q*τ - goal m E.C.q τ d) ≤ κ := by
  have hm := h.m0
  have q0 := E.C.q0
  have hb : 0 < S.b := by have := h.hS.c₂; omega
  have h1 : 1 - E.C.q + E.C.q*τ - goal m E.C.q τ d = 2*E.C.q*τ*((m-d : ℕ):ℝ)/m := by
    rw [Nat.cast_sub hd]; unfold goal
    field_simp; ring
  have hq : 0 ≤ 2*E.C.q*τ := mul_nonneg (by linarith only [q0]) h.τ0
  have h2 : 0 ≤ 1 - prof S.b S.l (m-d) := sub_nonneg.2 (prof_le_one _ _ _)
  have h3 := prof_nn S.b S.l (m-d)
  have hκ : 0 ≤ κ := by
    have h4 := h.a1
    have h5 : 0 ≤ 2*E.C.q*τ*(2^S.l*S.b) := mul_nonneg hq (by positivity)
    exact le_of_mul_le_mul_right (by linarith only [h4, h5]) hm
  have h4 : 0 ≤ 2*E.C.q*τ*((m-d : ℕ):ℝ)/m := div_nonneg (mul_nonneg hq (Nat.cast_nonneg _)) hm.le
  rw [h1]
  refine ⟨h4, ?_⟩
  by_cases h5 : 2^S.l*S.b ≤ m-d
  · rw [prof_one h.hS.l0 hb h5, sub_self, zero_mul]; exact hκ
  · refine (mul_le_of_le_one_left h4 (by linarith only [h3])).trans ?_
    rw [div_le_iff₀ hm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hq) h.a1
    exact_mod_cast (not_le.1 h5).le

/-- **Demand.** -/
theorem up (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) {d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    (E.all S R w).dem h.hS.hw d ≤ if m < d + J then 1 else goal m E.C.q τ d + E.C.q*(K*τ^2) := by
  have hm := h.m0
  have j1 := h.j1
  have h1 := h.dem_bd d
  have h2 := h.ex_up hd
  have h3 : tl E R n h.hS.hw d ≤ _ := h.t3 d hd hdm
  unfold endp at h3
  split
  next h4 =>
    rw [if_pos (by omega)] at h3
    have h5 : bl E S h.hS.hw d = _ := h.hS.LD_small hd hdm (by omega)
    linarith only [h1, h2, h3, h5]
  next h4 =>
    rw [if_neg (by omega)] at h3
    have h5 : bl E S h.hS.hw d ≤ _ := h.hS.LD_le h.hwn h.hw3 hd hdm
    obtain ⟨s1, s2, s3⟩ := h.s1 d hd (by omega)
    obtain ⟨p1, p2⟩ := h.prf hdm
    have P0 := prof_nn S.b S.l (m-d)
    have P1 := prof_le_one S.b S.l (m-d)
    have a2 := h.a2
    have a0 : (0:ℝ) ≤ 3/S.l := by positivity
    have th0 : 0 ≤ E.th := mul_nonneg (by positivity) E.C.th0.le
    have eP : (6:ℝ)/S.l = 2*(3/S.l) := by ring
    rw [eP] at a2
    obtain ⟨T, hT⟩ : ∃ T, T = S.tot E w ε₁ ε₂ (40/w + 200*e^2) d/m := ⟨_, rfl⟩
    have t2 : T ≤ 2 := by rw [hT, div_le_iff₀ hm]; exact s2
    have t3 : T ≤ goal m E.C.q τ d - qc E S + κ := by rw [hT, div_le_iff₀ hm]; exact s3
    rw [add_div, mul_div_assoc, ← hT] at h5
    generalize prof S.b S.l (m-d) = P at *
    generalize (3:ℝ)/S.l = a at *
    generalize goal m E.C.q τ d = G at *
    have hκ : 0 ≤ κ := le_trans (mul_nonneg (sub_nonneg.2 P1) p1) p2
    have g1 := mul_le_mul_of_nonneg_left t3 P0
    have g2 := mul_le_mul_of_nonneg_left t2 a0
    have g3 := mul_le_of_le_one_left hκ P1
    have g4 := mul_le_of_le_one_left th0 P1
    nlinarith only [h1, h2, h3, h5, p2, a2, g1, g2, g3, g4]

/-- Demand and goal never exceed one. -/
theorem le_one (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) {d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    (if m < d + J then 1 else max ((E.all S R w).dem h.hS.hw d) (goal m E.C.q τ d - E.C.q*(K*τ^2))) ≤ 1 := by
  have h1 := h.up hd hdm
  split
  · exact le_rfl
  next h2 =>
    rw [if_neg h2] at h1
    have h3 := (goal_ge E.C.q0.le h.τ0 hdm).2
    have h4 := mul_le_mul_of_nonneg_left h.τ1 E.C.q0.le
    have q0 := E.C.q0
    have h5 : 0 ≤ E.C.q*(K*τ^2) := mul_nonneg q0.le (mul_nonneg h.K0 (sq_nonneg _))
    rw [mul_add] at h4
    exact max_le (by linarith only [h1, h3, h4, q0]) (by linarith only [h3, h4, h5, q0])

omit [DecidableEq Cx] in
/-- Loads near the ends. -/
theorem lowS (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) {d : ℕ}
    (hd : 2^(S.l+2)*S.b ≤ d) (hd2 : d + J₂ ≤ m) (hdJ : m < d + J) :
    1 ≤ bl E S h.hS.hw d + tl E R n h.hS.hw d + (E.th + 1/m) + (endp E S J τ (m-d) - tl E R n h.hS.hw d) := by
  have c2 := h.hS.c₂
  have j1 := h.j1
  have hD : S.b ≤ 2^(S.l+2)*S.b := Nat.le_mul_of_pos_left _ (by positivity)
  have h1 := (h.ex_low hd hd2).1
  have h5 : bl E S h.hS.hw d = _ := h.hS.LD_small (d:=d) (by omega) (by omega) (by omega)
  unfold endp
  rw [if_pos (by omega)]
  linarith only [h1, h5]

/-- **Loads against demand.** -/
theorem lowB (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) {d : ℕ}
    (hd : 2^(S.l+2)*S.b ≤ d) (hdJ : d + J ≤ m) :
    max ((E.all S R w).dem h.hS.hw d) (goal m E.C.q τ d - E.C.q*(K*τ^2)) ≤
      bl E S h.hS.hw d + tl E R n h.hS.hw d + (E.th + 1/m) + S.lost E h.hS.hw d/m +
        (endp E S J τ (m-d) - tl E R n h.hS.hw d) := by
  have hm := h.m0
  have c2 := h.hS.c₂
  have j3 := h.j3
  have hD : S.b ≤ 2^(S.l+2)*S.b := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨h1, h2⟩ := h.ex_low hd (by omega)
  have h3 := h.dem_bd d
  have h4 : tl E R n h.hS.hw d ≤ _ := h.t3 d (by omega) (by omega)
  have h5 : _ ≤ bl E S h.hS.hw d := h.hS.LD_ge h.hwn h.hw3 hd (by omega)
  have h6 : 0 ≤ S.lost E h.hS.hw d/m := div_nonneg (Slab.lost_nn _ _) hm.le
  refine max_le (by linarith only [h2, h3, h4, h6]) ?_
  obtain ⟨s1, s2⟩ := h.s2 d (by omega) hdJ
  obtain ⟨p1, _⟩ := h.prf (d:=d) (by omega)
  have P0 := prof_nn S.b S.l (m-d)
  have P1 := prof_le_one S.b S.l (m-d)
  have a3 := h.a3
  have a0 : (0:ℝ) ≤ 3/S.l := by positivity
  have th0 : 0 ≤ E.th := mul_nonneg (by positivity) E.C.th0.le
  have eP : (6:ℝ)/S.l = 2*(3/S.l) := by ring
  rw [eP] at a3
  have q0 := E.C.q0
  have hk : 0 ≤ E.C.q*(K*τ^2)/2 := by
    have : 0 ≤ E.C.q*(K*τ^2) := mul_nonneg q0.le (mul_nonneg h.K0 (sq_nonneg _))
    linarith only [this]
  obtain ⟨T, hT⟩ : ∃ T, T = S.tot E w ε₁ ε₂ (-(40/w + 200*e^2)) d/m := ⟨_, rfl⟩
  have t2 : T ≤ 2 := by rw [hT, div_le_iff₀ hm]; exact s1
  have t3 : goal m E.C.q τ d - qc E S - E.C.q*(K*τ^2)/2 ≤ T := by rw [hT, le_div_iff₀ hm]; exact s2
  rw [add_div, sub_div, mul_div_assoc, ← hT] at h5
  have hi : (0:ℝ) ≤ 1/m := by positivity
  unfold endp
  rw [if_neg (by omega)]
  generalize S.lost E h.hS.hw d/m = lo at *
  generalize prof S.b S.l (m-d) = P at *
  generalize (3:ℝ)/S.l = a at *
  generalize goal m E.C.q τ d = G at *
  generalize E.C.q*(K*τ^2) = κ' at *
  have g1 := mul_le_mul_of_nonneg_left t3 P0
  have g2 := mul_le_mul_of_nonneg_left t2 a0
  have g3 := mul_le_of_le_one_left hk P1
  have g4 := mul_nonneg P0 th0
  have g5 := mul_nonneg (sub_nonneg.2 P1) p1
  nlinarith only [h1, h5, a3, g1, g2, g3, g4, g5, hi, th0]

end Layout
end LargeTrees.Place
