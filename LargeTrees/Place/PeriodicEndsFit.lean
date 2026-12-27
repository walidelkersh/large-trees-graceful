import LargeTrees.Place.HubEndsFit
import LargeTrees.Place.LayoutSums
import LargeTrees.Place.PeriodicEnds

/-!
# Periodic ends satisfy the conditions of a layout
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows LargeTrees.Start
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {m n H w : ℕ} {Cx : Type} [Fintype Cx] [DecidableEq Cx]
  {E : Env m H} {P : Shape V} {t : ℕ} {T : Finset (Shape.Tile V)} {e₀ : V × V} {e : Cx → V → Fin (m+1)}
  {Eh : ℕ → ℝ} {q : ℝ} {A₀ J₀ C b l s₀ r k₀ M L hm : ℕ}

/-- Side of a slot. -/
def lII (P : Shape V) (t : ℕ) (T : Finset (Shape.Tile V)) : {τ // τ ∈ T} ⊕ Fin (P.W t) → V → Bool :=
  Sum.elim (fun τ v => P.side τ.1 v) fun _ v => P.cl v

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.slot_le (h : CellsII E P t T e₀ e k₀ M) (hw : 0 < w) (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : 6*q ≤ 1)
    (hC : C = k₀*P.W t + (2*M + 2*(w*stZ P t))) (z : ℕ) {τ} {v : V} (hv : v ∈ AII P t T e₀ τ) :
    A1 n w (fun k => aII P t T q τ*Eh (P.W t*k + C)) (pII P t T τ v + k₀*P.st t (P.cl v)) (P.st t (P.cl v)) (stZ P t) z ≤
      if z % P.st t (P.cl v) = pII P t T τ v % P.st t (P.cl v) then aII P t T q τ*Eh z else 0 := by
  have h1 := A1_le (n:=n) (g:=fun k => aII P t T q τ*Eh (P.W t*k + C)) (p:=pII P t T τ v + k₀*P.st t (P.cl v)) (x:=z)
    (M:=aII P t T q τ*Eh z) hw (h.st0 (P.cl v)) h.Z0 (st_dvd P t (P.cl v))
    (mul_nonneg (aII_nn q0 q1 τ) (hP.nn z)) fun k _ j hj h2 => by
      refine mul_le_mul_of_nonneg_left (hP.anti ?_) (aII_nn q0 q1 τ)
      have h3 := h.pb τ hv
      have h4 := Nat.mul_le_mul_left k₀ (st_le P t (P.cl v))
      have h5 := Nat.mul_le_mul_right k (st_le P t (P.cl v))
      have h6 : stZ P t*j ≤ w*stZ P t := by rw [mul_comm w]; exact Nat.mul_le_mul_left _ hj.le
      omega
  rwa [Nat.add_mul_mod_self_right] at h1

omit [Fintype Cx] [DecidableEq Cx] in
/-- Digit of the labels of single edges. -/
theorem CellsII.inr_dig (h : CellsII E P t T e₀ e k₀ M) (ρ : Fin (P.W t)) (v : V) :
    Shape.dig P.K (P.cl v) (pII P t T (.inr ρ) v) = P.K - 2 := by
  have h10 := xs_dig (ρ:=ρ.val) h.k3 h.KW
  show Shape.dig P.K (P.cl v) (if P.cl v then xs P.K (P.W t) ρ else ρ + P.W t - xs P.K (P.W t) ρ) = _
  cases P.cl v
  · exact h10.2.2
  · exact h10.2.1

theorem dig_st {x y : ℕ} (β s : Bool) (h : x % P.st t β = y % P.st t β) : Shape.dig P.K s x = Shape.dig P.K s y := by
  refine dig_mod s ?_
  rw [← Nat.mod_mod_of_dvd x (st_KK P t β), h, Nat.mod_mod_of_dvd y (st_KK P t β)]

omit [Fintype Cx] [DecidableEq Cx] in
/-- Labels of tiles. -/
theorem CellsII.lab_inl (h : CellsII E P t T e₀ e k₀ M) {N : ℝ} (hN : 0 ≤ N) (β : Bool) (z : ℕ) :
    ∑ τ : {τ // τ ∈ T}, ∑ v ∈ τ.1.2.1, (if P.side τ.1 v = β ∧ z % P.st t (P.cl v) = τ.1.2.2 v % P.st t (P.cl v) then N else 0) ≤
      if Shape.dig P.K β z = P.K - 2 then 0 else N := by
  split
  next hd =>
    refine (sum_eq_zero fun τ _ => sum_eq_zero fun v hv => if_neg fun ⟨h1, h2⟩ => ?_).le
    have h3 := h.hT.free τ.1 τ.2 v hv
    rw [h1, ← dig_st (P.cl v) β h2, hd] at h3
    have := h.k3
    omega
  · rw [sum_sigma']
    refine sum_if_le' hN _ (fun z' : (_ : {τ // τ ∈ T}) × V =>
      P.side z'.1.1 z'.2 = β ∧ z % P.st t (P.cl z'.2) = z'.1.1.2.2 z'.2 % P.st t (P.cl z'.2)) fun a ha a' ha' h1 h2 => ?_
    obtain ⟨_, h3⟩ := mem_sigma.1 ha
    obtain ⟨_, h4⟩ := mem_sigma.1 ha'
    obtain ⟨⟨τ, hτ⟩, v⟩ := a
    obtain ⟨⟨τ', hτ'⟩, v'⟩ := a'
    have key (σ : Shape.Tile V) (hσ : σ ∈ T) (u : V) (hu : u ∈ σ.2.1) (h5 : z % P.st t (P.cl u) = σ.2.2 u % P.st t (P.cl u)) :
        ∃ k, z + stZ P t*M = σ.2.2 u + k*P.st t (P.cl u) := by
      obtain ⟨z', hz'⟩ := st_dvd P t (P.cl u)
      have h6 : (z + stZ P t*M) % P.st t (P.cl u) = σ.2.2 u % P.st t (P.cl u) := by
        rw [hz', mul_assoc, Nat.add_mul_mod_self_left, h5]
      have h7 : σ.2.2 u ≤ z + stZ P t*M :=
        (h.bd σ hσ u hu).trans ((Nat.le_mul_of_pos_left _ h.Z0).trans (Nat.le_add_left _ _))
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h7).1 h6.symm
      exact ⟨k, by rw [mul_comm k]; omega⟩
    obtain ⟨k, hk⟩ := key τ hτ v h3 h1.2
    obtain ⟨k', hk'⟩ := key τ' hτ' v' h4 h2.2
    obtain ⟨h5, h6⟩ := h.hT.lab τ hτ τ' hτ' v h3 v' h4 (h1.1.trans h2.1.symm) k k' (hk.symm.trans hk')
    subst h5; rw [show v = v' from h6]

omit [Fintype Cx] [DecidableEq Cx] in
/-- Labels of single edges. -/
theorem CellsII.lab_inr (h : CellsII E P t T e₀ e k₀ M) {N : ℝ} (hN : 0 ≤ N) (β : Bool) (z : ℕ) :
    ∑ ρ : Fin (P.W t), ∑ v ∈ ({e₀.1, e₀.2} : Finset V),
      (if P.cl v = β ∧ z % P.st t (P.cl v) = pII P t T (.inr ρ) v % P.st t (P.cl v) then N else 0) ≤
      if Shape.dig P.K β z = P.K - 2 then P.W t*N else 0 := by
  split
  · refine (sum_le_card_nsmul univ _ N fun ρ _ => ?_).trans (le_of_eq ?_)
    · refine sum_if_le' hN _ (fun v => P.cl v = β ∧ z % P.st t (P.cl v) = pII P t T (.inr ρ) v % P.st t (P.cl v))
        fun v hv v' hv' h1 h2 => ?_
      obtain ⟨b3, b4⟩ := P.bip _ h.e0
      have h3 := h1.1.trans h2.1.symm
      rw [mem_insert, mem_singleton] at hv hv'
      rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
      · rfl
      · rw [b3, b4] at h3; exact (Bool.false_ne_true h3.symm).elim
      · rw [b3, b4] at h3; exact (Bool.false_ne_true h3).elim
      · rfl
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  next hd =>
    refine (sum_eq_zero fun ρ _ => sum_eq_zero fun v _ => if_neg fun ⟨h1, h2⟩ => hd ?_).le
    rw [dig_st (P.cl v) β h2, ← h1]
    exact h.inr_dig ρ v

omit [Fintype Cx] [DecidableEq Cx] in
/-- One side. -/
theorem CellsII.side_le (h : CellsII E P t T e₀ e k₀ M) (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : 12*(P.W t*q) ≤ 1)
    (q2 : 10*q ≤ 1) (β : Bool) (z : ℕ) :
    ∑ τ, ∑ v ∈ AII P t T e₀ τ, (if lII P t T τ v = β ∧ z % P.st t (P.cl v) = pII P t T τ v % P.st t (P.cl v) then
      aII P t T q τ*Eh z else 0) ≤ (1-5*q)*Eh z := by
  rw [Fintype.sum_sum_type]
  have hz := hP.nn z
  have b1 := h.lab_inl (N:=(1-6*q)*Eh z) (mul_nonneg (by linarith only [q2, q0]) hz) β z
  have b2 := h.lab_inr (N:=6*q*Eh z) (mul_nonneg (by linarith only [q0]) hz) β z
  have h1 : 12*(P.W t*q)*Eh z ≤ 1*Eh z := mul_le_mul_of_nonneg_right q1 hz
  have h2 : 10*q*Eh z ≤ 1*Eh z := mul_le_mul_of_nonneg_right q2 hz
  have h3 : 0 ≤ q*Eh z := mul_nonneg q0 hz
  have e1 (τ) : aII P t T q (.inl τ) = 1-6*q := rfl
  have e2 (ρ) : aII P t T q (.inr ρ) = 6*q := rfl
  have e3 (τ : {τ // τ ∈ T}) : AII P t T e₀ (.inl τ) = τ.1.2.1 := rfl
  have e4 (ρ) : AII P t T e₀ (.inr ρ) = {e₀.1, e₀.2} := rfl
  have e5 (τ : {τ // τ ∈ T}) (v) : lII P t T (.inl τ) v = P.side τ.1 v := rfl
  have e6 (ρ) (v) : lII P t T (.inr ρ) v = P.cl v := rfl
  have e7 (τ : {τ // τ ∈ T}) (v) : pII P t T (.inl τ) v = τ.1.2.2 v := rfl
  simp only [e1, e2, e3, e4, e5, e6, e7]
  refine (add_le_add b1 b2).trans ?_
  split
  · nlinarith only [h1, h2, h3]
  · linarith only [h3]

omit [DecidableEq Cx] in
/-- **Label load of the periodic ends.** -/
theorem CellsII.LV_le (h : CellsII E P t T e₀ e k₀ M) (hR : (tII q Eh P t T e₀ k₀ C e).Good E w L r A₀ J₀ s₀ hm)
    (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : 12*(P.W t*q) ≤ 1) (q2 : 10*q ≤ 1)
    (hC : C = k₀*P.W t + (2*M + 2*(w*stZ P t))) (hN : 0 < Fintype.card Cx) (hmb : 2*(2^l*b) ≤ m) {x : ℕ}
    (hx : x ≤ m) (Q : Fin (m+1) → Prop) : (E.fam w ((tII q Eh P t T e₀ k₀ C e).part n w)).LV Q x ≤
      (1-5*q)*(1 - prof b l (min x (m-x))) := by
  have hN' : (0:ℝ) < Fintype.card Cx := by exact_mod_cast hN
  have q3 : 6*q ≤ 1 := by linarith only [q0, q2]
  have q5 : 0 ≤ 1 - 5*q := by linarith only [q0, q2]
  rw [hR.LV_eq Q hx, div_le_iff₀ hN']
  refine (sum_le_card_nsmul univ _ ((1-5*q)*(1 - prof b l (min x (m-x)))) fun k _ => ?_).trans
    (le_of_eq ((nsmul_eq_mul _ _).trans (mul_comm _ _)))
  have h1 (τ) : ∑ v ∈ ((tII (m:=m) q Eh P t T e₀ k₀ C e).A τ).filter (fun v => Q ((tII (m:=m) q Eh P t T e₀ k₀ C e).e k v)),
      A1 n w ((tII (m:=m) q Eh P t T e₀ k₀ C e).g τ) ((tII (m:=m) q Eh P t T e₀ k₀ C e).p τ v)
        ((tII (m:=m) q Eh P t T e₀ k₀ C e).s τ v) ((tII (m:=m) q Eh P t T e₀ k₀ C e).st τ)
        (atd m ((tII (m:=m) q Eh P t T e₀ k₀ C e).lf τ v) x) ≤
      ∑ v ∈ AII P t T e₀ τ, (if lII P t T τ v = true ∧ x % P.st t (P.cl v) = pII P t T τ v % P.st t (P.cl v) then
        aII P t T q τ*Eh x else 0) +
      ∑ v ∈ AII P t T e₀ τ, (if lII P t T τ v = false ∧ (m-x) % P.st t (P.cl v) = pII P t T τ v % P.st t (P.cl v) then
        aII P t T q τ*Eh (m-x) else 0) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => A1_nn (gII_nn hP q0 q3 τ)).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have h2 (z) := h.slot_le (n:=n) hR.hw hP q0 q3 hC z hv
    show A1 n w (fun k => aII P t T q τ*Eh (P.W t*k + C)) (pII P t T τ v + k₀*P.st t (P.cl v)) (P.st t (P.cl v)) (stZ P t)
      (atd m (lII P t T τ v) x) ≤ _
    cases lII P t T τ v
    · refine (h2 (m-x)).trans (le_of_eq ?_)
      simp only [Bool.false_eq_true, false_and, if_false, true_and, zero_add]
    · refine (h2 x).trans (le_of_eq ?_)
      simp only [Bool.true_eq_false, false_and, if_false, true_and, add_zero]
  refine (sum_le_sum fun τ _ => h1 τ).trans ?_
  rw [sum_add_distrib]
  have b1 := h.side_le hP q0 q1 q2 true x
  have b2 := h.side_le hP q0 q1 q2 false (m-x)
  have pr : 1 - prof b l (m-x) ≤ 1 - prof b l (min x (m-x)) := sub_le_sub_left (prof_mono (min_le_right _ _)) _
  have pl : 1 - prof b l x ≤ 1 - prof b l (min x (m-x)) := sub_le_sub_left (prof_mono (min_le_left _ _)) _
  refine (add_le_add b1 b2).trans ?_
  rcases le_or_lt (2^l*b) x with h3 | h3
  · rw [hP.zero x h3, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_left ((hP.le _).trans pr) q5
  · rw [hP.zero (m-x) (by omega), mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left ((hP.le _).trans pl) q5

omit [Fintype Cx] [DecidableEq Cx] in
theorem tII_sum (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : 6*q ≤ 1) (W0 : 0 < P.W t) :
    ∑ τ, ∑ k ∈ range n, (tII (m:=m) q Eh P t T e₀ k₀ C e).g τ k ≤ ((T.card + P.W t)*(2^l*b) : ℕ) := by
  have h1 (τ) : ∑ k ∈ range n, (tII (m:=m) q Eh P t T e₀ k₀ C e).g τ k ≤ (2^l*b : ℕ) := by
    have h3 : ∑ k ∈ range n, (tII (m:=m) q Eh P t T e₀ k₀ C e).g τ k ≤
        ∑ k ∈ range n, (if k < 2^l*b then (1:ℝ) else 0) := by
      refine sum_le_sum fun k _ => ?_
      obtain ⟨g1, g2, g3⟩ := tII_g (m:=m) (k₀:=k₀) (C:=C) (e:=e) (e₀:=e₀) hP q0 q1 τ k
      split
      · exact g2
      next h4 =>
        refine (Classical.byContradiction fun h5 => h4 ?_ : _ = (0:ℝ)).le
        have h6 := g3 h5
        have h7 : k ≤ P.W t*k := Nat.le_mul_of_pos_left _ W0
        omega
    refine h3.trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h4 : (range n).filter (fun k => k < 2^l*b) ⊆ range (2^l*b) := fun k hk => mem_range.2 (mem_filter.1 hk).2
    have h5 := card_le_card h4
    rw [card_range] at h5
    exact_mod_cast h5
  refine (sum_le_card_nsmul univ _ _ fun τ _ => h1 τ).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **Loads of the periodic ends.** -/
theorem CellsII.ends (h : CellsII E P t T e₀ e k₀ M) (hR : (tII E.C.q Eh P t T e₀ k₀ C e).Good E w L r A₀ J₀ s₀ hm)
    (hP : Prof Eh b l) (q1 : 12*(P.W t*E.C.q) ≤ 1) (q2 : 10*E.C.q ≤ 1)
    (hC : C = k₀*P.W t + (2*M + 2*(w*stZ P t))) (hN0 : 0 < Fintype.card Cx)
    (hN : (T.card + P.W t)*(2^l*b) ≤ Fintype.card Cx) (hbn : 2^l*b ≤ n)
    (hmb : 2*(2^l*b) ≤ m) (hct : ∀ k v j, E.ct (e k v) ≠ some j) {J₂ : ℕ} (hJ₂ : C ≤ J₂) :
    (∑ τ, ∑ k ∈ range n, (tII (m:=m) E.C.q Eh P t T e₀ k₀ C e).g τ k ≤ Fintype.card Cx) ∧
    (∀ x ≤ m, (E.fam w ((tII E.C.q Eh P t T e₀ k₀ C e).part n w)).LV (fun v => v ∉ E.PI) x ≤
      (1 - 5*E.C.q)*(1 - prof b l (min x (m-x)))) ∧
    (∃ tq : Fin H → ℝ, (∀ j, 0 ≤ tq j) ∧ ∑ j, tq j ≤ 1 - 5*E.C.q ∧ ∀ j, ∀ x ≤ m,
      (E.fam w ((tII E.C.q Eh P t T e₀ k₀ C e).part n w)).LV (fun v => v ∉ E.PI ∧ E.ct v = some j) x ≤
        tq j*(1 - prof b l (min x (m-x)))) ∧
    (∀ d, 1 ≤ d → d ≤ m → (E.fam w ((tII E.C.q Eh P t T e₀ k₀ C e).part n w)).LD hR.hw
      (E.fam w ((tII E.C.q Eh P t T e₀ k₀ C e).part n w)).new d ≤ Eh (m-d)) ∧
    ∑ d ∈ (Icc 1 m).filter (fun d => d + J₂ ≤ m), (Eh (m-d) - (E.fam w ((tII E.C.q Eh P t T e₀ k₀ C e).part n w)).LD hR.hw
      (E.fam w ((tII E.C.q Eh P t T e₀ k₀ C e).part n w)).new d) ≤ (2*M + 2*(w*stZ P t) : ℕ) := by
  have q0 := E.C.q0
  have q3 : 6*E.C.q ≤ 1 := by linarith only [q0, q2]
  have hE1 (h) : Eh h ≤ 1 := (hP.le h).trans (sub_le_self _ (prof_nn _ _ _))
  refine ⟨?_, fun x hx => h.LV_le hR hP q0.le q1 q2 hC hN0 hmb hx _, ?_, fun d _ hd => h.LD_le hR hP q0.le q3 hC hN0 hd, ?_⟩
  · refine (tII_sum hP q0.le q3 h.W0).trans ?_
    exact_mod_cast hN
  · refine ⟨fun _ => 0, fun _ => le_rfl, ?_, fun j x _ => ?_⟩
    · rw [sum_const_zero]; linarith only [q0, q2]
    · rw [zero_mul, Tiles.LV_zero fun k v h1 => hct k v j h1.2]
  · refine shift_loss (f:=Eh) hP.nn hE1 hP.anti hJ₂ (δ:=2*M + 2*(w*stZ P t)) fun d hd _ hdc => ?_
    rcases lt_or_le (m-d) n with h1 | h1
    · exact h.LD_ge hR hP q0.le q3 hC hN0 hdc h1
    · rw [hP.zero _ (by omega)]
      exact Fam.LD_nn _ (fun i U => div_nonneg (hR.g0 _ _) (Nat.cast_nonneg _)) _ _

end LargeTrees.Place
