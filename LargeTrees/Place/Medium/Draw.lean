import LargeTrees.Place.Medium.Tests

/-!
# One draw for all events

`med_draw`: for a placed core there are a colouring and disjoint undrawn pieces such that the rows statement `Q`, the greedy lists, the repair supply, the number of drawn labels
and all tests are as expected.
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function Real LargeTrees.Rows LargeTrees.Place.Med RandomTree.Colour
open scoped Classical

theorem prob_nand {B : Type} [Fintype B] (p : Law B) {U V : B → Prop} {a b : ℝ} (h1 : prob p (fun y => ¬ U y) ≤ a) (h2 : prob p (fun y => ¬ V y) ≤ b) :
    prob p (fun y => ¬ (U y ∧ V y)) ≤ a + b := by
  have h3 := prob_union p (fun y => ¬ (U y ∧ V y)) (univ : Finset Bool) (fun o y => ¬ (if o = true then U y else V y)) fun y hy => by
    by_cases h : U y
    · exact ⟨false, mem_univ _, fun h' => hy ⟨h, h'⟩⟩
    · exact ⟨true, mem_univ _, fun h' => h h'⟩
  rw [Fintype.sum_bool] at h3
  simp only [if_true, Bool.false_eq_true, if_false] at h3
  linarith only [h1, h2, h3]

theorem prob_ex {B : Type} [Fintype B] (p : Law B) {U : B → Prop} (h : prob p (fun y => ¬ U y) < 1) : ∃ y, U y := by
  refine Classical.byContradiction fun h1 => ?_
  push_neg at h1
  have h2 : prob p (fun y => ¬ U y) = 1 := by
    rw [prob_eq]
    simp only [h1, not_false_eq_true, if_true]
    exact constant _ _
  linarith only [h, h2]

variable {m T : ℕ} {P : Fin T → Fin (m+1)} {wr : Fin T → ℝ}

/-- Weight of the sites whose leaf at length `d` gets the label `x`. -/
def rw₁ (P : Fin T → Fin (m+1)) (wr : Fin T → ℝ) (d : ℕ) (x : Fin (m+1)) : ℝ := ∑ j, wr j * ind ((P j).val + d = x.val)

theorem rw₁_sum (d : ℕ) (V : Fin (m+1) → Prop) : ∑ x, rw₁ P wr d x * ind (V x) = ∑ j, wr j * ind (∃ x : Fin (m+1), (P j).val + d = x.val ∧ V x) := by
  simp only [rw₁, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : ∃ x : Fin (m+1), (P j).val + d = x.val
  · obtain ⟨x, hx⟩ := h
    rw [sum_eq_single x (fun z _ hz => by rw [ind_neg fun h => hz (Fin.ext (h.symm.trans hx)), mul_zero, zero_mul]) fun h => absurd (mem_univ x) h, ind_pos hx, mul_one]
    congr 1
    refine congrArg ind (propext ⟨fun h => ⟨x, hx, h⟩, fun ⟨z, h1, h2⟩ => ?_⟩)
    rwa [show x = z from Fin.ext (hx.symm.trans h1)]
  · push_neg at h
    rw [ind_neg (fun ⟨x, h1, _⟩ => h x h1), mul_zero]
    exact sum_eq_zero fun x _ => by rw [ind_neg (h x), mul_zero, zero_mul]

variable {J J₀ J₁ n L w H Y : ℕ}

/-- Tests: number of objects, completion tests, repair tests. -/
def tst₃ (J J₀ Y : ℕ) (P : Fin T → Fin (m+1)) (wc wr : Fin T → ℝ) (Us : Finset (Nm m)) : Bool ⊕ (Bool × Fin 4 × Fin (m+1)) → Nm m → ℝ
  | .inl o, v => ind (if o = true then Reg J J₀ Y v else Dl J J₀ Y v)
  | .inr (o, x), v => if cen x ∉ Us ∧ cen x ≠ (2, 0) then tw P (if o = true then wc else wr) x v * ind (Reg J J₀ Y v) else 0

theorem med_draw (L : ℕ) {ε₂ : ℝ} (hε₂ : 0 < ε₂) : ∃ q₀ γ c₃ : ℝ, 0 < q₀ ∧ 0 < γ ∧ 0 < c₃ ∧
    ∀ {m T J J₀ J₁ n w H Y : ℕ} {Lf Bk : Type} [Fintype Lf] [Fintype Bk] {lo : Lf → Bool} {e : Lf → ℕ} {q τ c D ε δ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/5) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) (hm : 1 ≤ m)
      (_ : Bd lo e m J J₀ n L w H q τ c D ε δ Bk) (_ : 2*w + 4 ≤ Y) (_ : H < Y) (_ : 4*Y ≤ m) (_ : J₁ ≤ J₀) (_ : 2*δ + 8*L/w ≤ q₀)
      {P : Fin T → Fin (m+1)} {wc wr : Fin T → ℝ} {Us : Finset (Nm m)} {cn : Fin T → Finset (Fin 4 × ℤ × ℤ)} {a b Rl M a' b' Rl' M' R R' Rf B b₁ b₂ : ℝ}
      (_ : Spr P wc Us cn a b Rl M) (_ : Spr P wr Us cn a' b' Rl' M') (_ : 0 ≤ Rl) (_ : 0 ≤ Rl')
      (_ : ∀ x, cen x ∉ Us → cen x ≠ ((2 : Fin 3), (0 : Fin (m+1))) → ∀ j, ∀ n ∈ cn j, ∀ l ∈ lns x, ¬ (n.1 = tg (knd x) 1 ∧ n.2.1 = l.1 ∧ n.2.2 = l.2))
      (_ : 2*(a + b*(3*Y : ℕ)) ≤ R) (_ : 2*(Rl + 2*a) ≤ R) (_ : 2*(a' + b'*(3*Y : ℕ)) ≤ R') (_ : 2*(Rl' + 2*a') ≤ R') (_ : ((3*Y : ℕ) : ℝ) ≤ Rf) (_ : (Us.card : ℝ) ≤ Rf)
      (_ : 2*(a+b) ≤ B) (_ : 2*(a'+b') ≤ B) (_ : 1 ≤ B) (_ : M ≤ 2*m) (_ : M' ≤ 2*m) (_ : 0 < M')
      (_ : B * (log (2 * ((8*(m+1)+2 : ℕ) : ℝ) + 1) + 1) ≤ γ * m) (_ : 6 * ((8*(m+1)+2 : ℕ) : ℝ) * exp (-(c₃ * m / B)) ≤ 1/8)
      {Q : (Fin (m+1) → Col 0) → Prop} (_ : prob (product (mcol m J q τ hq hq1 hτ hτ1 hm).P) (fun y => ¬ Q y) ≤ 1/4)
      (_ : prob (product (mcol m J q τ hq hq1 hτ hτ1 hm).P) (fun y => ¬ Lsts m (cs q) (drawn (Colours.sel 0) y)) ≤ 1/8)
      (_ : 0 ≤ b₁) (_ : 0 ≤ b₂) (_ : ((m+1 : ℕ) : ℝ) * (2 * exp (-(b₁^2 / (2*(B*M'))))) ≤ 1/8) (_ : 2 * exp (-(b₂^2 / (2*(1*((m+1 : ℕ) : ℝ))))) ≤ 1/8),
      ∃ (y : Fin (m+1) → Col 0) (Mp : Finset (Edg m L w Lf Bk)), Q y ∧ Lsts m (cs q) (drawn (Colours.sel 0) y) ∧ (∀ v ∈ drawn (Colours.sel 0) y, ¬ Never m J v) ∧
        (∀ d, 1 ≤ d → d ≤ m → q * ∑ j, wr j * ind ((P j).val + d ≤ m) - b₁ ≤ ∑ j, wr j * ind ((P j).val + d ≤ m ∧ (ob 1 ((P j).val + d) : Nm m) ∈ drawn (Colours.sel 0) y)) ∧
        ((univ.filter fun x : Fin (m+1) => ((1 : Fin 3), x) ∈ drawn (Colours.sel 0) y).card : ℝ) ≤ q * ((m+1 : ℕ) : ℝ) + b₂ ∧
        (∀ e₁ ∈ Mp, ∀ e₂ ∈ Mp, e₁ ≠ e₂ → Idx e₁ ≠ Idx e₂ ∧ Disjoint (gO (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e₁) (gO (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e₂)) ∧
        (∀ e₁ ∈ Mp, ∀ v ∈ gO (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e₁, v ∉ drawn (Colours.sel 0) y) ∧
        (∑ v : Nm m, ind (Reg J J₀ Y v) * ind (v ∉ drawn (Colours.sel 0) y ∧ ∀ e₁ ∈ Mp, v ∉ gO (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e₁) ≤
          bnd m H L n w ε D δ (3*(m+1 : ℕ)) Rf 1 + ε₂ * m) ∧
        (∑ v : Nm m, ind (Dl J J₀ Y v) * ind (v ∉ drawn (Colours.sel 0) y ∧ ∀ e₁ ∈ Mp, v ∉ gO (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e₁) ≤
          bnd m H L n w ε D δ J Rf 1 + ε₂ * m) ∧
        (∀ x, cen x ∉ Us → cen x ≠ ((2 : Fin 3), (0 : Fin (m+1))) →
          ∑ v, tw P wc x v * ind (Reg J J₀ Y v) * ind (v ∉ drawn (Colours.sel 0) y ∧ ∀ e₁ ∈ Mp, v ∉ gO (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e₁) ≤ bnd m H L n w ε D δ M R B + ε₂ * m) ∧
        ∀ x, cen x ∉ Us → cen x ≠ ((2 : Fin 3), (0 : Fin (m+1))) →
          ∑ v, tw P wr x v * ind (Reg J J₀ Y v) * ind (v ∉ drawn (Colours.sel 0) y ∧ ∀ e₁ ∈ Mp, v ∉ gO (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e₁) ≤ bnd m H L n w ε D δ M' R' B + ε₂ * m := by
  obtain ⟨q₀, γ, c₃, hq₀, hγ, hc₃, main⟩ := round_draw (r:=2*L+1) (K:=6) (ε:=ε₂) (by omega) (by norm_num) hε₂
  refine ⟨q₀, γ, c₃, hq₀, hγ, hc₃, ?_⟩
  intro m T J J₀ J₁ n w H Y Lf Bk _ _ lo e q τ c D ε δ hq hq1 hτ hτ1 hm h hYw hYH hYm hJ hqs P wc wr Us cn a b Rl M a' b' Rl' M' R R' Rf B b₁ b₂ s1 s2 r1 r2 hx b1 b2 b1' b2' f1 f2 B1 B2 B3 M1 M2 M0 l1 l2
    Q hQ hLs hb₁ hb₂ d1 d2
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith only [hm1]
  have hB0 : 0 < B := by linarith only [B3]
  set C := mcol m J q τ hq hq1 hτ hτ1 hm with hCd
  set S := bulk lo e m J J₀ L w H q τ c D ε with hSd
  -- probabilities of the objects
  have p0 (i : Fin 3) (hi : i ≠ 2) (x : Fin (m+1)) : pr C.P (Colours.sel 0) (i, x) ≤ q := by
    by_cases hx0 : x.val = 0
    · rw [show x = 0 from Fin.ext hx0, mcol_zero]; exact hq.le
    · have h1 := C.pr_eq.1 i hi x.val (by omega) (Nat.lt_succ_iff.1 x.2)
      rw [ob_fin] at h1; exact h1.le
  have p2 (d : Fin (m+1)) : pr C.P (Colours.sel 0) (2, d) ≤ 1 - Med.Pl m J q τ d.val := by
    by_cases hd : d.val = 0
    · rw [show d = 0 from Fin.ext hd, mcol_zero, ← mpd_eq]; exact mpd_nn hq hτ hτ1 hm _
    · exact (mcol_len hq hq1 hτ hτ1 hm d (by omega)).le
  have hP := h.pcs (P:=C.P) (sel:=Colours.sel 0) (X₀:=Us ∪ Zo m J₀ J₁) (fun x => (p0 0 (by decide) x).trans (by linarith only [hq1])) (p0 1 (by decide)) p2 hqs
  let ω := tst₃ J J₀ Y P wc wr Us
  have sp (o : Bool) : ∃ a b, 0 ≤ a + b ∧ 2*(a+b) ≤ B ∧ (∀ j, 0 ≤ (if o = true then wc else wr) j) ∧ (∀ x v, tw P (if o = true then wc else wr) x v ≤ 2*(a+b)) ∧ ∀ x, ∑ v, tw P (if o = true then wc else wr) x v ≤ 2*m := by
    cases o
    · exact ⟨a', b', add_nonneg s2.a0 s2.b0, B2, s2.w0, fun x v => s2.point v, fun x => s2.total.trans M2⟩
    · exact ⟨a, b, add_nonneg s1.a0 s1.b0, B1, s1.w0, fun x v => s1.point v, fun x => s1.total.trans M1⟩
  have oy {o x} (h : cen x ∉ Us ∧ cen x ≠ (2, 0)) (v) : ω (.inr (o, x)) v = tw P (if o = true then wc else wr) x v * ind (Reg J J₀ Y v) := if_pos h
  have oz {o x} (h : ¬ (cen x ∉ Us ∧ cen x ≠ (2, 0))) (v) : ω (.inr (o, x)) v = 0 := if_neg h
  have hω (j v) : 0 ≤ ω j v ∧ ω j v ≤ B := by
    rcases j with o | ⟨o, x⟩
    · exact ⟨ind_nonneg _, (ind_le_one _).trans B3⟩
    · obtain ⟨a₁, b₁, _, h2, h3, h4, _⟩ := sp o
      by_cases hh : cen x ∉ Us ∧ cen x ≠ (2, 0)
      · rw [oy hh]
        exact ⟨mul_nonneg (tw_nonneg h3 v) (ind_nonneg _), (mul_le_of_le_one_right (tw_nonneg h3 v) (ind_le_one _)).trans ((h4 x v).trans h2)⟩
      · rw [oz hh]
        exact ⟨le_rfl, hB0.le⟩
  have hωK (j) : ∑ v, ω j v ≤ 6 * m := by
    rcases j with o | ⟨o, x⟩
    · refine (sum_le_sum fun v _ => ind_le_one _).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast; linarith only [hm1]
    · obtain ⟨a₁, b₁, _, _, h3, _, h5⟩ := sp o
      by_cases hh : cen x ∉ Us ∧ cen x ≠ (2, 0)
      · rw [sum_congr rfl fun v _ => oy hh v]
        refine (sum_le_sum fun v _ => mul_le_of_le_one_right (tw_nonneg h3 v) (ind_le_one _)).trans ((h5 x).trans (by linarith only [hm0]))
      · rw [sum_congr rfl fun v _ => oz hh v, sum_const_zero]; positivity
  have hcard : (Fintype.card (Bool ⊕ (Bool × Fin 4 × Fin (m+1))) : ℝ) = ((8*(m+1)+2 : ℕ) : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    congr 1; ring
  have e6 := main m (Col 0) C.P (Colours.sel 0) (Lf ⊕ Bk) (Edg m L w Lf Bk) (Bool ⊕ (Bool × Fin 4 × Fin (m+1))) Idx _ _ ω m B hP hm0 hB0 hω hωK (by rw [hcard]; exact l1)
  rw [hcard] at e6
  -- repair supply
  have rn (d x) : 0 ≤ rw₁ P wr d x := sum_nonneg fun j _ => mul_nonneg (s2.w0 j) (ind_nonneg _)
  have rs (d) : ∑ x, rw₁ P wr d x = ∑ j, wr j * ind ((P j).val + d ≤ m) := by
    have h1 := rw₁_sum (P:=P) (wr:=wr) d fun _ => True
    simp only [ind_pos trivial, mul_one, and_true] at h1
    rw [h1]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    exact congrArg ind (propext ⟨fun ⟨x, hx⟩ => by have := x.2; omega, fun h => ⟨⟨(P j).val + d, by omega⟩, rfl⟩⟩)
  have rB (d x) : rw₁ P wr d x ≤ B := by
    have h1 := s2.win ((x.val : ℤ) - d) 1
    refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ind_mono fun h => ?_) (s2.w0 j)) (h1.trans ?_)
    · constructor <;> push_cast <;> omega
    · have := add_nonneg s2.a0 s2.b0
      push_cast; linarith only [B2, this]
  have e4 : prob (product C.P) (fun y => ¬ ∀ d, 1 ≤ d → d ≤ m → q * ∑ j, wr j * ind ((P j).val + d ≤ m) - b₁ ≤
      ∑ j, wr j * ind ((P j).val + d ≤ m ∧ (ob 1 ((P j).val + d) : Nm m) ∈ drawn (Colours.sel 0) y)) ≤ 1/8 := by
    refine le_trans ((prob_union _ _ (range (m+1)) (fun d y => b₁ ≤ |∑ x, rw₁ P wr d x * ind (((1 : Fin 3), x) ∈ drawn (Colours.sel 0) y) - ∑ x, rw₁ P wr d x * pr C.P (Colours.sel 0) (1, x)|)
      fun y hy => ?_).trans (sum_le_card_nsmul _ _ _ fun d _ => mcol_sum hq hq1 hτ hτ1 hm (k:=B) (W:=M') hB0 M0 (fun x => ⟨rn d x, rB d x⟩) ?_ hb₁)) ?_
    · push_neg at hy
      obtain ⟨d, h1, h2, h3⟩ := hy
      refine ⟨d, mem_range.2 (by omega), ?_⟩
      have h4 : ∑ x, rw₁ P wr d x * pr C.P (Colours.sel 0) (1, x) = q * ∑ j, wr j * ind ((P j).val + d ≤ m) := by
        rw [← rs, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx0 : 1 ≤ x.val
        · rw [mcol_lab hq hq1 hτ hτ1 hm x hx0, mul_comm]
        · have h5 : rw₁ P wr d x = 0 := sum_eq_zero fun j _ => by rw [ind_neg (by omega), mul_zero]
          rw [h5, zero_mul, mul_zero]
      have h6 : ∑ x, rw₁ P wr d x * ind (((1 : Fin 3), x) ∈ drawn (Colours.sel 0) y) = ∑ j, wr j * ind ((P j).val + d ≤ m ∧ (ob 1 ((P j).val + d) : Nm m) ∈ drawn (Colours.sel 0) y) := by
        rw [rw₁_sum]
        refine sum_congr rfl fun j _ => ?_
        congr 1
        refine congrArg ind (propext ⟨fun ⟨x, hx, h⟩ => ⟨by have := x.2; omega, ?_⟩, fun ⟨h, h'⟩ => ⟨(ob 1 ((P j).val + d) : Nm m).2, (ob_val h).symm, h'⟩⟩)
        rw [hx, ob_fin]; exact h
      dsimp only
      rw [h4, h6]
      refine le_trans ?_ (neg_abs_le _ |> neg_le_neg |>.trans_eq (neg_neg _))
      linarith only [h3]
    · exact (rs d).le.trans ((sum_le_sum fun j _ => mul_le_of_le_one_right (s2.w0 j) (ind_le_one _)).trans s2.tot)
    · rw [card_range, nsmul_eq_mul]; exact d1
  -- drawn labels
  have e5 : prob (product C.P) (fun y => ¬ ((univ.filter fun x : Fin (m+1) => ((1 : Fin 3), x) ∈ drawn (Colours.sel 0) y).card : ℝ) ≤ q * ((m+1 : ℕ) : ℝ) + b₂) ≤ 1/8 := by
    refine le_trans (prob_le _ fun y hy => ?_) ((mcol_sum hq hq1 hτ hτ1 hm (ω:=fun _ => 1) (k:=1) (W:=((m+1 : ℕ) : ℝ)) one_pos (by positivity) (fun _ => ⟨zero_le_one, le_rfl⟩)
      (by rw [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]) hb₂).trans d2)
    have h1 : ∑ x : Fin (m+1), (1:ℝ) * ind (((1 : Fin 3), x) ∈ drawn (Colours.sel 0) y) = ((univ.filter fun x : Fin (m+1) => ((1 : Fin 3), x) ∈ drawn (Colours.sel 0) y).card : ℝ) := by
      rw [card_filter]; push_cast
      exact sum_congr rfl fun x _ => by rw [one_mul, ind_eq]
    have h2 : ∑ x : Fin (m+1), (1:ℝ) * pr C.P (Colours.sel 0) (1, x) ≤ q * ((m+1 : ℕ) : ℝ) := by
      refine (sum_le_card_nsmul _ _ q fun x _ => by rw [one_mul]; exact p0 1 (by decide) x).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, card_univ, Fintype.card_fin, mul_comm]
    rw [h1]
    refine le_trans ?_ (le_abs_self _)
    push_neg at hy
    linarith only [hy, h2]
  have all := prob_nand _ hQ (prob_nand _ hLs (prob_nand _ (mcol_never hq hq1 hτ hτ1 hm (J:=J)).le (prob_nand _ e4 (prob_nand _ e5 (e6.trans l2)))))
  obtain ⟨y, y1, y2, y3, y4, y5, Mp, z1, z2, z3⟩ := prob_ex _ (all.trans_lt (by norm_num))
  refine ⟨y, Mp, y1, y2, y3, y4, y5, z1, z2, ?_, ?_, fun x x1 x2 => ?_, fun x x1 x2 => ?_⟩
  · exact (z3 (.inl true)).trans (add_le_add_right (flat_unc hq hq1 hτ hτ1 hm h hYw hYH hYm hJ h.δ0 (fun v hv => hv) Reg_card f1 f2) _)
  · exact (z3 (.inl false)).trans (add_le_add_right (flat_unc hq hq1 hτ hτ1 hm h hYw hYH hYm hJ h.δ0 (fun v hv => hv.1) Dl_card f1 f2) _)
  · have h1 := z3 (.inr (true, x))
    have h2 (v) : ω (.inr (true, x)) v = tw P wc x v * ind (Reg J J₀ Y v) := if_pos ⟨x1, x2⟩
    unfold unc at h1
    simp only [h2] at h1
    exact h1.trans (add_le_add_right (test_unc hq hq1 hτ hτ1 hm h hYw hYH hYm hJ h.δ0 s1 r1 b1 b2 B1 (hx x x1 x2)) _)
  · have h1 := z3 (.inr (false, x))
    have h2 (v) : ω (.inr (false, x)) v = tw P wr x v * ind (Reg J J₀ Y v) := if_pos ⟨x1, x2⟩
    unfold unc at h1
    simp only [h2] at h1
    exact h1.trans (add_le_add_right (test_unc hq hq1 hτ hτ1 hm h hYw hYH hYm hJ h.δ0 s2 r2 b1' b2' B2 (hx x x1 x2)) _)

end LargeTrees.Place
