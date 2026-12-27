import LargeTrees.Place.Medium.LostWeight
import LargeTrees.Place.Medium.RateRegularity

/-!
# The bulk for medium piles

`Bd.pcs`: the pieces of the bulk satisfy the hypotheses of the rounding. `bulk_unc`: every test finds little uncovered weight, apart from the middle labels
and the short lengths (`Deep`).
-/

noncomputable section

namespace LargeTrees.Place.Med
open Finset LargeTrees.Rows Function
open RandomTree.Colour (Law)
open scoped Classical

variable {m J J₀ n L w H : ℕ} {q τ c D ε δ : ℝ} {Lf Bk : Type} [Fintype Lf] [Fintype Bk] {lo : Lf → Bool} {e : Lf → ℕ}

/-- The bulk with the rates `rte`, `rmp`. -/
def bulk (lo : Lf → Bool) (e : Lf → ℕ) (m J J₀ L w H : ℕ) (q τ c D ε : ℝ) : Blk Lf where
  lo := lo
  e := e
  g t := (1-ε) * sf H (rte m J J₀ q τ c D) t
  b s := if s + 2*w + 2 + J ≤ m then (1-ε) * (rmp c D J₀ (s/2) / L) else 0

/-- Numerical conditions on the bulk. -/
structure Bd (lo : Lf → Bool) (e : Lf → ℕ) (m J J₀ n L w H : ℕ) (q τ c D ε δ : ℝ) (Bk : Type) [Fintype Bk] : Prop where
  rt : Rt m J J₀ n q τ c D
  hw : 0 < w
  L2 : L % 2 = 0
  L0 : 0 < L
  e0 : ∀ l, e l ≤ H
  e1 : ∀ l, 1 ≤ e l
  HJ : H < J₀
  ε0 : 0 ≤ ε
  ε1 : ε ≤ 1
  W : ∀ o, (1-ε) * (((m+1) * (1-q) - ct m J J₀ w c D) / 2) ≤ ((univ.filter fun l => lo l = o).card : ℝ)
  B : (1-ε) * ct m J J₀ w c D ≤ L * Fintype.card Bk
  B0 : 0 < Fintype.card Bk ∨ c = 0
  δ0 : 0 ≤ δ
  W1 : ∀ o, 1 ≤ δ * ((univ.filter fun l => lo l = o).card : ℝ)
  B1 : Nonempty Bk → 1 ≤ δ * Fintype.card Bk
  site : ∀ o x, ((univ.filter fun l => lo l = o ∧ e l = x).card : ℝ) ≤ δ * ((univ.filter fun l => lo l = o).card : ℝ)

theorem c_le (h : Rt m J J₀ n q τ c D) : c ≤ 1 := by
  have h3 : c ≤ c * (1 + D) := le_mul_of_one_le_right h.c0 (by linarith only [h.D0])
  linarith only [h3, h.cD, h.q0]

theorem rte_le_one (h : Rt m J J₀ n q τ c D) (t : ℕ) : rte m J J₀ q τ c D t ≤ 1 := by
  by_cases ht : t ≤ m
  · have h1 := lab_load h ht
    have h2 := rte_nonneg h (m-t)
    have h3 := rmp_nonneg (J₀:=J₀) h.c0 h.D0.le (min t (m-t))
    linarith only [h1, h2, h3, h.q0]
  · rw [rte, if_pos (.inr (by omega))]; exact zero_le_one

theorem Bd.ok (h : Bd lo e m J J₀ n L w H q τ c D ε δ Bk) : (bulk lo e m J J₀ L w H q τ c D ε).Ok m L w J H Bk (rte m J J₀ q τ c D) (rmp c D J₀) := by
  have hε : 0 ≤ 1 - ε := by linarith only [h.ε1]
  have hε' : 1 - ε ≤ 1 := by linarith only [h.ε0]
  have hL : (0:ℝ) < L := by exact_mod_cast h.L0
  have hT := rte_nonneg h.rt
  have hR (k) := rmp_nonneg (J₀:=J₀) h.rt.c0 h.rt.D0.le k
  refine ⟨h.hw, h.L2, h.L0, h.e0, fun t => mul_nonneg hε (sf_nonneg hT t), fun t ht => ?_, fun t h' hh => ?_, hT, fun o => ?_, fun s => ?_, fun s hs => ?_, fun s => ?_, hR,
    fun _ _ => rmp_mono h.rt.c0 h.rt.D0.le, ?_⟩
  · refine Classical.byContradiction fun h1 => ht ?_
    have h2 : rte m J J₀ q τ c D t = 0 := if_pos (.inl ((Nat.le_of_not_lt h1).trans_lt h.HJ))
    have h3 := sf_le' (H:=H) (T:=rte m J J₀ q τ c D) t
    show (1-ε) * _ = 0
    rw [le_antisymm (h3.trans h2.le) (sf_nonneg hT t), mul_zero]
  · exact (mul_le_of_le_one_left (sf_nonneg hT _) hε').trans (sf_le hh)
  · refine le_trans ?_ (h.W o)
    show ∑ t : Fin (m+1), (1-ε) * _ ≤ _
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun t _ => sf_le' _).trans ?_) hε
    have h1 := rte_ct h.rt w
    linarith only [h1]
  · show 0 ≤ if s + 2*w + 2 + J ≤ m then _ else _
    split
    · exact mul_nonneg hε (div_nonneg (hR _) hL.le)
    · exact le_rfl
  · exact Classical.byContradiction fun h1 => hs (if_neg h1)
  · show (if s + 2*w + 2 + J ≤ m then _ else _) ≤ _
    split
    · exact mul_le_of_le_one_left (div_nonneg (hR _) hL.le) hε'
    · exact div_nonneg (hR _) hL.le
  · have h1 := div_le_div_of_nonneg_right h.B hL.le
    rw [mul_div_cancel_left₀ _ hL.ne'] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [ct, mul_div_assoc, sum_div, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    show (if s.val + 2*w + 2 + J ≤ m then _ else _) = _
    split
    · rfl
    · rw [zero_div, mul_zero]
theorem mul_ind_zero {p : Prop} (x : ℝ) (h : ¬ p) : x * ind p = 0 := by rw [ind_neg h, mul_zero]

/-- Objects of a good piece. -/
def gO (S : Blk Lf) (X₀ : Finset (Nm m)) (e : Edg m L w Lf Bk) : Finset (Nm m) := if Gd S X₀ e then Obs S e else ∅
/-- Weight of a good piece. -/
def gW (S : Blk Lf) (X₀ : Finset (Nm m)) (hw : 0 < w) (e : Edg m L w Lf Bk) : ℝ := if Gd S X₀ e then wtE S hw e else 0

theorem wtE_nonneg {S : Blk Lf} {T Ψ : ℕ → ℝ} {hw : 0 < w} (hS : S.Ok m L w J H Bk T Ψ) (e : Edg m L w Lf Bk) : 0 ≤ wtE S hw e := by
  rcases e with ⟨l, t⟩ | ⟨β, s, σ⟩
  · exact div_nonneg (hS.g0 _) (Wd_nonneg _)
  · exact mul_nonneg (div_nonneg (hS.b0 _) (Nat.cast_nonneg _)) ((offs (Fin L) w hw).pos σ)

omit [Fintype Lf] [Fintype Bk] in
theorem Obs_card (hL : 0 < L) (S : Blk Lf) (e : Edg m L w Lf Bk) : (Obs S e).card + 1 ≤ 2*L + 1 := by
  rcases e with ⟨l, t⟩ | ⟨β, s, σ⟩
  · have h1 : (Obs S (.inl (l, t) : Edg m L w Lf Bk)).card ≤ 2 := card_le_two
    omega
  · have h1 := (card_union_le ((range L).image fun i => (ob 1 (slab m s σ i) : Nm m)) ((range (L-1)).image fun i => ob 2 (slen m s σ i))).trans (Nat.add_le_add card_image_le card_image_le)
    rw [card_range, card_range] at h1
    show (_ ∪ _ : Finset (Nm m)).card + 1 ≤ _
    omega

theorem Gd_apart {S : Blk Lf} {T Ψ : ℕ → ℝ} (hS : S.Ok m L w J H Bk T Ψ) {X₀ : Finset (Nm m)} {e : Edg m L w Lf Bk} (h : Gd S X₀ e) {u v : Nm m} (hu : u ∈ Obs S e) (hv : v ∈ Obs S e) (huv : u ≠ v) :
    u.2 ≠ v.2 := by
  rcases e with ⟨l, t⟩ | ⟨β, s, σ⟩
  · have ht := Nat.lt_succ_iff.1 t.isLt
    have h1 : ats m (S.lo l) t ≠ t.val - S.e l := h.2.1
    have a1 : (ob 1 (ats m (S.lo l) t) : Nm m).2.val = _ := ob_val (ats_le ht)
    have a2 : (ob 2 (t.val - S.e l) : Nm m).2.val = _ := ob_val ((Nat.sub_le _ _).trans ht)
    rcases mem_insert.1 hu with h2 | h2 <;> rcases mem_insert.1 hv with h3 | h3
    · exact absurd (h2.trans h3.symm) huv
    · rw [h2, mem_singleton.1 h3]; exact fun h4 => h1 (by rw [← a1, ← a2, h4])
    · rw [h3, mem_singleton.1 h2]; exact fun h4 => h1 (by rw [← a1, ← a2, h4])
    · exact absurd ((mem_singleton.1 h2).trans (mem_singleton.1 h3).symm) huv
  · have hs := hS.br s h.2.2
    obtain ⟨a, ha, rfl⟩ := mem_blk.1 hu
    obtain ⟨b, hb, rfl⟩ := mem_blk.1 hv
    intro h4
    have h5 := congrArg Fin.val h4
    rw [slO, slO, ob_val (sv_le hS.hw hs σ a), ob_val (sv_le hS.hw hs σ b)] at h5
    exact h.2.1 a ha b hb (fun h6 => huv (by rw [h6])) h5

/-- A test on a good piece. -/
theorem Gd_sum {S : Blk Lf} {T Ψ : ℕ → ℝ} (hS : S.Ok m L w J H Bk T Ψ) {X₀ : Finset (Nm m)} {e : Edg m L w Lf Bk} (h : Gd S X₀ e) (ω : Nm m → ℝ) :
    ∑ v, ω v * ind (v ∈ Obs S e) = Om S ω e := by
  have h0 : ∑ v, ω v * ind (v ∈ Obs S e) = ∑ v ∈ Obs S e, ω v := by
    rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ Obs S e), sum_eq_zero (s:=univ.filter fun v => v ∉ Obs S e) fun v hv => by rw [ind_neg (mem_filter.1 hv).2, mul_zero], add_zero,
      sum_congr rfl fun v hv => by rw [ind_pos (mem_filter.1 hv).2, mul_one]]
    exact sum_congr (by ext v; simp) fun _ _ => rfl
  rw [h0]
  rcases e with ⟨l, t⟩ | ⟨β, s, σ⟩
  · exact sum_pair fun h1 => absurd (congrArg Prod.fst h1) (show (1 : Fin 3) ≠ 2 by decide)
  · have hs := hS.br s h.2.2
    have h1 : Obs S (.inr (β, s, σ) : Edg m L w Lf Bk) = (slt L).image (slO m s σ) := by ext v; rw [mem_blk, mem_image]
    rw [h1, sum_image fun a ha b hb h2 => ?_]
    · rfl
    · refine Classical.byContradiction fun hab => h.2.1 a ha b hb hab ?_
      have h5 := congrArg (fun v : Nm m => v.2.val) h2
      dsimp only at h5
      rwa [slO, slO, ob_val (sv_le hS.hw hs σ a), ob_val (sv_le hS.hw hs σ b)] at h5

variable {𝒜 : Type} [Fintype 𝒜] {P : Fin (m+1) → Law 𝒜} {sel : 𝒜 → Fin 3 → Prop} {X₀ : Finset (Nm m)}

theorem Bd.pcs (h : Bd lo e m J J₀ n L w H q τ c D ε δ Bk) (p0 : ∀ x, pr P sel (0, x) ≤ 1/2) (p1 : ∀ x, pr P sel (1, x) ≤ q) (p2 : ∀ d, pr P sel (2, d) ≤ 1 - Pl m J q τ d.val)
    {q₀ : ℝ} (hq₀ : 2*δ + 8*L/w ≤ q₀) :
    Pcs P sel (Idx (m:=m) (L:=L) (w:=w)) (gO (Bk:=Bk) (bulk lo e m J J₀ L w H q τ c D ε) X₀) (gW (bulk lo e m J J₀ L w H q τ c D ε) X₀ h.hw) (2*L+1) q₀ := by
  set S := bulk lo e m J J₀ L w H q τ c D ε with hSdef
  have hS := h.ok
  rw [← hSdef] at hS
  have hL : (0:ℝ) < L := by exact_mod_cast h.L0
  have hw0 : (0:ℝ) < w := by exact_mod_cast h.hw
  have hP (k) : rmp c D J₀ k ≤ 1 := (rmp_le h.rt.c0 k).trans (c_le h.rt)
  have hg (t) : S.g t ≤ 1 := (hS.gT t 0 (Nat.zero_le _)).trans (rte_le_one h.rt t)
  have w0 (e) := wtE_nonneg (hw:=h.hw) (Bk:=Bk) hS e
  have gw (e : Edg m L w Lf Bk) {p : Prop} {r : Prop} (hpr : Gd S X₀ e → p → r) : gW S X₀ h.hw e * ind p ≤ wtE S h.hw e * ind r := by
    unfold gW
    split
    · next hg => exact mul_le_mul_of_nonneg_left (ind_mono (hpr hg)) (w0 e)
    · rw [zero_mul]; exact mul_nonneg (w0 e) (ind_nonneg _)
  have gm {e : Edg m L w Lf Bk} {v} (hg : Gd S X₀ e) (hv : v ∈ gO S X₀ e) : v ∈ Obs S e := by unfold gO at hv; rwa [if_pos hg] at hv
  have hδ : δ ≤ q₀ := by
    have h1 : 0 ≤ 8*(L:ℝ)/w := by positivity
    linarith only [h1, hq₀, h.δ0]
  refine ⟨fun v => ?_, fun e => ?_, fun e => ?_, fun e u hu v hv huv => ?_, fun i => ?_, fun v => ?_, fun u v huv => ?_, fun i v => ?_⟩
  · obtain ⟨i, x⟩ := v
    fin_cases i
    · exact p0 x
    · exact (p1 x).trans (by linarith only [h.rt.q4])
    · have h1 := Pl_ge h.rt (Nat.lt_succ_iff.1 x.isLt)
      exact (p2 x).trans (by linarith only [h1, h.rt.q4])
  · unfold gW; split; exact w0 e; exact le_rfl
  · unfold gO; split
    · exact Obs_card h.L0 S e
    · rw [card_empty]; omega
  · unfold gO at hu hv
    split at hu
    · next hg => rw [if_pos hg] at hv; exact Gd_apart hS hg hu hv huv
    · exact absurd hu (not_mem_empty _)
  · refine (sum_le_sum fun e _ => gw e fun _ h => h).trans ?_
    rw [sum_edge]
    rcases i with l₀ | β₀
    · refine (add_le_of_le_of_nonpos ?_ (sum_nonpos fun β _ => sum_nonpos fun s _ => sum_nonpos fun σ _ => (mul_ind_zero _ fun h => Sum.inr_ne_inl h).le))
      refine le_trans (sum_eq_single l₀ (fun l _ hl => sum_eq_zero fun t _ => mul_ind_zero _ fun h => hl (Sum.inl.inj h)) fun h => absurd (mem_univ _) h).le ?_
      have hW0 : 0 < Wd S (S.lo l₀) := by
        have h1 := h.W1 (S.lo l₀)
        refine lt_of_le_of_ne (Wd_nonneg _) fun h2 => ?_
        have h3 : ((univ.filter fun l => lo l = S.lo l₀).card : ℝ) = 0 := h2.symm
        rw [h3, mul_zero] at h1
        exact absurd h1 (by norm_num)
      refine le_trans (sum_le_sum fun t _ => mul_le_of_le_one_right (w0 _) (ind_le_one _)) ?_
      show ∑ t : Fin (m+1), S.g t / Wd S (S.lo l₀) ≤ 1
      rw [← sum_div, div_le_one hW0]
      exact hS.gs _
    · refine (add_le_of_nonpos_of_le (sum_nonpos fun l _ => sum_nonpos fun t _ => (mul_ind_zero _ fun h => Sum.inl_ne_inr h).le) ?_)
      refine le_trans (sum_eq_single β₀ (fun β _ hl => sum_eq_zero fun s _ => sum_eq_zero fun σ _ => mul_ind_zero _ fun h => hl (Sum.inr.inj h)) fun h => absurd (mem_univ _) h).le ?_
      have hB0 : (0:ℝ) < Fintype.card Bk := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β₀⟩
      refine le_trans (sum_le_sum fun s _ => sum_le_sum fun σ _ => mul_le_of_le_one_right (w0 _) (ind_le_one _)) ?_
      show ∑ s : Fin (m+1), ∑ σ, S.b s / Fintype.card Bk * (offs (Fin L) w h.hw).mass σ ≤ 1
      simp only [← mul_sum, (offs (Fin L) w h.hw).total, mul_one]
      rw [← sum_div, div_le_one hB0]
      exact hS.bs
  · refine (sum_le_sum fun e _ => gw e fun hg => gm hg).trans ((load_le hS v).trans ?_)
    have hv2 := Nat.lt_succ_iff.1 v.2.isLt
    obtain ⟨i, x⟩ := v
    have g1 (t) : S.g t ≤ rte m J J₀ q τ c D t := hS.gT t 0 (Nat.zero_le _)
    fin_cases i
    · have h1 := p0 x
      show (0:ℝ) ≤ 1 - pr P sel (0, x)
      linarith only [h1]
    · have h1 := p1 x
      have h2 := lab_load h.rt hv2
      have h3 := g1 x; have h4 := g1 (m-x)
      show S.g x + S.g (m-x) + _ ≤ 1 - pr P sel (1, x)
      dsimp only at h2 ⊢
      linarith only [h1, h2, h3, h4]
    · have h1 := p2 x
      have h2 := len_load h.rt hv2
      show 2 * rte m J J₀ q τ c D x + (if J ≤ x.val then _ else _) ≤ 1 - pr P sel (2, x)
      dsimp only at h2 ⊢
      linarith only [h1, h2]
  · exact (sum_le_sum fun e _ => gw e fun hg h => ⟨gm hg h.1, gm hg h.2⟩).trans ((link_le hS hP hg h.δ0 h.site huv).trans hq₀)
  · exact (sum_le_sum fun e _ => gw e fun hg h => ⟨h.1, gm hg h.2⟩).trans ((index_le hS hP hg (fun l => h.W1 _) h.B1 i v).trans hδ)

end LargeTrees.Place.Med
