import LargeTrees.Rows.Medium.BaseLoads
import LargeTrees.Rows.Medium.FillDeficits
import LargeTrees.Rows.Medium.LongLengths
import LargeTrees.Rows.Medium.Solid

/-!
# A perfect fractional tiling of a medium pile
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

variable {C : Type} [Fintype C] {m J : ℕ} {u : C → Fin (m+1)} {E I : Finset (Md C m)}

/-- Completions of `s` by ordinary objects; those of a long length use copies of comparable depth. -/
def Ls (u : C → Fin (m+1)) (I : Finset (Md C m)) (s : Md C m) : Finset (Md C m × Md C m × Md C m) :=
  univ.filter fun e => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ (∀ z ∈ tri e, z ≠ s → z ∈ I) ∧
    ∀ d c, s ∉ I → s = ln d → e.1 = pc c → Dp (u c) d

theorem mem_Ls {s : Md C m} {e : Md C m × Md C m × Md C m} : e ∈ Ls u I s ↔ (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧
    (∀ z ∈ tri e, z ≠ s → z ∈ I) ∧ ∀ d c, s ∉ I → s = ln d → e.1 = pc c → Dp (u c) d := mem_filter.trans (and_iff_right (mem_univ _))

omit [Fintype C] in
theorem sum_part {A : Type} [Fintype A] {g : A → Md C m} (hg : Injective g) {i : Fin 3} (hp : ∀ a, (med u).part (g a) = i)
    {f : Md C m → ℝ} (hf : ∀ s ∈ E, 0 ≤ f s) (hI : I ⊆ E) :
    ∑ a, (if g a ∈ I then f (g a) else 0) ≤ ∑ s ∈ E.filter (fun s => (med u).part s = i), f s := by
  have h1 : ∑ a, (if g a ∈ I then f (g a) else 0) = ∑ s ∈ univ.image g, if s ∈ I then f s else 0 := (sum_image (f:=fun s => if s ∈ I then f s else 0) hg.injOn).symm
  rw [h1, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s hs _ => hf s (mem_filter.1 hs).1
  obtain ⟨h2, h3⟩ := mem_filter.1 hs
  obtain ⟨a, -, rfl⟩ := mem_image.1 h2
  exact mem_filter.2 ⟨hI h3, hp a⟩

/-- Weight of the rows through two objects. -/
theorem link_cut {w₀ : Nm m × Nm m × Nm m → ℝ} {b₀ O : ℝ} (hb : 0 ≤ b₀) (hwB : ∀ e, w₀ e ≤ b₀)
    (hrow : ∀ e, w₀ e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) (hO : 1 ≤ O)
    (hocc : ∀ a : Fin (m+1), ((univ.filter fun c => u c = a).card : ℝ) ≤ O) {a b : Md C m} (hab : a ≠ b) :
    link tri (cut (wM w₀ u) E) a b ≤ 2 * O * b₀ := by
  rw [link_eq]
  refine (sum_le_sum (g:=fun e : Md C m × Md C m × Md C m => if (med u).IsRow e.1 e.2.1 e.2.2 ∧ a ∈ tri e ∧ b ∈ tri e then b₀ else 0) fun e _ => ?_).trans ?_
  · have h0 : 0 ≤ if (med u).IsRow e.1 e.2.1 e.2.2 ∧ a ∈ tri e ∧ b ∈ tri e then b₀ else 0 := by split; exact hb; exact le_rfl
    dsimp only
    by_cases h1 : a ∈ tri e ∧ b ∈ tri e
    · rw [if_pos h1]
      by_cases h2 : wM w₀ u e = 0
      · unfold cut; rw [h2, ite_self]; exact h0
      · rw [if_pos ⟨wM_row hrow h2, h1⟩]
        unfold cut; split; exact hwB _; exact hb
    · rw [if_neg h1]; exact h0
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (two_objs hO hocc hab) hb

/-- Weight that the lists put on the rows through two objects. -/
theorem list_pairs {δ : Md C m → ℝ} {l O : ℝ} (hl : 0 < l) (hsz : ∀ s ∈ E, l ≤ ((Ls u I s).card : ℝ)) (hδ : ∀ s, δ s ≤ 1) (hO : 1 ≤ O)
    (hocc : ∀ a : Fin (m+1), ((univ.filter fun c => u c = a).card : ℝ) ≤ O) {a b : Md C m} (hab : a ≠ b) :
    ∑ s ∈ E, δ s * ((((Ls u I s).filter fun e => a ∈ tri e ∧ b ∈ tri e).card : ℝ) / (Ls u I s).card) ≤ 6 * O / l := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Md C m × Md C m × Md C m), Q = univ.filter fun e => (med u).IsRow e.1 e.2.1 e.2.2 ∧ a ∈ tri e ∧ b ∈ tri e := ⟨_, rfl⟩
  have hQc : (Q.card : ℝ) ≤ 2 * O := by rw [hQ]; exact two_objs hO hocc hab
  have h1 (s) (hs : s ∈ E) : δ s * ((((Ls u I s).filter fun e => a ∈ tri e ∧ b ∈ tri e).card : ℝ) / (Ls u I s).card) ≤
      ((Q.filter fun e => s ∈ tri e).card : ℝ) / l := by
    refine (mul_le_of_le_one_left (by positivity) (hδ s)).trans (div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (card_le_card fun e he => ?_)) hl (hsz s hs))
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    rw [hQ]
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_Ls.1 h1).1, h2⟩, (mem_Ls.1 h1).2.1⟩
  refine (sum_le_sum h1).trans ?_
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ hl.le
  have h2 : ∑ s ∈ E, (Q.filter fun e => s ∈ tri e).card = ∑ e ∈ Q, (E.filter fun s => s ∈ tri e).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=E) (t:=Q) fun s e => s ∈ tri e
  have h3 : ∑ e ∈ Q, (E.filter fun s => s ∈ tri e).card ≤ Q.card * 3 :=
    sum_le_card_nsmul _ _ 3 fun e _ => (card_le_card fun s hs => (mem_filter.1 hs).2).trans card_le_three
  have h4 : ((∑ s ∈ E, (Q.filter fun e => s ∈ tri e).card : ℕ) : ℝ) ≤ Q.card * 3 := by rw [h2]; exact_mod_cast h3
  rw [Nat.cast_sum] at h4
  linarith only [h4, hQc]

set_option maxHeartbeats 1000000 in
/-- **A perfect fractional tiling** from loads, lists and charges. -/
theorem med_frac {w₀ : Nm m × Nm m × Nm m → ℝ} {M g W γ B B₁ Bw O r ε e₃ ξ : ℝ}
    (h : MFull u I M g W) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hm : 1 ≤ m) (hM : M ≤ B * m) (hg : γ * m ≤ g)
    (hW : W ≤ B) (hW0 : 0 ≤ W) (hcls : ∀ j, γ * m ≤ (((med u).grp I j).card : ℝ)) (hIE : I ⊆ E) (hCB : (Fintype.card C : ℝ) ≤ B * m)
    (hw : ∀ e, 0 ≤ w₀ e) (hwB : ∀ e, w₀ e ≤ Bw / m) (hrow : ∀ e, w₀ e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) (hr : 0 ≤ r)
    (floor : ∀ e ∈ rowsM u I, r / m ≤ wM w₀ u e) (hJ1 : 1 ≤ J) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hJ : ξ * m ≤ J)
    (hlong : ∀ s ∈ E, s ∉ I → ∃ d : Fin (m+1), s = ln d ∧ d.val + J ≤ m ∧ 9 * m < 10 * d.val)
    (le1 : ∀ s ∈ E, load tri (cut (wM w₀ u) E) s ≤ 1) (hε : 0 ≤ ε) (he₃ : 0 ≤ e₃) (lo : ∀ d, ln d ∈ E → 1 - load tri (cut (wM w₀ u) E) (ln d) ≤ ε)
    (size : ∀ i, (E.filter fun s => (med u).part s = i).card = (E.filter fun s => (med u).part s = 0).card)
    (lst : ∀ s ∈ I, γ * m ≤ ((Ls u I s).card : ℝ)) (lstl : ∀ d, ln d ∈ E → ln d ∉ I → γ * ((m - d.val : ℕ) : ℝ) ≤ ((Ls u I (ln d)).card : ℝ))
    (mass : ∀ k : ℕ, J ≤ 3 * k → ((univ.filter fun c : C => (u c).val ≤ 2 * k).card : ℝ) ≤ B₁ * k)
    (hO : 1 ≤ O) (hocc : ∀ a : Fin (m+1), ((univ.filter fun c => u c = a).card : ℝ) ≤ O)
    (edge : ∀ d : Fin (m+1), ∑ c : C, ∑ y, (if dst y (u c) = d then (if lb y ∈ I then 1 - load tri (cut (wM w₀ u) E) (lb y) else 0) else 0) ≤ e₃ * m)
    (hK : ((10 + B + B₁) * ε + e₃) / γ * stab (γ^2) (solC γ B) ≤ r) :
    ∃ w', (med u).Frac E w' (O / m * (2 * Bw + 2 * r + 6 / (γ * ξ))) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hN : ((m+1 : ℕ) : ℝ) ≤ 2 * m := by push_cast; linarith only [hm1]
  have hBw : 0 ≤ Bw / m := (hw (((0,0),(1,0),(2,0)))).trans (hwB _)
  have hwn (e) : 0 ≤ wM w₀ u e := hw _
  set w := cut (wM w₀ u) E with hwdef
  have hwn' (e) : 0 ≤ w e := cut_nonneg hwn E e
  have hld (s) : 0 ≤ load tri w s := by rw [load_eq]; exact sum_nonneg fun e _ => by split; exact hwn' e; exact le_rfl
  have hδ (s) (hs : s ∈ E) : 0 ≤ 1 - load tri w s := by linarith only [le1 s hs]
  have hrow' (e) (he : w e ≠ 0) : (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ E := by
    have h1 : tri e ⊆ E := Classical.byContradiction fun h1 => he (if_neg h1)
    exact ⟨wM_row hrow fun h2 => he (by rw [hwdef]; unfold cut; rw [h2, ite_self]), h1⟩
  -- list sizes
  have hsz (s) (hs : s ∈ E) : γ * ξ * m ≤ ((Ls u I s).card : ℝ) := by
    by_cases hI : s ∈ I
    · refine le_trans ?_ (lst s hI)
      rw [mul_right_comm]; exact mul_le_of_le_one_right (by positivity) hξ1
    · obtain ⟨d, rfl, h1, h2⟩ := hlong s hs hI
      refine le_trans ?_ (lstl d hs hI)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hJ.trans (by exact_mod_cast (by omega : J ≤ m - d.val))) hγ.le
  have hpos (s) (hs : s ∈ E) : (0:ℝ) < ((Ls u I s).card : ℝ) := (by positivity : 0 < γ * ξ * m).trans_le (hsz s hs)
  -- total deficits
  have t2 : ∑ s ∈ E.filter (fun s => (med u).part s = 2), (1 - load tri w s) ≤ 2 * ε * m := by
    have h1 : ((E.filter fun s => (med u).part s = 2).card : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by
      have h2 : E.filter (fun s => (med u).part s = 2) ⊆ univ.image ln := fun s hs => by
        rcases s with c | y | d
        · exact absurd (mem_filter.1 hs).2 (show (0 : Fin 3) ≠ 2 by decide)
        · exact absurd (mem_filter.1 hs).2 (show (1 : Fin 3) ≠ 2 by decide)
        · exact mem_image.2 ⟨d, mem_univ _, rfl⟩
      exact_mod_cast (card_le_card h2).trans (card_image_le.trans (by simp))
    refine (sum_le_card_nsmul _ _ ε fun s hs => ?_).trans ?_
    · obtain ⟨h2, h3⟩ := mem_filter.1 hs
      rcases s with c | y | d
      · exact absurd h3 (show (0 : Fin 3) ≠ 2 by decide)
      · exact absurd h3 (show (1 : Fin 3) ≠ 2 by decide)
      · exact lo d h2
    · rw [nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_right (h1.trans hN) hε
      linarith only [this]
  have tD (i : Fin 3) : ∑ s ∈ E.filter (fun s => (med u).part s = i), (1 - load tri w s) ≤ 2 * ε * m :=
    (deficit_total (O:=med u) hrow' size i 2).trans_le t2
  let δ' : Md C m → ℝ := fun s => if s ∈ I then 1 - load tri w s else 0
  have hδ' (s) : 0 ≤ δ' s := by dsimp only [δ']; split; exact hδ s (hIE ‹_›); exact le_rfl
  have so (t) := spill_ord (u:=u) hδ' (D:=2*ε*m) (η:=ε) (ε₃:=e₃*m) hε (by positivity)
    ((sum_part (u:=u) (E:=E) (I:=I) (g:=pc) pc_inj (i:=0) (fun _ => rfl) hδ hIE).trans (tD 0))
    ((sum_part (u:=u) (E:=E) (I:=I) (g:=lb) lb_inj (i:=1) (fun _ => rfl) hδ hIE).trans (tD 1))
    ((sum_part (u:=u) (E:=E) (I:=I) (g:=ln) ln_inj (i:=2) (fun _ => rfl) hδ hIE).trans (tD 2))
    (fun d => by dsimp only [δ']; split; exact lo d (hIE ‹_›); exact hε) edge t
  let Dl : Finset (Fin (m+1)) := univ.filter fun d => ln d ∈ E ∧ ln d ∉ I
  have hDl (d) (hd : d ∈ Dl) : d.val + J ≤ m ∧ 9 * m < 10 * d.val := by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hd
    obtain ⟨d', h3, h4⟩ := hlong _ h1 h2
    rw [ln_inj h3]; exact h4
  have sl (t) (ht : t ∈ I) := spill_long (u:=u) hγ hB₁ hJ1 hDl (q:=fun d => ((Ls u I (ln d)).card : ℝ))
    (fun d hd => lstl d (mem_filter.1 hd).2.1 (mem_filter.1 hd).2.2) mass t fun d hd h1 => (mem_filter.1 hd).2.2 (h1 ▸ ht)
  -- rows through two objects
  have hR (a b : Md C m) (hab : a ≠ b) := two_objs (u:=u) hO hocc hab
  have key := frac_of_lists (O:=med u) (E:=E) (I:=I) (R:=rowsM u I) (w:=w) (L:=Ls u I) (r:=r/m) (δ:=((10 + B + B₁) * ε + e₃) / γ)
    (n:=m) (q₁:=2*O*(Bw/m) + 6*O/(γ*ξ*m)) (q':=2*O*(r/m)) (h.solid hγ hγ1 hB hm hM hg hW hW0 hcls) (by positivity)
    (by unfold solC; positivity) hm0 hIE (by positivity) (by positivity) (by rwa [div_mul_cancel₀ _ hm0.ne']) hwn' hrow'
    (fun e he => by rw [hwdef]; unfold cut; rw [if_pos ((mem_rowsM.1 he).2.trans hIE)]; exact floor e he) le1
    (fun s hs => card_pos.1 (Nat.cast_pos.1 (hpos s hs))) (fun s _ e he => ⟨(mem_Ls.1 he).1, (mem_Ls.1 he).2.1, (mem_Ls.1 he).2.2.1⟩)
    (fun t ht => ?_) size (fun a b hab => ?_) (fun a b hab => ?_)
  · obtain ⟨w', hw'⟩ := key
    refine ⟨w', ?_⟩
    have h1 : O / m * (2 * Bw + 2 * r + 6 / (γ * ξ)) = 2*O*(Bw/m) + 6*O/(γ*ξ*m) + 2*O*(r/m) := by field_simp; ring
    rw [h1]; exact hw'
  · rw [← sum_filter_add_sum_filter_not (E.erase t) (fun s => s ∈ I)]
    have p1 : ∑ s ∈ (E.erase t).filter (fun s => s ∈ I), (1 - load tri w s) * ((((Ls u I s).filter fun e => t ∈ tri e).card : ℝ) / (Ls u I s).card) ≤
        ((6 + B) * ε + e₃) / γ := by
      calc _ ≤ ∑ s ∈ (E.erase t).filter (fun s => s ∈ I), δ' s * ((univ.filter fun e : Md C m × Md C m × Md C m =>
            (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ t ∈ tri e).card : ℝ) / (γ * m) := sum_le_sum fun s hs => by
            obtain ⟨h1, h2⟩ := mem_filter.1 hs
            rw [show δ' s = 1 - load tri w s from if_pos h2, mul_div_assoc]
            refine mul_le_mul_of_nonneg_left (div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (card_le_card fun e he => ?_)) (by positivity) (lst s h2)) (hδ s (hIE h2))
            obtain ⟨h3, h4⟩ := mem_filter.1 he
            exact mem_filter.2 ⟨mem_univ _, (mem_Ls.1 h3).1, (mem_Ls.1 h3).2.1, h4⟩
        _ ≤ ∑ s ∈ univ.erase t, δ' s * ((univ.filter fun e : Md C m × Md C m × Md C m =>
            (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ t ∈ tri e).card : ℝ) / (γ * m) :=
            sum_le_sum_of_subset_of_nonneg (fun s hs => mem_erase.2 ⟨ne_of_mem_erase (mem_filter.1 hs).1, mem_univ _⟩)
              fun s _ _ => div_nonneg (mul_nonneg (hδ' s) (Nat.cast_nonneg _)) (by positivity)
        _ ≤ ((6 + B) * ε + e₃) * m / (γ * m) := by
            rw [← sum_div]
            refine div_le_div_of_nonneg_right ((so t).trans ?_) (by positivity)
            have := mul_le_mul_of_nonneg_right hCB hε
            linarith only [this]
        _ = _ := by rw [mul_div_mul_right _ _ hm0.ne']
    have p2 : ∑ s ∈ (E.erase t).filter (fun s => ¬ s ∈ I), (1 - load tri w s) * ((((Ls u I s).filter fun e => t ∈ tri e).card : ℝ) / (Ls u I s).card) ≤
        ε * ((4 + B₁) / γ) := by
      have a1 : (E.erase t).filter (fun s => ¬ s ∈ I) ⊆ Dl.image ln := fun s hs => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hs
        obtain ⟨d, rfl, -⟩ := hlong s (mem_of_mem_erase h1) h2
        exact mem_image.2 ⟨d, mem_filter.2 ⟨mem_univ _, mem_of_mem_erase h1, h2⟩, rfl⟩
      have a2 (s) (hs : s ∈ Dl.image ln) : s ∈ E := by
        obtain ⟨d, hd, rfl⟩ := mem_image.1 hs
        exact (mem_filter.1 hd).2.1
      refine (sum_le_sum_of_subset_of_nonneg a1 fun s hs _ => mul_nonneg (hδ s (a2 s hs)) (by positivity)).trans ?_
      rw [sum_image ln_inj.injOn]
      refine le_trans (sum_le_sum fun d hd => ?_) ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (sl t ht) hε))
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hd
      refine mul_le_mul (lo d h1) (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (by positivity) hε
      have h3 := card_rows (u:=u) (fun e => ln d ∈ tri e ∧ t ∈ tri e ∧ ∀ c, e.1 = pc c → Dp (u c) d)
      refine le_trans (Nat.cast_le.2 (card_le_card fun e he => ?_)) (h3.trans_le (le_of_eq ?_))
      · obtain ⟨h4, h5⟩ := mem_filter.1 he
        obtain ⟨b1, b2, -, b4⟩ := mem_Ls.1 h4
        exact mem_filter.2 ⟨mem_univ _, b1, b2, h5, fun c hc => b4 d c h2 rfl hc⟩
      · refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
        refine if_congr ?_ rfl rfl
        rw [mem_rw_ln]
        refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h4 => h4 c rfl, fun h4 c' hc => ?_⟩
        have : c = c' := pc_inj hc
        rwa [← this]
    refine (add_le_add p1 p2).trans (le_of_eq ?_)
    field_simp; ring
  · exact add_le_add (link_cut hBw hwB hrow hO hocc hab) (list_pairs (by positivity) hsz (fun s => by linarith only [hld s]) hO hocc hab)
  · refine mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.2 (card_le_card fun e he => ?_)) (hR a b hab)) (by positivity)
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_univ _, (mem_rowsM.1 h1).1, h2⟩

end LargeTrees.Rows
