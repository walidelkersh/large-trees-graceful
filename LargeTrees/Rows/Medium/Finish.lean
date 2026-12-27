import LargeTrees.Rows.Medium.CompletionCharges
import LargeTrees.Rows.Medium.FillDeficits
import LargeTrees.Rows.Nibble
import LargeTrees.Rows.Pick

/-!
# From a fractional tiling and a ready reserve to a tiling

`med_finish`: round the fractional tiling with one test per object, complete every uncovered object by a random pair from `Q`
(`pick`), and absorb.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open RandomTree.Colour (Law mean)
open scoped Classical

/-- Uniform law on a nonempty list. -/
def uL {S : Type} [DecidableEq S] [Fintype S] (L : Finset (S × S × S)) (h : L.Nonempty) : Law (S × S × S) where
  mass := uw L
  pos := uw_nonneg L
  total := by
    have h1 := sum_uw L (fun _ => True)
    have h2 : (L.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 h).ne'
    simpa [h2] using h1

theorem uL_mem {S : Type} [DecidableEq S] [Fintype S] {L : Finset (S × S × S)} {h : L.Nonempty} {e : S × S × S} (he : (uL L h).mass e ≠ 0) : e ∈ L :=
  Classical.byContradiction fun h1 => he (if_neg h1)

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)}

/-- Rows through one object. -/
theorem one_obj {B : ℝ} (hB : 1 ≤ B) (hm : 1 ≤ m) (hC : (Fintype.card C : ℝ) ≤ B * m) (v : Md C m) :
    ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ v ∈ tri e).card : ℝ) ≤ 2 * B * m := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hBm : (m:ℝ) ≤ B * m := le_mul_of_one_le_left (by linarith only [hm1]) hB
  rw [card_rows]
  rcases v with c₀ | y | d
  · change (∑ c, ∑ x, if (pc c₀ : Md C m) ∈ tri (rw' u x c) then (1:ℝ) else 0) ≤ _
    rw [sum_eq_single c₀ (fun c _ hc => sum_eq_zero fun x _ => if_neg fun h => hc (mem_rw_pc.1 h)) (fun h => absurd (mem_univ _) h)]
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun x _ => by split <;> norm_num).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; linarith only [hm1, hBm]
  · refine (sum_le_sum (g:=fun _ : C => (1:ℝ)) fun c _ => ?_).trans ?_
    · change (∑ x, if (lb y : Md C m) ∈ tri (rw' u x c) then (1:ℝ) else 0) ≤ 1
      rw [sum_eq_single y (fun x _ hx => if_neg fun h => hx (mem_rw_lb.1 h)) (fun h => absurd (mem_univ _) h)]
      split <;> norm_num
    · rw [sum_const, card_univ, nsmul_eq_mul, mul_one]; linarith only [hC, hBm, hm1]
  · refine (sum_le_sum (g:=fun _ : C => (2:ℝ)) fun c _ => ?_).trans ?_
    · exact (sum_le_sum fun x _ => le_of_eq (if_congr mem_rw_ln rfl rfl)).trans (two_lab (u c) d)
    · rw [sum_const, card_univ, nsmul_eq_mul]; linarith only [hC]

/-- Typed rows avoid small sets. -/
theorem med_supply {B z : ℝ} (hB : 1 ≤ B) (hm : 1 ≤ m) (hC : (Fintype.card C : ℝ) ≤ B * m) {Q : Finset (Md C m)} {θ : Bool × Bool} {κ : ℕ}
    (hr : z * (m:ℝ)^2 ≤ ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ Q ∧
      (med u).cls e.1 = entry θ 0 ∧ (med u).cls e.2.1 = entry θ 1 ∧ (med u).cls e.2.2 = entry θ 2).card : ℝ)) (hκ : 2 * B * κ < z * m) :
    Supply Q κ ((med u).Typed θ) := fun X hX => by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨A, hA⟩ : ∃ A : Finset (Md C m × Md C m × Md C m), A = univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ Q ∧
      (med u).cls e.1 = entry θ 0 ∧ (med u).cls e.2.1 = entry θ 1 ∧ (med u).cls e.2.2 = entry θ 2 := ⟨_, rfl⟩
  rw [← hA] at hr
  have hA' (e) (he : e ∈ A) := (mem_filter.1 (hA ▸ he)).2
  have hD (v : Md C m) (A') (h1 : A' ⊆ A) (h2 : ∀ e ∈ A', v ∈ tri e) : A'.card ≤ ⌊2 * B * m⌋₊ := by
    refine Nat.le_floor (le_trans (Nat.cast_le.2 (card_le_card fun e he => ?_)) (one_obj (u:=u) hB hm hC v))
    exact mem_filter.2 ⟨mem_univ _, (hA' e (h1 he)).1, h2 e he⟩
  obtain ⟨e, he, hd⟩ := avoid (f:=tri) hD X (by
    have h1 : ((X.card * ⌊2 * B * m⌋₊ : ℕ) : ℝ) < A.card := by
      rw [Nat.cast_mul]
      have h2 : (X.card : ℝ) ≤ κ := by exact_mod_cast hX
      have h3 : ((⌊2 * B * m⌋₊ : ℕ) : ℝ) ≤ 2 * B * m := Nat.floor_le (by positivity)
      calc _ ≤ (κ:ℝ) * (2 * B * m) := mul_le_mul h2 h3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = 2 * B * κ * m := by ring
        _ < z * m * m := mul_lt_mul_of_pos_right hκ hm0
        _ ≤ _ := by rw [mul_assoc, ← sq]; exact hr
    exact_mod_cast h1)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA' e he
  have h6 : (tri e).val = {e.1} + {e.2.1} + {e.2.2} := h1.val.1
  refine ⟨tri e, h2, hd, ![e.1, e.2.1, e.2.2], fun p => ?_, ?_, ?_⟩
  · fin_cases p
    · exact h3
    · exact h4
    · exact h5
  · rw [h6, Fin.sum_univ_three]; rfl
  · rw [h6]; exact h1.mem

/-- **Finishing.** -/
theorem med_finish {z B c' : ℝ} (hz : 0 < z) (hB : 1 ≤ B) (hc' : 0 < c') : ∃ q₀ γ₀ : ℝ, 0 < q₀ ∧ 0 < γ₀ ∧ ∀ (C : Type) [Fintype C] (m : ℕ)
    (u : C → Fin (m+1)) (E H R Q : Finset (Md C m)) (w : Md C m × Md C m × Md C m → ℝ) (l : ℕ) (O : ℝ), 1 ≤ m → (Fintype.card C : ℝ) ≤ B * m → 1 ≤ O →
    (∀ a : Fin (m+1), ((univ.filter fun c => u c = a).card : ℝ) ≤ O) → Disjoint R Q → Disjoint H (R ∪ Q) → H ∪ (R ∪ Q) ⊆ E →
    (∀ X ⊆ Q, (∀ j, (med u).cnt X.val j = 2*l) → H.val + (R.val + (Q \ X).val) ∈ (med u).T) →
    (∀ θ, z * (m:ℝ)^2 ≤ ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ Q ∧
      (med u).cls e.1 = entry θ 0 ∧ (med u).cls e.2.1 = entry θ 1 ∧ (med u).cls e.2.2 = entry θ 2).card : ℝ)) →
    c' * m ≤ l → 60 * B * l < z * m → Balanced ((med u).cnt E.val) →
    (∀ s ∈ E \ (H ∪ (R ∪ Q)), z * m ≤ ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧
      ∀ y ∈ tri e, y ≠ s → y ∈ Q).card : ℝ)) →
    (med u).Frac (E \ (H ∪ (R ∪ Q))) w q₀ → O * (Real.log (2 * Fintype.card (Option (Md C m)) + 1) + 1) ≤ γ₀ * m → E.val ∈ (med u).T := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (z/8) (c'/2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (by positivity)
  have hη1 : η ≤ z/8 := by rw [hη]; exact min_le_left _ _
  have hη2 : η ≤ c'/2 := by rw [hη]; exact min_le_right _ _
  obtain ⟨q₀, γ, hq, hγ, main⟩ := almost_with hη0 (K:=6*B+4) (by positivity)
  refine ⟨q₀, γ/2, hq, by positivity, fun C _ m u E H R Q w l O hm hCB hO hocc hRQ hH hE ready rows hl hl' hbal lists hfr hlog => ?_⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  let N (s v : Md C m) : Finset (Md C m × Md C m × Md C m) := univ.filter fun e => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ v ∈ tri e
  let f : Option (Md C m) → Md C m → ℝ := fun j s => j.elim 1 fun v => if s = v then 0 else ((N s v).card : ℝ)
  obtain ⟨F, hF, hFT, hFt⟩ := main (Md C m) (Option (Md C m)) (med u) (E \ (H ∪ (R ∪ Q))) w f m (2*O) hm0 (by positivity) hfr (fun j s => by
      rcases j with _ | v
      · exact ⟨zero_le_one, show (1:ℝ) ≤ 2*O by linarith only [hO]⟩
      · show 0 ≤ (if s = v then (0:ℝ) else ((N s v).card : ℝ)) ∧ (if s = v then (0:ℝ) else ((N s v).card : ℝ)) ≤ 2*O
        split
        · exact ⟨le_rfl, by positivity⟩
        · next h => exact ⟨Nat.cast_nonneg _, two_objs hO hocc h⟩)
    (fun j => by
      rcases j with _ | v
      · show ∑ _s ∈ E \ (H ∪ (R ∪ Q)), (1:ℝ) ≤ _
        rw [sum_const, nsmul_eq_mul, mul_one]
        have h1 : ((E \ (H ∪ (R ∪ Q))).card : ℝ) ≤ (Fintype.card C : ℝ) + (((m+1 : ℕ) : ℝ) + ((m+1 : ℕ) : ℝ)) := by
          have h2 := card_le_univ (E \ (H ∪ (R ∪ Q)))
          have h3 : Fintype.card (Md C m) = Fintype.card C + ((m+1) + (m+1)) := by simp [Md]
          rw [h3] at h2
          exact_mod_cast h2
        push_cast at h1
        have := mul_nonneg (show 0 ≤ B by linarith only [hB]) hm0.le
        linarith only [h1, hCB, hm1, this]
      · have h1 : ∑ s ∈ E \ (H ∪ (R ∪ Q)), f (some v) s ≤ ∑ s ∈ E \ (H ∪ (R ∪ Q)), ((N s v).card : ℝ) := sum_le_sum fun s _ => by
          show (if s = v then (0:ℝ) else ((N s v).card : ℝ)) ≤ _
          split; exact Nat.cast_nonneg _; exact le_rfl
        obtain ⟨V, hV⟩ : ∃ V : Finset (Md C m × Md C m × Md C m), V = univ.filter fun e => (med u).IsRow e.1 e.2.1 e.2.2 ∧ v ∈ tri e := ⟨_, rfl⟩
        have hVc : (V.card : ℝ) ≤ 2 * B * m := by rw [hV]; exact one_obj hB hm hCB v
        have h2 (s) : N s v = V.filter fun e => s ∈ tri e := by rw [hV]; ext e; simp only [N, mem_filter]; tauto
        have h3 : ∑ s ∈ E \ (H ∪ (R ∪ Q)), (N s v).card = ∑ e ∈ V, ((E \ (H ∪ (R ∪ Q))).filter fun s => s ∈ tri e).card := by
          simp only [h2]
          exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=E \ (H ∪ (R ∪ Q))) (t:=V) fun s e => s ∈ tri e
        have h4 : ∑ e ∈ V, ((E \ (H ∪ (R ∪ Q))).filter fun s => s ∈ tri e).card ≤ V.card * 3 :=
          sum_le_card_nsmul _ _ 3 fun e _ => (card_le_card fun s hs => (mem_filter.1 hs).2).trans card_le_three
        have h5 : ((∑ s ∈ E \ (H ∪ (R ∪ Q)), (N s v).card : ℕ) : ℝ) ≤ V.card * 3 := by rw [h3]; exact_mod_cast h4
        rw [Nat.cast_sum] at h5
        linarith only [h1, h5, hVc, hm0])
    (by linarith only [hlog])
  obtain ⟨W, hW⟩ : ∃ W, W = (E \ (H ∪ (R ∪ Q))) \ F := ⟨_, rfl⟩
  rw [← hW] at hFt
  have hWE (s) (hs : s ∈ W) : s ∈ E \ (H ∪ (R ∪ Q)) := by rw [hW] at hs; exact (mem_sdiff.1 hs).1
  let L (s : Md C m) : Finset (Md C m × Md C m × Md C m) := univ.filter fun e => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ ∀ y ∈ tri e, y ≠ s → y ∈ Q
  have hL (s) (hs : s ∈ W) : z * m ≤ ((L s).card : ℝ) := lists s (hWE s hs)
  have hLp (s : {s // s ∈ W}) : (L s.1).Nonempty := card_pos.1 (Nat.cast_pos.1 ((by positivity : 0 < z * m).trans_le (hL s.1 s.2)))
  obtain ⟨g, hg, hgd⟩ := pick (I:={s // s ∈ W}) (fun s => uL (L s.1) (hLp s)) (fun s e => (tri e).erase s.1) (r:=2) (δ:=η/z)
    (fun s e he => by
      have h1 := (mem_filter.1 (uL_mem he)).2
      have h2 : (tri e).card = 3 := h1.1.val.2
      rw [card_erase_of_mem h1.2.1, h2]; norm_num)
    (fun v => by
      have h1 (s : {s // s ∈ W}) : use (fun s : {s // s ∈ W} => uL (L s.1) (hLp s)) (fun s e => (tri e).erase s.1) s v ≤ f (some v) s.1 / (z * m) := by
        have h2 : use (fun s : {s // s ∈ W} => uL (L s.1) (hLp s)) (fun s e => (tri e).erase s.1) s v =
            (((L s.1).filter fun e => v ∈ (tri e).erase s.1).card : ℝ) / (L s.1).card := by
          rw [← sum_uw]
          exact sum_congr rfl fun e _ => by
            dsimp only
            by_cases h : v ∈ (tri e).erase s.1
            · rw [if_pos h, if_pos h]; exact mul_one _
            · rw [if_neg h, if_neg h]; exact mul_zero _
        rw [h2]
        by_cases h3 : s.1 = v
        · have h4 : (L s.1).filter (fun e => v ∈ (tri e).erase s.1) = ∅ := filter_eq_empty_iff.2 fun e _ h => ne_of_mem_erase h h3.symm
          rw [h4, card_empty, Nat.cast_zero, zero_div]
          have : 0 ≤ f (some v) s.1 := by show 0 ≤ (if s.1 = v then (0:ℝ) else _); rw [if_pos h3]
          positivity
        · have h4 : f (some v) s.1 = ((N s.1 v).card : ℝ) := if_neg h3
          rw [h4]
          refine div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (card_le_card fun e he => ?_)) (by positivity) (hL s.1 s.2)
          obtain ⟨h5, h6⟩ := mem_filter.1 he
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h5).2.1, (mem_filter.1 h5).2.2.1, mem_of_mem_erase h6⟩
      refine (sum_le_sum fun s _ => h1 s).trans ?_
      rw [sum_coe_sort W fun s => f (some v) s / (z * m), ← sum_div, div_le_div_iff₀ (by positivity) hz]
      have := mul_le_mul_of_nonneg_right (hFt (some v)) hz.le
      linarith only [this])
    (by rw [mul_div_assoc', div_le_iff₀ hz]; linarith only [hη1]) (by positivity)
  have hgL (s) := (mem_filter.1 (uL_mem (hg s))).2
  let x : Md C m → Finset (Md C m) := fun s => if h : s ∈ W then (tri (g ⟨s, h⟩)).erase s else ∅
  have hx (s) (h : s ∈ W) : x s = (tri (g ⟨s, h⟩)).erase s := dif_pos h
  have hWc : 2 * W.card ≤ l := by
    have h1 : ∑ _s ∈ W, (1:ℝ) ≤ η * m := hFt none
    rw [sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_right hη2 hm0.le
    have h3 : (2:ℝ) * W.card ≤ l := by linarith only [h1, h2, hl]
    exact_mod_cast h3
  refine finish_pairs (κ:=30*l) (l:=l) (F:=F) (x:=x) hRQ hH hE ready (fun θ => med_supply hB hm hCB (rows θ) (by push_cast; linarith only [hl'])) le_rfl hbal hF hFT
    (by rw [← hW]; exact hWc) (fun s hs => ?_) fun s hs s' hs' hne => ?_
  · rw [← hW] at hs
    obtain ⟨h1, h2, h3⟩ := hgL ⟨s, hs⟩
    rw [hx s hs]
    refine ⟨fun y hy => h3 y (mem_of_mem_erase hy) (ne_of_mem_erase hy), ?_, ?_⟩
    · have h4 : (tri (g ⟨s, hs⟩)).card = 3 := h1.val.2
      rw [card_erase_of_mem h2, h4]
    · have h4 : (tri (g ⟨s, hs⟩)).val = {(g ⟨s, hs⟩).1} + {(g ⟨s, hs⟩).2.1} + {(g ⟨s, hs⟩).2.2} := h1.val.1
      rw [erase_val, Multiset.singleton_add, Multiset.cons_erase (show s ∈ (tri (g ⟨s, hs⟩)).val from h2), h4]
      exact h1.mem
  · rw [← hW] at hs hs'
    rw [hx s hs, hx s' hs']
    exact hgd ⟨s, hs⟩ ⟨s', hs'⟩ fun h => hne (congrArg Subtype.val h)

end LargeTrees.Rows
