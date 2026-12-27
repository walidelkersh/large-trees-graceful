import LargeTrees.Place.Rounds

/-!
# Epochs of the start

Half epoch `h` has scale `ro h = 128 * 2^(h/2)` and covers the depths `[512 ro, 768 ro)` (`h` even, sites at the low end) or `[768 ro, 1024 ro)` (`h` odd,
sites at the high end). `start_sites`: sites for all depths below `2^16 * 2^E`. `share`: the depths of a half epoch are shared among its sites, with labels
of the leaves increasing.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune Function
open scoped Classical

/-- Scale of a half epoch. -/
def ro (h : ℕ) : ℕ := 128 * 2^(h/2)
/-- Bound for the number of generators, when every pile has at least `2^16 * s` leaves. -/
def gmx (s h : ℕ) : ℕ := 3 + ∑ i ∈ range h, (2 + ro i / (80*s))

theorem ro_pos (h : ℕ) : 128 ≤ ro h := Nat.le_mul_of_pos_right _ (by positivity)
theorem ro_succ2 (h : ℕ) : ro (h+2) = 2 * ro h := by
  rw [ro, ro, show (h+2)/2 = h/2 + 1 by omega, pow_succ]; ring

theorem ro_sum (h : ℕ) : ∑ i ∈ range (h+1), ro i ≤ 4 * ro h - 64 ∧ ∑ i ∈ range (h+2), ro i ≤ 4 * ro (h+1) - 64 := by
  induction h with
  | zero => decide
  | succ h ih =>
    refine ⟨ih.2, ?_⟩
    rw [sum_range_succ, sum_range_succ]
    have h1 := ih.1
    have h2 := ro_succ2 h
    have h3 := ro_pos h
    have h4 : ro (h+1) ≤ ro (h+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
    show _ + ro (h+1) + ro (h+2) ≤ 4 * ro (h+2) - 64
    omega

theorem lin_ro (h : ℕ) : 20*h + 43 ≤ 64 * 2^(h/2) ∧ 20*(h+1) + 43 ≤ 64 * 2^((h+1)/2) := by
  induction h using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more h ih _ =>
    have h1 : 2^((h+2)/2) = 2 * 2^(h/2) := by rw [show (h+2)/2 = h/2 + 1 by omega, pow_succ]; ring
    have h2 : 2^((h+2+1)/2) = 2 * 2^((h+1)/2) := by rw [show (h+2+1)/2 = (h+1)/2 + 1 by omega, pow_succ]; ring
    have h3 : 1 ≤ 2^(h/2) := Nat.one_le_two_pow
    have h4 : 1 ≤ 2^((h+1)/2) := Nat.one_le_two_pow
    rw [h1, h2]
    omega

/-- The windows are large enough. -/
theorem gmx_le {s : ℕ} (hs : 1 ≤ s) (h : ℕ) : 10 * gmx s (h+1) + 1 ≤ ro h := by
  have h1 : gmx s (h+1) ≤ 3 + (2*(h+1) + (∑ i ∈ range (h+1), ro i) / 80) := by
    rw [gmx, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_comm (h+1) 2]
    have h2 : ∑ i ∈ range (h+1), ro i / (80*s) ≤ (∑ i ∈ range (h+1), ro i) / 80 := by
      rw [Nat.le_div_iff_mul_le (by norm_num), sum_mul]
      exact sum_le_sum fun i _ => (Nat.mul_le_mul_right _ (Nat.div_le_div_left (by omega) (by norm_num))).trans (Nat.div_mul_le_self _ 80)
    omega
  have h2 := (ro_sum h).1
  have h3 := (lin_ro h).1
  have h4 : ro h = 2 * (64 * 2^(h/2)) := by rw [ro]; ring
  omega

theorem gmx_mono {s h h' : ℕ} (hh : h ≤ h') : gmx s h ≤ gmx s h' :=
  Nat.add_le_add_left (sum_le_sum_of_subset (range_subset.2 hh)) _

/-- The half epochs exhaust the depths. -/
theorem ro_cover (E : ℕ) : 65536 + ∑ h ∈ range (2*E), 256 * ro h = 65536 * 2^E := by
  induction E with
  | zero => rfl
  | succ E ih =>
    rw [show 2*(E+1) = 2*E + 1 + 1 by ring, sum_range_succ, sum_range_succ, ro, ro, show 2*E/2 = E by omega, show (2*E+1)/2 = E by omega, pow_succ]
    omega

/-- First depth of a half epoch. -/
def tb (h : ℕ) : ℕ := if h % 2 = 0 then 512 * ro h else 768 * ro h

theorem depth_epoch {E t : ℕ} (h0 : 65536 ≤ t) (h1 : t < 65536 * 2^E) : ∃ h < 2*E, tb h ≤ t ∧ t < tb h + 256 * ro h := by
  induction E with
  | zero => rw [pow_zero] at h1; omega
  | succ E ih =>
    by_cases h2 : t < 65536 * 2^E
    · obtain ⟨h, hh, h3⟩ := ih h2; exact ⟨h, by omega, h3⟩
    · have e0 : ro (2*E) = 128 * 2^E := by rw [ro, show 2*E/2 = E by omega]
      have e1 : ro (2*E+1) = 128 * 2^E := by rw [ro, show (2*E+1)/2 = E by omega]
      rw [pow_succ] at h1
      by_cases h3 : t < 768 * (128 * 2^E)
      · refine ⟨2*E, by omega, ?_⟩
        rw [tb, if_pos (by omega), e0]; omega
      · refine ⟨2*E+1, by omega, ?_⟩
        rw [tb, if_neg (by omega), e1]; omega

variable {m : ℕ}

/-- Label window of a half epoch: depth in `[9 ro, 10 ro)` at the low end, `[13 ro, 14 ro)` at the high end. -/
def Ow (m h : ℕ) : Finset (Fin (m+1)) := univ.filter fun x => if h % 2 = 0 then 9 * ro h ≤ x.val ∧ x.val < 10 * ro h else 13 * ro h ≤ m - x.val ∧ m - x.val < 14 * ro h

theorem Ow_card {h : ℕ} (hm : 14 * ro h ≤ m) : ro h ≤ (Ow m h).card := by
  have h0 := ro_pos h
  refine (card_range (ro h)).ge.trans ?_
  by_cases hh : h % 2 = 0
  · refine card_le_card_of_injOn (fun i => if hi : 9 * ro h + i < m+1 then (⟨9 * ro h + i, hi⟩ : Fin (m+1)) else 0) (fun i hi => ?_) fun i hi j hj hij => ?_
    · have hi := mem_range.1 (mem_coe.1 hi)
      dsimp only
      rw [dif_pos (by omega)]
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [if_pos hh]; dsimp only; omega
    · have hi := mem_range.1 (mem_coe.1 hi)
      have hj := mem_range.1 (mem_coe.1 hj)
      dsimp only at hij
      rw [dif_pos (by omega), dif_pos (by omega)] at hij
      have := congrArg Fin.val hij
      dsimp only at this
      omega
  · refine card_le_card_of_injOn (fun i => if hi : m - (13 * ro h + i) < m+1 then (⟨m - (13 * ro h + i), hi⟩ : Fin (m+1)) else 0) (fun i hi => ?_) fun i hi j hj hij => ?_
    · have hi := mem_range.1 (mem_coe.1 hi)
      dsimp only
      rw [dif_pos (by omega)]
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [if_neg hh]; dsimp only; omega
    · have hi := mem_range.1 (mem_coe.1 hi)
      have hj := mem_range.1 (mem_coe.1 hj)
      dsimp only at hij
      rw [dif_pos (by omega), dif_pos (by omega)] at hij
      have := congrArg Fin.val hij
      dsimp only at this
      omega

variable {G : SimpleGraph (Fin (m+1))} {A : Finset (Fin (m+1))} {π : Fin (m+1) → ℕ} {Md : Fin (m+1) → Finset (Fin (m+1))}

/-- Two steps away from a vertex. -/
theorem two_steps (ht : G.IsTree) {u v : Fin (m+1)} (huv : u ≠ v) (na : ¬ G.Adj u v) : ∃ w x, G.Adj u w ∧ G.Adj w x ∧ u ≠ x ∧ (x = v ∨ 2 ≤ G.degree x) := by
  obtain ⟨p, hp⟩ := (ht.isConnected.preconnected u v).exists_isPath
  cases p with
  | nil => exact absurd rfl huv
  | cons h q =>
    cases q with
    | nil => exact absurd h na
    | cons h' r =>
      rename_i w x
      obtain ⟨h0, h1⟩ := (Walk.cons_isPath_iff _ _).1 hp
      refine ⟨w, x, h, h', fun hx => h1 ?_, ?_⟩
      · rw [Walk.support_cons, List.mem_cons]
        exact .inr (hx ▸ Walk.start_mem_support r)
      · cases r with
        | nil => exact .inl rfl
        | cons h'' r' =>
          rename_i y
          right
          have h2 : w ≠ y := fun hy => ((Walk.cons_isPath_iff _ _).1 h0).2 (by
            rw [Walk.support_cons, List.mem_cons]
            exact .inr (hy ▸ Walk.start_mem_support r'))
          rw [← card_neighborFinset_eq_degree, ← card_pair h2]
          refine card_le_card fun z hz => (mem_neighborFinset _ _ _).2 ?_
          rcases mem_insert.1 hz with rfl | hz
          · exact h'.symm
          · rw [mem_singleton.1 hz]; exact h''

/-- The first path `u, w, x` and the site `v` at the other end. -/
structure Pth (G : SimpleGraph (Fin (m+1))) (A : Finset (Fin (m+1))) (u w x v : Fin (m+1)) : Prop where
  hu : u ∈ A
  hv : v ∈ A
  uw : G.Adj u w
  wx : G.Adj w x
  hux : u ≠ x
  hvu : v ≠ u
  hvw : v ≠ w
  hvx : v ≠ x
  nu : ¬ G.Adj v u
  hxA : x ∈ A ∨ 2 ≤ G.degree x

/-- The first path. -/
theorem first_path (ht : G.IsTree) {col : Fin (m+1) → Bool} (hcol : ∀ a b, G.Adj a b → col a ≠ col b) (hAc : ∀ a ∈ A, ∀ b ∈ A, col a = col b) (hA3 : 3 ≤ A.card) :
    ∃ u w x v, Pth G A u w x v := by
  obtain ⟨u, hu, v', hv', huv'⟩ := one_lt_card.1 (by omega : 1 < A.card)
  obtain ⟨w, x, uw, wx, hux, hx⟩ := two_steps ht huv' fun h => hcol _ _ h (hAc u hu v' hv')
  obtain ⟨v, hv⟩ : ((A.erase u).erase x).Nonempty := by
    rw [← card_pos]
    have h1 := pred_card_le_card_erase (s:=A.erase u) (a:=x)
    rw [card_erase_of_mem hu] at h1
    omega
  obtain ⟨hvx, hv⟩ := mem_erase.1 hv
  obtain ⟨hvu, hv⟩ := mem_erase.1 hv
  have cuw := hcol _ _ uw
  have cuv := hAc u hu v hv
  exact ⟨u, w, x, v, hu, hv, uw, wx, hux, hvu, fun h => cuw (h ▸ cuv), hvx, fun h => hcol _ _ h cuv.symm, hx.imp (fun h => by rw [h]; exact hv') id⟩

/-- **Sites of the start.** -/
theorem start_sites (ht : G.IsTree) {Pm E e s : ℕ} (hs : 1 ≤ s)
    (hπ : ∀ v ∈ A, 65536 * s ≤ π v ∧ π v ≤ Pm) {u w x v : Fin (m+1)} (hP : Pth G A u w x v)
    (he : 1 ≤ e) (he2 : e ≤ 2) (hm : 65536 * 2^E ≤ m) (hMd : ∀ v, 2 ≤ G.degree v → 10 * (gmx s (2*E) + 1) + 1 ≤ (Md v).card)
    (hA : 2 * (3*Pm + (65536 * 2^E + 2*E * Pm)) < ∑ v ∈ A, π v) :
    ∃ X f, ∃ B : ℕ → Finset (Fin (m+1)), Sealed G X ∧ Valid G X f ∧ X.card ≤ 2 * gmx s (2*E) ∧ ∑ v ∈ A ∩ X, π v ≤ 2 * (3*Pm + (65536 * 2^E + 2*E * Pm)) ∧
      u ∈ X ∧ v ∈ X ∧ w ∈ X ∧ x ∈ X ∧ (f u).val = 0 ∧ (f w).val = m ∧ (f x).val = e ∧ (f v).val = m - e ∧
      (∀ h < 2*E, B h ⊆ A ∩ X ∧ 256 * ro h ≤ ∑ v ∈ B h, π v ∧ (∀ v ∈ B h, f v ∈ Ow m h) ∧ u ∉ B h ∧ w ∉ B h ∧ x ∉ B h ∧ v ∉ B h) ∧ (∀ h < 2*E, ∀ h' < 2*E, h ≠ h' → Disjoint (B h) (B h')) ∧
      ∀ y ∈ X, y ≠ u → y ≠ w → y ≠ x → y ≠ v → (∀ h < 2*E, y ∉ B h) → f y ∈ Md y := by
  have hE : 1 ≤ 2^E := Nat.one_le_two_pow
  have hro {h} (hh : h < 2*E) : 2 * ro h ≤ 128 * 2^E := by
    have h1 : 2^(h/2) * 2 ≤ 2^E := by rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega)
    rw [ro]; omega
  have hsum : 3*Pm + ∑ h ∈ range (2*E), (256 * ro h + Pm) ≤ 3*Pm + (65536 * 2^E + 2*E * Pm) := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← ro_cover E]
    omega
  obtain ⟨hu, hv, uw, wx, hux, hvu, hvw, hvx, nu, -⟩ := hP
  have hg3 (h) : 3 ≤ gmx s h := Nat.le_add_right _ _
  obtain ⟨X₀, f₀, b1, b2, b3, b4, b5, b6, b7⟩ := init_state (G:=G) (A:=A) (π:=π) (Md:=Md) ht (fun v hv => (hπ v hv).2) he (by omega) uw wx hux hvu hvw hvx
    nu fun v hv => le_trans (by have := hg3 (2*E); omega) (hMd v hv)
  obtain ⟨X, f, g, S, P, B, a1, a2, a3, a4, a5, a6, a7, a8⟩ := rounds (G:=G) (Md:=Md) ht (show 1 ≤ 65536 * s by omega) hπ b1 (2*E) (N:=fun h => 256 * ro h) (gm:=gmx s) (O:=Ow m) le_rfl (fun h _ => by
      have h1 : gmx s (h+1) - gmx s h = 2 + ro h / (80*s) := by rw [gmx, gmx, sum_range_succ, ← add_assoc, Nat.add_sub_cancel_left]
      rw [h1]
      have h2 := Nat.lt_mul_div_succ (ro h) (show 0 < 80*s by omega)
      have h3 : 80*s*(ro h / (80*s) + 1) = 80 * (s * (ro h / (80*s) + 1)) := by ring
      have h4 : 65536*s*(2 + ro h / (80*s)) = 65536 * (s * (ro h / (80*s) + 1)) + 65536*s := by ring
      dsimp only
      rw [h4]; rw [h3] at h2
      omega) (fun h hh => (gmx_le hs h).trans (Ow_card (by have := hro hh; omega))) (fun h hh v hv => le_trans (by have := gmx_mono (s:=s) hh; omega) (hMd v hv)) (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hsum) hA)
  have mu : u ∈ X₀ := b2 (by simp)
  have mw : w ∈ X₀ := b2 (by simp)
  have mx : x ∈ X₀ := b2 (by simp)
  have mv : v ∈ X₀ := b2 (by simp)
  have hoff {h : ℕ} (hh : h < 2*E) {y} (hy : y ∈ X₀) : y ∉ B h := fun h1 => disjoint_left.1 (a6 h hh).2.2.2 h1 hy
  refine ⟨X, f, B, a1.sealed, a1.valid, ?_, (Nat.le_of_add_right_le a1.mass).trans (Nat.mul_le_mul_left _ (a3.trans hsum)), a4 mu, a4 mv, a4 mw, a4 mx,
    by rw [a5 u mu, b3], by rw [a5 w mw, b4], by rw [a5 x mx, b5], by rw [a5 v mv, b6],
    fun h hh => ⟨(a6 h hh).1, (a6 h hh).2.1, (a6 h hh).2.2.1, hoff hh mu, hoff hh mw, hoff hh mx, hoff hh mv⟩, a7, fun y hy y1 y2 y3 y4 y5 => ?_⟩
  · have h1 := gen_card ht a1.edges
    omega
  · by_cases hy0 : y ∈ X₀
    · rw [a5 y hy0]; exact b7 y hy0 y1 y2 y3 y4
    · exact a8 y hy hy0 y5
/-! ### Sharing -/

/-- The largest elements of a set. -/
theorem top_part (T : Finset ℕ) {n : ℕ} (hn : n ≤ T.card) : ∃ T₂ ⊆ T, T₂.card = n ∧ ∀ x ∈ T, x ∉ T₂ → ∀ y ∈ T₂, x < y := by
  induction n with
  | zero => exact ⟨∅, empty_subset _, card_empty, fun _ _ _ y hy => absurd hy (not_mem_empty y)⟩
  | succ n ih =>
    obtain ⟨T₂, h1, h2, h3⟩ := ih (by omega)
    have h4 : (T \ T₂).Nonempty := by rw [← card_pos, card_sdiff h1]; omega
    have h5 := max'_mem _ h4
    obtain ⟨h6, h7⟩ := mem_sdiff.1 h5
    refine ⟨insert ((T \ T₂).max' h4) T₂, insert_subset h6 h1, by rw [card_insert_of_not_mem h7, h2], fun x hx hx' y hy => ?_⟩
    rw [mem_insert, not_or] at hx'
    rcases mem_insert.1 hy with rfl | hy
    · exact lt_of_le_of_ne (le_max' _ _ (mem_sdiff.2 ⟨hx, hx'.2⟩)) hx'.1
    · exact h3 x hx hx'.2 y hy

/-- Depths are shared among sites, larger depths to sites with smaller labels. -/
theorem share {V : Type} [Nonempty V] (B : Finset V) (a π : V → ℕ) : ∀ T : Finset ℕ, T.card ≤ ∑ v ∈ B, π v →
    ∃ s : ℕ → V, (∀ t ∈ T, s t ∈ B) ∧ (∀ t ∈ T, ∀ t' ∈ T, t < t' → a (s t') ≤ a (s t)) ∧ ∀ v ∈ B, (T.filter fun t => s t = v).card ≤ π v := by
  induction B using Finset.strongInduction with
  | _ B ih =>
    intro T hT
    rcases B.eq_empty_or_nonempty with rfl | hB
    · rw [sum_empty, Nat.le_zero, card_eq_zero] at hT
      subst hT
      exact ⟨fun _ => Classical.arbitrary V, fun t ht => absurd ht (not_mem_empty t), fun t ht => absurd ht (not_mem_empty t), fun v hv => absurd hv (not_mem_empty v)⟩

    obtain ⟨v, hv, hmin⟩ := exists_min_image B a hB
    obtain ⟨T₂, h1, h2, h3⟩ := top_part T (n:=min (π v) T.card) (min_le_right _ _)
    have h4 : (T \ T₂).card ≤ ∑ u ∈ B.erase v, π u := by
      rw [card_sdiff h1, h2]
      have := add_sum_erase B π hv
      omega
    obtain ⟨s, s1, s2, s3⟩ := ih (B.erase v) (erase_ssubset hv) (T \ T₂) h4
    refine ⟨fun t => if t ∈ T₂ then v else s t, fun t ht => ?_, fun t ht t' ht' htt => ?_, fun u hu => ?_⟩
    · dsimp only; split
      · exact hv
      · next h => exact mem_of_mem_erase (s1 t (mem_sdiff.2 ⟨ht, h⟩))
    · dsimp only
      by_cases h5 : t' ∈ T₂
      · rw [if_pos h5]; split
        · exact le_rfl
        · next h => exact hmin _ (mem_of_mem_erase (s1 t (mem_sdiff.2 ⟨ht, h⟩)))
      · rw [if_neg h5, if_neg fun h6 => absurd (h3 t' ht' h5 t h6) (by omega)]
        exact s2 t (mem_sdiff.2 ⟨ht, fun h6 => absurd (h3 t' ht' h5 t h6) (by omega)⟩) t' (mem_sdiff.2 ⟨ht', h5⟩) htt
    · by_cases huv : u = v
      · subst huv
        refine (card_le_card fun t ht => ?_).trans (h2.le.trans (min_le_left _ _))
        obtain ⟨h5, h6⟩ := mem_filter.1 ht
        dsimp only at h6
        refine Classical.byContradiction fun h7 => ?_
        rw [if_neg h7] at h6
        exact (mem_erase.1 (s1 t (mem_sdiff.2 ⟨h5, h7⟩))).1 h6
      · refine (card_le_card fun t ht => ?_).trans (s3 u (mem_erase.2 ⟨huv, hu⟩))
        obtain ⟨h5, h6⟩ := mem_filter.1 ht
        dsimp only at h6
        by_cases h7 : t ∈ T₂
        · rw [if_pos h7] at h6; exact absurd h6.symm huv
        · rw [if_neg h7] at h6; exact mem_filter.2 ⟨mem_sdiff.2 ⟨h5, h7⟩, h6⟩

end LargeTrees.Place
