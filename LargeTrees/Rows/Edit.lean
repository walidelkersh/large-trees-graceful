import LargeTrees.Rows.Deficit
import LargeTrees.Rows.Draw
import LargeTrees.Rows.Tile
import LargeTrees.Rows.Weight

/-!
# Rows: typical draws survive edits

`Good`: the counts and loads a typical colouring `G` has. `Edits`: number sets `X` close to `G` at
every depth. `Good.near`: after any further small deletion there are near-perfect row weights.
Equal part sizes make the total deficit follow from the deficits at lengths.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Rounding
open scoped Classical

variable {m J : ℕ} {q τ Z ρ g ξ c ε : ℝ} {pd : ℕ → ℝ} {X : Fin 3 → Finset ℕ}
  {G W : Finset (Nm m)}

/-- Load at `s` over rows whose other two objects are in `G`. -/
def T (w : Nm m × Nm m × Nm m → ℝ) (s : Nm m) (G : Finset (Nm m)) : ℝ :=
  val (fun e : Nm m × Nm m × Nm m => (tri e).erase s) (fun e => if s ∈ tri e ∧ nc e then w e else 0) G

theorem load_test {w : Nm m × Nm m × Nm m → ℝ} (hw : ∀ e, 0 ≤ w e) {s : Nm m}
    {G O V : Finset (Nm m)} (hs : s ∈ O) (hV : ∀ v, v ∉ V → (v ∈ O ↔ v ∈ G)) :
    |load tri (fun e => if tri e ⊆ O then w e else 0) s - T w s G| ≤
      ∑ e, if s ∈ tri e ∧ (¬ nc e ∨ ∃ v ∈ V, v ≠ s ∧ v ∈ tri e) then w e else 0 := by
  unfold T val load
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  have h0 := hw e
  show |(if tri e ⊆ O then w e else 0) * inc tri s e -
    (if (tri e).erase s ⊆ G then (if s ∈ tri e ∧ nc e then w e else 0) else 0)| ≤ _
  by_cases h1 : s ∈ tri e
  · have hi : inc tri s e = 1 := if_pos h1
    rw [hi, mul_one]
    by_cases h2 : ¬ nc e ∨ ∃ v ∈ V, v ≠ s ∧ v ∈ tri e
    · rw [if_pos (show s ∈ tri e ∧ (¬ nc e ∨ ∃ v ∈ V, v ≠ s ∧ v ∈ tri e) from ⟨h1, h2⟩)]
      have a1 : 0 ≤ (if tri e ⊆ O then w e else 0) ∧ (if tri e ⊆ O then w e else 0) ≤ w e := by
        split; exacts [⟨h0, le_rfl⟩, ⟨le_rfl, h0⟩]
      have a2 : 0 ≤ (if (tri e).erase s ⊆ G then (if s ∈ tri e ∧ nc e then w e else 0) else 0) ∧
          (if (tri e).erase s ⊆ G then (if s ∈ tri e ∧ nc e then w e else 0) else 0) ≤ w e := by
        split
        · split; exacts [⟨h0, le_rfl⟩, ⟨le_rfl, h0⟩]
        · exact ⟨le_rfl, h0⟩
      exact abs_le.2 ⟨by linarith only [a1.1, a2.2], by linarith only [a1.2, a2.1]⟩
    · rw [if_neg (show ¬ (s ∈ tri e ∧ (¬ nc e ∨ ∃ v ∈ V, v ≠ s ∧ v ∈ tri e)) from fun h => h2 h.2)]
      push_neg at h2
      have h3 : tri e ⊆ O ↔ (tri e).erase s ⊆ G := by
        constructor
        · intro h v hv
          obtain ⟨v1, v2⟩ := mem_erase.1 hv
          exact (hV v fun h3 => h2.2 v h3 v1 v2).1 (h v2)
        · intro h v hv
          by_cases hvs : v = s
          · rw [hvs]; exact hs
          · exact (hV v fun h3 => h2.2 v h3 hvs hv).2 (h (mem_erase.2 ⟨hvs, hv⟩))
      rw [if_pos (show s ∈ tri e ∧ nc e from ⟨h1, h2.1⟩)]
      by_cases h5 : tri e ⊆ O
      · rw [if_pos h5, if_pos (h3.1 h5), sub_self, abs_zero]
      · rw [if_neg h5, if_neg (show ¬ (tri e).erase s ⊆ G from fun h => h5 (h3.2 h)), sub_self,
          abs_zero]
  · have hi : inc tri s e = 0 := if_neg h1
    rw [hi, mul_zero, if_neg (show ¬ (s ∈ tri e ∧ nc e) from fun h => h1 h.1), ite_self, sub_self,
      abs_zero, if_neg (show ¬ (s ∈ tri e ∧ (¬ nc e ∨ ∃ v ∈ V, v ≠ s ∧ v ∈ tri e)) from
        fun h => h1 h.1)]
/-- What a typical colouring satisfies. -/
structure Good (m J : ℕ) (q τ Z : ℝ) (pd : ℕ → ℝ) (c ε : ℝ) (G : Finset (Nm m)) : Prop where
  up : ∀ s, T (wt m J q τ Z pd) s G ≤ 1 - 2*τ^2
  lo : ∀ d, 1 ≤ d → d + J ≤ m → 1 - ε ≤ T (wt m J q τ Z pd) (ob 2 d) G
  one : ∀ i, i ≠ 2 → ∀ x, 1 ≤ x → x ≤ m → ∀ b, c*m ≤ ((((range (m+1)).filter fun y =>
    par y = b ∧ 1 ≤ gap x y ∧ 10*gap x y ≤ 9*m).filter fun y =>
      ({ob (oth i) y, ob 2 (gap x y)} : Finset (Nm m)) ⊆ G).card : ℝ)
  two : ∀ i, i ≠ 2 → ∀ s t, 1 ≤ s → s ≤ m → 1 ≤ t → t ≤ m → s ≠ t → s % 2 = t % 2 →
    c*m ≤ ((((range (m+1)).filter fun u => u % 2 = s % 2).filter fun u =>
      (swL m i s t u).toFinset ⊆ G).card : ℝ)
  three : ∀ s t, 1 ≤ s → 1 ≤ t → 10*s ≤ 9*m → 10*t ≤ 9*m → s ≠ t →
    c*m ≤ ((((range (m+1)).filter fun a => a + s ≤ m ∧ a + t ≤ m).filter fun a =>
      ({ob 0 a, ob 1 (a+s), ob 1 (a+t)} : Finset (Nm m)) ⊆ G).card : ℝ)
  far : ∀ d, 1 ≤ d → d + J ≤ m → c*(m-d : ℕ) ≤ ((((range (m+1)).filter fun a =>
    m - d ≤ 3*a ∧ 3*a ≤ 2*(m-d)).filter fun a =>
      ({ob 0 a, ob 1 (a+d)} : Finset (Nm m)) ⊆ G).card : ℝ)

/-- Edited number sets. -/
structure Edits (m J : ℕ) (ρ : ℝ) (X : Fin 3 → Finset ℕ) (G : Finset (Nm m)) : Prop where
  lab : ∀ i, i ≠ 2 → ∀ x ∈ X i, 1 ≤ x ∧ x ≤ m
  len : ∀ d ∈ X 2, 1 ≤ d ∧ d + J ≤ m
  size : ∀ i, (X i).card = (X 0).card
  even : (∑ i, ∑ x ∈ X i, x) % 2 = 0
  few : ∀ k, J ≤ k → k ≤ m →
    (((symmDiff (objs m X) G).filter fun v => dp v ≤ k).card : ℝ) ≤ ρ*k

/-- The ordinary objects: all labels, and lengths at most `0.9 m`. -/
def ord (m : ℕ) (X : Fin 3 → Finset ℕ) (i : Fin 3) : Finset ℕ :=
  if i = 2 then (X 2).filter fun d => 10*d ≤ 9*m else X i

theorem ord_two : ord m X 2 = (X 2).filter fun d => 10*d ≤ 9*m := if_pos rfl

theorem ord_ne {i : Fin 3} (hi : i ≠ 2) : ord m X i = X i := if_neg hi

theorem ord_sub (i : Fin 3) : ord m X i ⊆ X i := by
  by_cases hi : i = 2
  · subst hi; rw [ord_two]; exact filter_subset _ _
  · rw [ord_ne hi]

theorem Edits.le (hE : Edits m J ρ X G) (i : Fin 3) (x : ℕ) (hx : x ∈ X i) : 1 ≤ x ∧ x ≤ m := by
  by_cases hi : i = 2
  · subst hi; have := hE.len x hx; omega
  · exact hE.lab i hi x hx

/-- Counts lose little under edits and deletions. -/
theorem Edits.keep (hE : Edits m J ρ X G) (W : Finset (Nm m)) {A : Finset ℕ}
    {S : ℕ → Finset (Nm m)} {D : ℕ}
    (hD : ∀ v, ∀ A' ⊆ A, (∀ a ∈ A', v ∈ S a) → A'.card ≤ D) {k : ℕ} (hJ : J ≤ k) (hk : k ≤ m)
    (hdp : ∀ a ∈ A, ∀ v ∈ S a, dp v ≤ k) :
    ((A.filter fun a => S a ⊆ G).card : ℝ) - (ρ*k + W.card)*D ≤
      ((A.filter fun a => S a ⊆ objs m X \ W).card : ℝ) := by
  set V := ((symmDiff (objs m X) G).filter fun v => dp v ≤ k) ∪ W with hV
  have h1 := survivors (A:=A.filter fun a => S a ⊆ G) (f:=S) (D:=D)
    (fun v A' hA' => hD v A' (hA'.trans (filter_subset _ _))) V
  have h2 : (V.card : ℝ) ≤ ρ*k + W.card := by
    have h3 : (V.card : ℝ) ≤ ((symmDiff (objs m X) G).filter fun v => dp v ≤ k).card + W.card := by
      exact_mod_cast card_union_le _ _
    linarith only [h3, hE.few k hJ hk]
  have h3 : (A.filter fun a => S a ⊆ G).filter (fun a => Disjoint V (S a)) ⊆
      A.filter fun a => S a ⊆ objs m X \ W := fun a ha => by
    obtain ⟨h4, h5⟩ := mem_filter.1 ha
    obtain ⟨h6, h7⟩ := mem_filter.1 h4
    refine mem_filter.2 ⟨h6, fun v hv => ?_⟩
    have h8 : v ∉ V := fun h => disjoint_left.1 h5 h hv
    rw [hV, mem_union, not_or, mem_filter, not_and] at h8
    refine mem_sdiff.2 ⟨Classical.byContradiction fun h9 => h8.1 ?_ (hdp a h6 v hv), h8.2⟩
    exact mem_symmDiff.2 (Or.inr ⟨h7 hv, h9⟩)
  have h4 : (_ : ℝ) ≤ _ := Nat.cast_le.2 (card_le_card h3)
  have h5 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) D)
  linarith only [h1, h4, h5]

theorem dp_le (v : Nm m) : dp v ≤ m := by
  unfold dp; have := v.2.isLt; split <;> omega

variable (h : Good m J q τ Z pd c ε G) (hE : Edits m J ρ X G)
include h hE

/-- Completions of a label. -/
theorem Good.lab (hJm : J ≤ m) {i : Fin 3} (hi : i ≠ 2) {x : ℕ} (hx : 1 ≤ x) (hxm : x ≤ m)
    (b : Bool) : c*m - (ρ*m + W.card)*3 ≤ (((del m (ord m X) W (oth i)).filter fun y =>
      par y = b ∧ gap x y ∈ del m (ord m X) W 2).card : ℝ) := by
  have h1 := hE.keep W (D:=3) (A:=(range (m+1)).filter fun y => par y = b ∧ 1 ≤ gap x y ∧
    10*gap x y ≤ 9*m) (S:=fun y => {ob (oth i) y, ob 2 (gap x y)}) (fun v A' hA' hv => by
      refine (card_le_card (t:={v.2.val, x + v.2.val, x - v.2.val}) fun y hy => ?_).trans
        card_le_three
      have h2 := hv y hy
      have h3 := mem_range.1 (mem_filter.1 (hA' hy)).1
      simp only [mem_insert, mem_singleton] at h2 ⊢
      rcases h2 with h2 | h2
      · have := (ob_eq (by omega) h2).2; omega
      · have := (ob_eq (by unfold gap; omega) h2).2
        unfold gap at this; omega) hJm le_rfl fun _ _ v _ => dp_le v
  refine le_trans ?_ (h1.trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)))
  · have h2 := h.one i hi x hx hxm b
    push_cast
    linarith only [h2]
  · obtain ⟨h2, h3⟩ := mem_filter.1 hy
    obtain ⟨h4, h5, h6, h7⟩ := mem_filter.1 h2
    have hy' := mem_range.1 h4
    have a1 := mem_sdiff.1 (h3 (mem_insert_self _ _))
    have a2 := mem_sdiff.1 (h3 (mem_insert_of_mem (mem_singleton_self _)))
    refine mem_filter.2 ⟨mem_filter.2 ⟨?_, a1.2⟩, h5, mem_filter.2 ⟨?_, a2.2⟩⟩
    · rw [ord_ne (oth_ne i).2]
      exact (mem_objs (by omega)).1 a1.1
    · rw [ord_two]
      exact mem_filter.2 ⟨(mem_objs (by unfold gap; omega)).1 a2.1, h7⟩

/-- Completions of a length. -/
theorem Good.len {d : ℕ} (hd : 1 ≤ d) (hdJ : d + J ≤ m) :
    c*(m-d : ℕ) - (ρ*(m-d : ℕ) + W.card)*2 ≤ (((del m (ord m X) W 0).filter fun a =>
      a + d ∈ del m (ord m X) W 1 ∧ m - d ≤ 3*a ∧ 3*a ≤ 2*(m-d)).card : ℝ) := by
  have h1 := hE.keep W (D:=2) (A:=(range (m+1)).filter fun a => m - d ≤ 3*a ∧ 3*a ≤ 2*(m-d))
    (S:=fun a => {ob 0 a, ob 1 (a+d)}) (fun v A' hA' hv => by
      refine (card_le_card (t:={v.2.val, v.2.val - d}) fun a ha => ?_).trans card_le_two
      have h2 := hv a ha
      obtain ⟨h3, h4, h5⟩ := mem_filter.1 (hA' ha)
      have h3 := mem_range.1 h3
      simp only [mem_insert, mem_singleton] at h2 ⊢
      rcases h2 with h2 | h2
      · have := (ob_eq (by omega) h2).2; omega
      · have := (ob_eq (by omega) h2).2; omega) (k:=m-d) (by omega) (Nat.sub_le _ _)
    (fun a ha v hv => by
      obtain ⟨h3, h4, h5⟩ := mem_filter.1 ha
      have h3 := mem_range.1 h3
      simp only [mem_insert, mem_singleton] at hv
      unfold dp
      rcases hv with hv | hv
      · obtain ⟨p, u⟩ := ob_eq (by omega) hv
        rw [if_neg (by rw [p]; decide), u]; omega
      · obtain ⟨p, u⟩ := ob_eq (by omega) hv
        rw [if_neg (by rw [p]; decide), u]; omega)
  refine le_trans ?_ (h1.trans (Nat.cast_le.2 (card_le_card fun a ha => ?_)))
  · have h2 := h.far d hd hdJ
    push_cast at h2 ⊢
    linarith only [h2]
  · obtain ⟨h2, h3⟩ := mem_filter.1 ha
    obtain ⟨h4, h5, h6⟩ := mem_filter.1 h2
    have ha' := mem_range.1 h4
    have a1 := mem_sdiff.1 (h3 (mem_insert_self _ _))
    have a2 := mem_sdiff.1 (h3 (mem_insert_of_mem (mem_singleton_self _)))
    refine mem_filter.2 ⟨mem_filter.2 ⟨?_, a1.2⟩, mem_filter.2 ⟨?_, a2.2⟩, h5, h6⟩
    · rw [ord_ne (by decide)]
      exact (mem_objs (by omega)).1 a1.1
    · rw [ord_ne (by decide)]
      exact (mem_objs (by omega)).1 a2.1

omit h hE in
theorem del_empty (Y : Fin 3 → Finset ℕ) : del m Y ∅ = Y := by
  funext i; simp [del]

/-- The counts needed by `tile`. -/
theorem Good.lists (hc : 0 < c) (hc1 : c ≤ 1) (hJm : J ≤ m) (hm : 1 ≤ m) (hρ : 8*ρ ≤ c) :
    Lists m (ord m X) (c^2/4) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hρm := mul_le_mul_of_nonneg_right hρ hm0.le
  have hle (i) (x) (hx : x ∈ ord m X i) := hE.le i x (ord_sub i hx)
  have hcc : c^2/4*m ≤ c/2*m := mul_le_mul_of_nonneg_right (by nlinarith only [hc, hc1]) hm0.le
  have one {i : Fin 3} (hi : i ≠ 2) {x : ℕ} (hx : 1 ≤ x) (hxm : x ≤ m) (b : Bool) :
      c/2*m ≤ (((ord m X (oth i)).filter fun y => par y = b ∧ gap x y ∈ ord m X 2).card : ℝ) := by
    have h1 := h.lab hE (W:=∅) hJm hi hx hxm b
    rw [del_empty, card_empty, Nat.cast_zero, add_zero] at h1
    linarith only [h1, hρm]
  have cls (i : Fin 3) (b : Bool) : c/2*m ≤ (((ord m X i).filter fun x => par x = b).card : ℝ) := by
    have h1 (i : Fin 3) (hi : i ≠ 2) :
        c/2*m ≤ (((ord m X (oth i)).filter fun x => par x = b).card : ℝ) :=
      (one hi le_rfl hm b).trans (Nat.cast_le.2 (card_le_card fun y hy => by
        obtain ⟨h1, h2, -⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨h1, h2⟩))
    fin_cases i
    · exact h1 1 (by decide)
    · exact h1 0 (by decide)
    · refine (one (i:=0) (by decide) le_rfl hm (!b)).trans (Nat.cast_le.2
        (card_le_card_of_injOn (fun y => gap 1 y) (fun y hy => ?_) fun y hy y' hy' he => ?_))
      · obtain ⟨h2, h3, h4⟩ := mem_filter.1 hy
        refine mem_coe.2 (mem_filter.2 ⟨h4, ?_⟩)
        have h5 := (hle _ _ h2).1
        have h6 := (hle _ _ h4).1
        dsimp only
        unfold par gap at *
        cases b <;> simp at h3 ⊢ <;> omega
      · have h2 := (hle _ _ (mem_filter.1 (mem_coe.1 hy)).1).1
        have h3 := (hle _ _ (mem_filter.1 (mem_coe.1 hy')).1).1
        dsimp only at he
        unfold gap at he
        omega
  refine ⟨fun i x hx => (hle i x hx).2, fun h0 => absurd (hle _ _ h0).1 (by norm_num),
    fun i b => hcc.trans (cls i b), fun i hi s hs t ht hne hp => ?_,
    fun s hs t ht hne _ => ?_, fun θ => ?_⟩
  · obtain ⟨s1, s2⟩ := hle _ _ hs
    obtain ⟨t1, t2⟩ := hle _ _ ht
    have h1 := hE.keep ∅ (D:=4) (A:=(range (m+1)).filter fun u => u % 2 = s % 2)
      (S:=fun u => (swL m i s t u).toFinset) (fun v A' hA' hv => piv_deg hi s2 t2 hp
        (fun u hu => by
          obtain ⟨h2, h3⟩ := mem_filter.1 (hA' hu)
          exact ⟨by have := mem_range.1 h2; omega, h3⟩) hv) hJm le_rfl fun _ _ v _ => dp_le v
    have h2 := h.two i hi s t s1 s2 t1 t2 hne hp
    rw [card_empty, Nat.cast_zero, add_zero] at h1
    push_cast at h1
    beta_reduce at h1 h2
    refine le_trans (show c^2/4*m ≤ c*m - ρ*m*4 by linarith only [hcc, hρm]) (le_trans
      ((sub_le_sub_right h2 _).trans h1) (Nat.cast_le.2 (card_le_card fun u hu => ?_)))
    obtain ⟨h3, h4⟩ := mem_filter.1 hu
    obtain ⟨h5, h6⟩ := mem_filter.1 h3
    have h5 := mem_range.1 h5
    rw [sdiff_empty] at h4
    have hin (j : Fin 3) (x : ℕ) (hx : x ≤ m) (hj : (ob j x : Nm m) ∈ swL m i s t u) : x ∈ X j :=
      (mem_objs hx).1 (h4 (List.mem_toFinset.2 hj))
    refine mem_filter.2 ⟨?_, h6, ?_, ?_, ?_, ?_⟩
    · rw [ord_ne hi]; exact hin _ _ (by omega) (by simp [swL])
    · rw [ord_ne (oth_ne i).2]; exact hin _ _ (by omega) (by simp [swL])
    · rw [ord_ne (oth_ne i).2]; exact hin _ _ (by omega) (by simp [swL])
    · rw [ord_two]
      exact mem_filter.2 ⟨hin _ _ (by unfold gap; omega) (by simp [swL]), by unfold gap; omega⟩
    · rw [ord_two]
      exact mem_filter.2 ⟨hin _ _ (by unfold gap; omega) (by simp [swL]), by unfold gap; omega⟩
  · obtain ⟨s1, s2⟩ := hle _ _ hs
    obtain ⟨t1, t2⟩ := hle _ _ ht
    rw [ord_two] at hs ht
    have h1 := hE.keep ∅ (D:=3) (A:=(range (m+1)).filter fun a => a + s ≤ m ∧ a + t ≤ m)
      (S:=fun a => {ob 0 a, ob 1 (a+s), ob 1 (a+t)}) (fun v A' hA' hv => by
        refine (card_le_card (t:={v.2.val, v.2.val - s, v.2.val - t}) fun a ha => ?_).trans
          card_le_three
        have h1 := hv a ha
        obtain ⟨-, l1, l2⟩ := mem_filter.1 (hA' ha)
        simp only [mem_insert, mem_singleton] at h1 ⊢
        rcases h1 with h1 | h1 | h1
        · have := (ob_eq (by omega) h1).2; omega
        · have := (ob_eq l1 h1).2; omega
        · have := (ob_eq l2 h1).2; omega) hJm le_rfl fun _ _ v _ => dp_le v
    have h2 := h.three s t s1 t1 (mem_filter.1 hs).2 (mem_filter.1 ht).2 hne
    rw [card_empty, Nat.cast_zero, add_zero] at h1
    push_cast at h1
    beta_reduce at h1 h2
    refine le_trans (show c^2/4*m ≤ c*m - ρ*m*3 by
      nlinarith only [hcc, hρm, mul_pos hc hm0]) (le_trans
      ((sub_le_sub_right h2 _).trans h1) (Nat.cast_le.2 (card_le_card fun a ha => ?_)))
    obtain ⟨h3, h4⟩ := mem_filter.1 ha
    obtain ⟨-, l1, l2⟩ := mem_filter.1 h3
    rw [sdiff_empty] at h4
    refine mem_filter.2 ⟨?_, ?_, ?_⟩
    · rw [ord_ne (by decide)]; exact (mem_objs (by omega)).1 (h4 (by simp))
    · rw [ord_ne (by decide)]; exact (mem_objs l1).1 (h4 (by simp))
    · rw [ord_ne (by decide)]; exact (mem_objs l2).1 (h4 (by simp))
  · let A := (ord m X 0).filter fun x => par x = θ.1
    let F : ℕ → Finset ℕ := fun a => (ord m X 1).filter fun y => par y = θ.2 ∧ gap a y ∈ ord m X 2
    have h1 : (A.sigma F).card ≤ ((ord m X 0 ×ˢ ord m X 1).filter fun z =>
        par z.1 = θ.1 ∧ par z.2 = θ.2 ∧ gap z.1 z.2 ∈ ord m X 2).card := by
      refine card_le_card_of_injOn (fun z => (z.1, z.2)) (fun z hz => ?_) fun z _ z' _ he => ?_
      · obtain ⟨h2, h3⟩ := mem_sigma.1 (mem_coe.1 hz)
        obtain ⟨h4, h5⟩ := mem_filter.1 h2
        obtain ⟨h6, h7, h8⟩ := mem_filter.1 h3
        exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨h4, h6⟩, h5, h7, h8⟩)
      · obtain ⟨a, y⟩ := z
        obtain ⟨a', y'⟩ := z'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rfl
    refine le_trans ?_ (Nat.cast_le.2 h1)
    rw [card_sigma, Nat.cast_sum]
    have h2 := card_nsmul_le_sum A (fun a => ((F a).card : ℝ)) (c/2*m) fun a ha => by
      obtain ⟨a1, a2⟩ := hle _ _ (mem_filter.1 ha).1
      exact one (i:=0) (by decide) a1 a2 θ.2
    refine le_trans ?_ h2
    rw [nsmul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_right (cls 0 θ.1) (show 0 ≤ c/2*m by positivity)
    refine le_trans (le_of_eq ?_) h3
    ring

/-- Completion lists after deletions. -/
theorem Good.compl (hc : 0 < c) (hJm : J ≤ m) (hm : 1 ≤ m) (hρ : 8*ρ ≤ c) (hξ1 : ξ ≤ 1)
    (hJ : ξ*m ≤ J) (hW : 16*(W.card:ℝ) ≤ c*ξ*m) :
    Compl m (del m X W) (del m (ord m X) W) (c/20) (c/20*ξ) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hW' : 16*(W.card:ℝ) ≤ c*m := hW.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le hξ1) hm0.le)
  have hρm := mul_le_mul_of_nonneg_right hρ hm0.le
  have hcm := mul_pos hc hm0
  have len {d : ℕ} (hd : 1 ≤ d) (hdJ : d + J ≤ m) : c/2*(m-d : ℕ) ≤
      (((del m (ord m X) W 0).filter fun a => a + d ∈ del m (ord m X) W 1 ∧
        m - d ≤ 3*a ∧ 3*a ≤ 2*(m-d)).card : ℝ) := by
    have h1 := h.len hE (W:=W) hd hdJ
    have h2 : (J:ℝ) ≤ (m-d : ℕ) := by exact_mod_cast (by omega : J ≤ m - d)
    have h3 := mul_le_mul_of_nonneg_left (hJ.trans h2) hc.le
    have h4 := mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (α:=ℝ) (m-d))
    linarith only [h1, h3, h4, hW]
  refine ⟨fun i x hx => (hE.le i x (filter_subset _ _ hx)).2,
    fun i => filter_subset_filter _ (ord_sub i), fun i hi => ?_, fun i hi x hx => ?_,
    fun d hd => ?_, fun d hd hd' => ?_⟩
  · unfold del; rw [ord_ne hi]
  · obtain ⟨x1, x2⟩ := hE.le i x (ord_sub i (filter_subset _ _ hx))
    have h1 := h.lab hE (W:=W) hJm hi x1 x2 true
    refine le_trans ?_ (h1.trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)))
    · linarith only [hρm, hW', hcm]
    · obtain ⟨h2, -, h3⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨h2, h3⟩
  · have h1 := filter_subset _ _ hd
    rw [ord_two] at h1
    obtain ⟨h2, h3⟩ := mem_filter.1 h1
    obtain ⟨d1, d2⟩ := hE.len d h2
    refine le_trans ?_ ((len d1 d2).trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)))
    · have h4 : (m:ℝ) ≤ 10*(m-d : ℕ) := by exact_mod_cast (by omega : m ≤ 10*(m-d))
      nlinarith only [mul_le_mul_of_nonneg_left h4 hc.le]
    · obtain ⟨h4, h5, -⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨h4, h5⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hd
    obtain ⟨d1, d2⟩ := hE.len d h1
    have h3 : ¬ 10*d ≤ 9*m := fun h3 => hd' (mem_filter.2 ⟨by
      rw [ord_two]; exact mem_filter.2 ⟨h1, h3⟩, h2⟩)
    have h4 : (J:ℝ) ≤ (m-d : ℕ) := by exact_mod_cast (by omega : J ≤ m - d)
    refine ⟨by omega, ?_, ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hJ.trans h4) (by positivity)
    · refine le_trans ?_ (len d1 d2)
      exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (Nat.cast_nonneg _)

omit h hE in
theorem pair_load {w : Nm m × Nm m × Nm m → ℝ} {O : Finset (Nm m)}
    (hw : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ O) (f : Nm m → ℝ) :
    ∑ s ∈ O, f s * load tri w s = ∑ e, w e * tot f e := by
  unfold load
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : w e = 0
  · simp [h1]
  · obtain ⟨h2, h3⟩ := hw e h1
    rw [← h2.sum_tri f, mul_sum, ← sum_subset h3 fun s _ hs => by simp [inc, hs]]
    refine sum_congr rfl fun s hs => ?_
    simp only [inc, hs, if_true]
    ring

/-- **Near-perfect weights after edits and deletions.** -/
theorem Good.near (hC : Cfg m J q τ Z pd) (hc : 0 < c) (hρ0 : 0 ≤ ρ) (hρ : 8*ρ ≤ c)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hJ : ξ*m ≤ J) (hε : 0 ≤ ε) (hg : 0 ≤ g) (hg' : 16*g ≤ c*ξ)
    (hWg : (W.card:ℝ) ≤ g*m)
    (hbad : (2 + 2*(W.card:ℝ))*((2/q^2 + 2/(q^2*τ^3*ξ))/m) + 4*ρ/q^2 + 8*ρ*(2/(q^2*τ^3)) ≤ τ^2) :
    ∃ w, Near m X (ord m X) W w (τ/(4*q^2)) (2/q^2 + 2/(q^2*τ^3*ξ) + 3/(c/20*ξ))
      (6*(3*(g + ε + τ^2))/(c/20)) := by
  have hm := hC.m1
  have hm0 := hC.mp
  have hq0 := hC.q0
  have ht0 := hC.t0
  have hW : 16*(W.card:ℝ) ≤ c*ξ*m := by
    have := mul_le_mul_of_nonneg_right hg' hm0.le
    linarith only [this, hWg]
  have hCo := h.compl hE (W:=W) hc hC.Jm hm hρ hξ1 hJ hW
  have hwt (e) := hC.wt_bd hξ hJ e
  set O := objs m X \ W with hO
  have hO' : objs m (del m X W) = O := objs_del W
  let w : Nm m × Nm m × Nm m → ℝ := fun e => if tri e ⊆ O then wt m J q τ Z pd e else 0
  have hdev (s) (hs : s ∈ O) : |load tri w s - T (wt m J q τ Z pd) s G| ≤ τ^2 := by
    refine (load_test (V:=symmDiff (objs m X) G ∪ W) (fun e => (hwt e).1) hs fun v hv => ?_).trans
      ((hC.bad hρ0 hξ hJ hE.few).trans hbad)
    rw [mem_union, not_or, mem_symmDiff, not_or] at hv
    rw [hO, mem_sdiff]
    tauto
  have hrow (e) (he : w e ≠ 0) : (num m).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ O := by
    have h1 : tri e ⊆ O := Classical.byContradiction fun h1 => he (if_neg h1)
    have h2 : wt m J q τ Z pd e ≠ 0 := fun h2 => he (by simp only [w, h2, ite_self])
    exact ⟨(lift_row h2).1, h1⟩
  have hup (s) (hs : s ∈ O) : load tri w s ≤ 1 := by
    have h1 := (abs_le.1 (hdev s hs)).2
    linarith only [h1, h.up s, sq_nonneg τ]
  have hlo (s) (hs : s ∈ O) (hs2 : s.1 = 2) : 1 - load tri w s ≤ ε + τ^2 := by
    have h1 := (abs_le.1 (hdev s hs)).1
    have h2 : s.2.val ∈ X s.1 := (mem_filter.1 (mem_sdiff.1 hs).1).2
    rw [hs2] at h2
    obtain ⟨d1, d2⟩ := hE.len _ h2
    have h3 := h.lo _ d1 d2
    have h4 : (ob 2 s.2.val : Nm m) = s := by rw [← hs2]; exact ob_eta s
    rw [h4] at h3
    linarith only [h1, h3]
  have hle (i) (x) (hx : x ∈ X i) : x ≤ m := (hE.le i x hx).2
  have hcard (i : Fin 3) : ((objs m X).filter fun s => s.1 = i).card = (X 0).card := by
    have h1 := objs_grp_card i hle fun _ => True
    simp only [and_true, filter_True] at h1
    rw [← hE.size i, ← h1]
  have htot : ∑ s ∈ O, (1 - load tri w s) ≤ 3*(g + ε + τ^2)*m := by
    let f : Nm m → ℝ := fun s => if s.1 = 2 then -2 else 1
    have h1 : ∑ s ∈ O, f s * load tri w s = 0 := by
      rw [pair_load hrow f]
      refine sum_eq_zero fun e _ => ?_
      by_cases h1 : w e = 0
      · rw [h1, zero_mul]
      · obtain ⟨⟨p0, p1, p2, -⟩, -⟩ := hrow e h1
        have p0' : e.1.1 = 0 := p0
        have p1' : e.2.1.1 = 1 := p1
        have p2' : e.2.2.1 = 2 := p2
        have : tot f e = 0 := by
          show (if e.1.1 = 2 then (-2:ℝ) else 1) + (if e.2.1.1 = 2 then (-2:ℝ) else 1) +
            (if e.2.2.1 = 2 then (-2:ℝ) else 1) = 0
          rw [if_neg (by rw [p0']; decide), if_neg (by rw [p1']; decide), if_pos p2']
          norm_num
        rw [this, mul_zero]
    have h2 : ∑ s ∈ O, (1 - load tri w s) = ∑ s ∈ O, f s +
        3 * ∑ s ∈ O.filter (fun s => s.1 = 2), (1 - load tri w s) := by
      have h3 : ∑ s ∈ O, (1 - load tri w s) - (∑ s ∈ O, f s +
          3 * ∑ s ∈ O.filter (fun s => s.1 = 2), (1 - load tri w s)) =
          -∑ s ∈ O, f s * load tri w s := by
        rw [sum_filter, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
        refine sum_congr rfl fun s _ => ?_
        by_cases h3 : s.1 = 2
        · simp only [f, h3, if_true]; ring
        · simp only [f, h3, if_false]; ring
      linarith only [h1, h3]
    have h3 : ∑ s ∈ O, f s ≤ 3*(W.card:ℝ) := by
      have h4 (s : Nm m) : f s = 1 - 3*(if s.1 = 2 then 1 else 0) := by
        simp only [f]; split <;> norm_num
      simp only [h4]
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, mul_one,
        nsmul_eq_mul, mul_one]
      have h5 : O.card ≤ 3*(X 0).card := by
        refine (card_le_card sdiff_subset).trans ?_
        rw [card_eq_sum_card_fiberwise (f:=fun s : Nm m => s.1) (t:=univ)
          (fun _ _ => mem_coe.2 (mem_univ _)), sum_congr rfl fun i _ => hcard i]
        simp
      have h6 : (X 0).card ≤ (O.filter fun s => s.1 = 2).card + W.card := by
        rw [← hcard 2]
        refine (card_le_card fun s hs => ?_).trans (card_union_le _ _)
        obtain ⟨h7, h8⟩ := mem_filter.1 hs
        by_cases h9 : s ∈ W
        · exact mem_union_right _ h9
        · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨h7, h9⟩, h8⟩)
      have h7 : (O.card:ℝ) ≤ 3*((O.filter fun s => s.1 = 2).card + W.card) := by
        exact_mod_cast h5.trans (Nat.mul_le_mul_left 3 h6)
      linarith only [h7]
    have h4 : ∑ s ∈ O.filter (fun s => s.1 = 2), (1 - load tri w s) ≤ m*(ε + τ^2) := by
      refine (sum_le_card_nsmul _ _ (ε+τ^2) fun s hs =>
        hlo s (mem_filter.1 hs).1 (mem_filter.1 hs).2).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
      refine (card_le_card (filter_subset_filter _ sdiff_subset)).trans ?_
      rw [hcard 2, ← hE.size 2]
      refine (card_le_card (t:=Icc 1 m) fun d hd => mem_Icc.2 (hE.le 2 d hd)).trans ?_
      simp
    rw [h2]
    linarith only [h3, h4, hWg]
  have hYO : objs m (del m (ord m X) W) ⊆ O := by
    rw [objs_del]
    exact sdiff_subset_sdiff (fun s hs => mem_filter.2 ⟨mem_univ _,
      ord_sub _ (mem_filter.1 hs).2⟩) (Subset.refl _)
  have hB : Base m (del m X W) (del m (ord m X) W) w (τ/(4*q^2)) (2/q^2 + 2/(q^2*τ^3*ξ))
      (3*(g + ε + τ^2)) := by
    refine ⟨fun e => ?_, fun e => ?_, fun e he => ?_, fun e he => ?_, fun s hs => ?_, ?_,
      fun s hs hs' => ?_⟩
    · simp only [w]; split; exacts [(hwt e).1, le_rfl]
    · simp only [w]; split; exacts [(hwt e).2, by positivity]
    · rw [hO']; exact hrow e he
    · obtain ⟨r, h1⟩ := mem_rowsIn.1 he
      have h2 : tri e ⊆ O := h1.trans hYO
      have hin (v) (hv : v ∈ tri e) : v.2.val ∈ X v.1 := (mem_filter.1 (mem_sdiff.1 (h2 hv)).1).2
      have a0 := hin e.1 (by simp [tri])
      have a1 := hin e.2.1 (by simp [tri])
      have a2 := hin e.2.2 (by simp [tri])
      have p2 : e.2.2.1 = 2 := r.2.2.1
      rw [p2] at a2
      have ha : Adm m J e.1.2.val e.2.1.2.val := by
        refine ⟨(hE.le _ _ a0).1, (hE.le _ _ a1).1, ?_⟩
        rw [gap_row r]
        exact hE.len _ a2
      have h3 : w e = un m q τ Z pd e.1.2.val e.2.1.2.val + no m J q τ Z pd e.1.2.val e.2.1.2.val := by
        simp only [w]
        rw [if_pos h2]
        exact if_pos ⟨r, ha⟩
      rw [h3]
      linarith only [(hC.un_bd ha).1, hC.no_nn ha]
    · rw [hO'] at hs; exact hup s hs
    · refine le_trans (sum_le_sum_of_subset_of_nonneg hYO fun s hs _ => ?_) htot
      linarith only [hup s hs]
    · rw [hO'] at hs
      have h1 : s.1 = 2 := Classical.byContradiction fun h1 => hs' (by
        rw [objs_del]
        obtain ⟨h2, h3⟩ := mem_sdiff.1 hs
        refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, h3⟩
        rw [ord_ne h1]
        exact (mem_filter.1 h2).2)
      linarith only [hlo s hs h1, hg, hε, sq_nonneg τ]
  obtain ⟨w', a1, a2, a3, a4, a5, a6⟩ := fill hB hCo hm (by positivity) (by positivity)
    (mul_le_of_le_one_right (by positivity) hξ1) (by positivity)
  rw [hO'] at a3 a5
  rw [objs_del] at a4 a5 a6
  exact ⟨w', a1, a2, a3, a4, fun s hs hs' => a5 s hs fun h1 => hs' (mem_sdiff.1 h1).1, a6⟩

end LargeTrees.Rows
