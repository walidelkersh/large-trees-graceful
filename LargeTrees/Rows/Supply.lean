import LargeTrees.Rows.Numbers
import LargeTrees.Rows.Switches

/-!
# Rows on numbers: local supplies

`avoid` finds a test missing a small set. `Lists.stock` turns the counts into the switch supplies of
the reserve, on the ordinary objects outside a small set `W`.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset
open scoped Classical

variable {m : ℕ} {Y : Fin 3 → Finset ℕ} {c : ℝ}

/-- A test disjoint from a small set. -/
theorem avoid {K S : Type} [DecidableEq S] {A : Finset K} {f : K → Finset S} {D : ℕ}
    (hD : ∀ s, ∀ A' ⊆ A, (∀ k ∈ A', s ∈ f k) → A'.card ≤ D) (B : Finset S)
    (h : B.card * D < A.card) : ∃ k ∈ A, Disjoint B (f k) :=
  Classical.byContradiction fun hno => by
    push_neg at hno
    have h1 : A ⊆ B.biUnion fun s => A.filter fun k => s ∈ f k := fun k hk => by
      obtain ⟨s, hs, hs'⟩ := not_disjoint_iff.1 (hno k hk)
      exact mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨hk, hs'⟩⟩
    have h2 := (card_le_card h1).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ D fun s _ =>
      hD s _ (filter_subset _ _) fun k hk => (mem_filter.1 hk).2))
    rw [smul_eq_mul] at h2
    omega

theorem ob_eq {i : Fin 3} {x : ℕ} {v : Nm m} (hx : x ≤ m) (h : v = ob i x) :
    v.1 = i ∧ v.2.val = x := by rw [h]; exact ⟨rfl, ob_val hx⟩

theorem ob_fst {i j : Fin 3} {x y : ℕ} (h : (ob i x : Nm m) = ob j y) : i = j :=
  congrArg Prod.fst h

/-- The five objects of a label switch with pivot `u`. -/
def swL (m : ℕ) (i : Fin 3) (s t u : ℕ) : List (Nm m) :=
  [ob i u, ob (oth i) ((s+u)/2), ob 2 (gap s u/2), ob (oth i) ((t+u)/2), ob 2 (gap t u/2)]

theorem oth_ne (i : Fin 3) : oth i ≠ i ∧ oth i ≠ 2 := by
  fin_cases i <;> decide

/-- An object lies in at most four label switches of a pair. -/
theorem piv_deg {i : Fin 3} (hi : i ≠ 2) {s t : ℕ} (hsm : s ≤ m) (htm : t ≤ m)
    (hp : s % 2 = t % 2) {A' : Finset ℕ} (hA : ∀ u ∈ A', u ≤ m ∧ u % 2 = s % 2) {v : Nm m}
    (hv : ∀ u ∈ A', v ∈ (swL m i s t u).toFinset) : A'.card ≤ 4 := by
  obtain ⟨o1, o2⟩ := oth_ne i
  have hv' (u) (hu : u ∈ A') : (v.1 = i ∧ v.2.val = u) ∨
      (v.1 = oth i ∧ v.2.val = (s+u)/2) ∨ (v.1 = 2 ∧ v.2.val = gap s u/2) ∨
      (v.1 = oth i ∧ v.2.val = (t+u)/2) ∨ (v.1 = 2 ∧ v.2.val = gap t u/2) := by
    have h1 := hv u hu
    obtain ⟨h2, -⟩ := hA u hu
    simp only [swL, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h1 | h1 | h1 | h1 | h1
    · exact Or.inl (ob_eq h2 h1)
    · exact Or.inr (Or.inl (ob_eq (by omega) h1))
    · exact Or.inr (Or.inr (Or.inl (ob_eq (by unfold gap; omega) h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (ob_eq (by omega) h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (ob_eq (by unfold gap; omega) h1))))
  have hq (u) (hu : u ∈ A') := (hA u hu).2
  by_cases h1 : v.1 = 2
  · refine (card_le_card (t:={s + 2*v.2.val, s - 2*v.2.val, t + 2*v.2.val, t - 2*v.2.val})
      fun u hu => ?_).trans card_le_four
    have h3 := hq u hu
    simp only [mem_insert, mem_singleton]
    rcases hv' u hu with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, h2⟩ | ⟨h2, _⟩ | ⟨_, h2⟩
    · exact absurd (h2.symm.trans h1) hi
    · exact absurd (h2.symm.trans h1) o2
    · unfold gap at h2; omega
    · exact absurd (h2.symm.trans h1) o2
    · unfold gap at h2; omega
  · by_cases h4 : v.1 = i
    · refine (card_le_card (t:={v.2.val}) fun u hu => ?_).trans (by simp)
      rw [mem_singleton]
      rcases hv' u hu with ⟨_, h2⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
      · exact h2.symm
      · exact absurd (h2.symm.trans h4) o1
      · exact absurd h2 h1
      · exact absurd (h2.symm.trans h4) o1
      · exact absurd h2 h1
    · refine (card_le_card (t:={2*v.2.val - s, 2*v.2.val - t}) fun u hu => ?_).trans
        (card_le_two.trans (by norm_num))
      have h3 := hq u hu
      simp only [mem_insert, mem_singleton]
      rcases hv' u hu with ⟨h2, _⟩ | ⟨_, h2⟩ | ⟨h2, _⟩ | ⟨_, h2⟩ | ⟨h2, _⟩
      · exact absurd h2 h4
      · omega
      · exact absurd h2 h1
      · omega
      · exact absurd h2 h1

/-- **Label switch away from a small set.** -/
theorem Lists.label_exch (h : Lists m Y c) {i : Fin 3} (hi : i ≠ 2) {s t : ℕ} (hs : s ∈ Y i)
    (ht : t ∈ Y i) (hne : s ≠ t) (hp : s % 2 = t % 2) (B : Finset (Nm m))
    (hB : (4 * B.card + 1 : ℝ) < c * m) :
    ∃ X ⊆ objs m Y, X.card ≤ 5 ∧ Disjoint B X ∧
      X.val + {ob i s} ∈ (num m).T ∧ X.val + {ob i t} ∈ (num m).T := by
  have hsm := h.le _ _ hs
  have htm := h.le _ _ ht
  obtain ⟨o1, o2⟩ := oth_ne i
  let A := (piv Y i s t).erase ((s+t)/2)
  have hA (u) (hu : u ∈ A) : u ≠ (s+t)/2 ∧ u ≤ m ∧ u ∈ Y i ∧ u % 2 = s % 2 ∧
      (s+u)/2 ∈ Y (oth i) ∧ (t+u)/2 ∈ Y (oth i) ∧ gap s u/2 ∈ Y 2 ∧ gap t u/2 ∈ Y 2 := by
    obtain ⟨h1, h2⟩ := mem_erase.1 hu
    obtain ⟨h3, h4, h5, h6, h7, h8⟩ := mem_filter.1 h2
    exact ⟨h1, h.le _ _ h3, h3, h4, h5, h6, h7, h8⟩
  have hD (v : Nm m) (A') (hA' : A' ⊆ A) (hv : ∀ u ∈ A', v ∈ (swL m i s t u).toFinset) :
      A'.card ≤ 4 := piv_deg hi hsm htm hp (fun u hu => ⟨(hA u (hA' hu)).2.1,
        (hA u (hA' hu)).2.2.2.1⟩) hv
  have hcard : B.card * 4 < A.card := by
    have h1 := h.lab i hi s hs t ht hne hp
    have h2 : (piv Y i s t).card ≤ A.card + 1 := by
      have : (piv Y i s t).card - 1 ≤ A.card := pred_card_le_card_erase
      omega
    have h3 : ((piv Y i s t).card : ℝ) ≤ A.card + 1 := by exact_mod_cast h2
    have h4 : ((B.card * 4 : ℕ) : ℝ) < A.card := by push_cast; linarith
    exact_mod_cast h4
  obtain ⟨u, hu, hd⟩ := avoid hD B hcard
  obtain ⟨hmid, hum, u1, u2, u3, u4, u5, u6⟩ := hA u hu
  have g1 : gap s u/2 ≤ m := h.le _ _ u5
  have g2 : gap t u/2 ≤ m := h.le _ _ u6
  have hnd : (swL m i s t u).Nodup := by
    have a1 {x y : ℕ} : (ob i x : Nm m) ≠ ob (oth i) y := fun he => o1 (ob_fst he).symm
    have a2 {x y : ℕ} : (ob i x : Nm m) ≠ ob 2 y := fun he => hi (ob_fst he)
    have a3 {x y : ℕ} : (ob (oth i) x : Nm m) ≠ ob 2 y := fun he => o2 (ob_fst he)
    have a4 : (ob (oth i) ((s+u)/2) : Nm m) ≠ ob (oth i) ((t+u)/2) := fun he => by
      have := ob_inj (by omega) (by omega) he
      omega
    have a5 : (ob 2 (gap s u/2) : Nm m) ≠ ob 2 (gap t u/2) := fun he => by
      have := ob_inj g1 g2 he
      unfold gap at this
      omega
    simp [swL, a1, a2, a3, a4, a5, a3.symm]
  have hval : (swL m i s t u).toFinset.val = {ob i u} + {ob (oth i) ((s+u)/2)} +
      {ob 2 (gap s u/2)} + {ob (oth i) ((t+u)/2)} + {ob 2 (gap t u/2)} := by
    rw [List.toFinset_val, hnd.dedup]
    rfl
  have hpiv : (num m).Pivot (ob i s) (ob i t) (ob i u) (ob (oth i) ((s+u)/2)) (ob 2 (gap s u/2))
      (ob (oth i) ((t+u)/2)) (ob 2 (gap t u/2)) := by
    refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · show (i = 0 ∧ oth i = 1 ∧ oth i = 1) ∨ (i = 1 ∧ oth i = 0 ∧ oth i = 0)
      fin_cases i
      · left; decide
      · right; decide
      · exact absurd rfl hi
    · show 2 * (ob (oth i) ((s+u)/2) : Nm m).2.val = (ob i s : Nm m).2.val + (ob i u : Nm m).2.val
      rw [ob_val hsm, ob_val hum, ob_val (by omega)]
      omega
    · show 2 * (ob (oth i) ((t+u)/2) : Nm m).2.val = (ob i t : Nm m).2.val + (ob i u : Nm m).2.val
      rw [ob_val htm, ob_val hum, ob_val (by omega)]
      omega
    · show 2 * (ob 2 (gap s u/2) : Nm m).2.val =
        (((ob i s : Nm m).2.val : ℤ) - (ob i u : Nm m).2.val).natAbs
      rw [ob_val hsm, ob_val hum, ob_val g1]
      unfold gap; omega
    · show 2 * (ob 2 (gap t u/2) : Nm m).2.val =
        (((ob i t : Nm m).2.val : ℤ) - (ob i u : Nm m).2.val).natAbs
      rw [ob_val htm, ob_val hum, ob_val g2]
      unfold gap; omega
  refine ⟨(swL m i s t u).toFinset, fun v hv => ?_, (List.toFinset_card_le _).trans le_rfl, hd, ?_⟩
  · simp only [swL, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact (mem_objs hum).2 u1
    · exact (mem_objs (by omega)).2 u3
    · exact (mem_objs g1).2 u5
    · exact (mem_objs (by omega)).2 u4
    · exact (mem_objs g2).2 u6
  · rw [hval]
    exact hpiv.switch

end LargeTrees.Rows
