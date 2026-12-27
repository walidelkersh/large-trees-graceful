import LargeTrees.Rows.ColourPaths
import LargeTrees.Rows.TargetsEnds

/-!
# Paths near separated targets use every integer at most once
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {l r : ℕ} {z : ℕ → ℕ}

omit [Fintype C] in
theorem lab_succ (s : Fin (m+1)) {l j : ℕ} (hj : j < l) (e : Fin l → C) (ho : ok (lab u s e j) (u (e ⟨j, hj⟩))) :
    (lab u s e j).val + (lab u s e (j+1)).val = 2 * (u (e ⟨j, hj⟩)).val :=
  nxt_iff.1 ⟨ho, by rw [lab, dif_pos hj]⟩

omit [Fintype C] in
theorem two_dst (s : Fin (m+1)) {l j : ℕ} (hj : j < l) (e : Fin l → C) (ho : ok (lab u s e j) (u (e ⟨j, hj⟩))) :
    2 * ((dst (lab u s e j) (u (e ⟨j, hj⟩))).val : ℤ) = |((lab u s e (j+1)).val : ℤ) - (lab u s e j).val| := by
  have h := lab_succ s hj e ho
  simp only [dst]
  rcases abs_cases (((lab u s e (j+1)).val : ℤ) - (lab u s e j).val) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

omit [Fintype C] in
/-- The labels stay near the targets. -/
theorem near_lab {s t : Fin (m+1)} {e : Fin l → C} (h : pw u (ker θ G u (bx m z (rr l r))) s t e ≠ 0) (h0 : z 0 = s.val) :
    ∀ j < l, z j ≤ (lab u s e j).val + 2 * (l * r) ∧ (lab u s e j).val ≤ z j + 2 * (l * r) := by
  have hh := (pw_ne h).2
  have key : ∀ j < l, z j ≤ (lab u s e j).val + 2 * (j * r) ∧ (lab u s e j).val ≤ z j + 2 * (j * r) := by
    intro j
    induction j with
    | zero => intro _; simp [lab, h0]
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := hh ⟨j, by omega⟩
      have h5 : u (e ⟨j, by omega⟩) ∈ bx m z (rr l r) j := (Classical.byContradiction fun h5 => h4 (if_neg h5) :
        e ⟨j, by omega⟩ ∈ G j ∧ u (e ⟨j, by omega⟩) ∈ bx m z (rr l r) j).2
      have h6 := mem_box.1 h5
      rw [rr, if_neg (by omega)] at h6
      have h7 := lab_succ s (show j < l by omega) e h3
      rw [add_mul, one_mul]
      omega
  intro j hj
  have h1 := key j hj
  have h2 : j * r ≤ l * r := Nat.mul_le_mul_right r hj.le
  omega

variable {X : Finset ℤ} {Δ lo hi : ℤ}

/-- Everything about a boxed path of positive weight with separated targets. -/
structure Clean (u : C → Fin (m+1)) (s : Fin (m+1)) (X : Finset ℤ) (lo hi : ℤ) {l : ℕ} (e : Fin l → C) : Prop where
  mem : ∀ i, 1 ≤ i → i < l → lo ≤ (lab u s e i).val ∧ ((lab u s e i).val : ℤ) ≤ hi
  inj : ∀ i j : Fin l, 1 ≤ i.val → 1 ≤ j.val → lab u s e i = lab u s e j → i = j
  labX : ∀ i, 1 ≤ i → i < l → ∀ a ∈ X, 2 * ((lab u s e i).val : ℤ) ≠ a
  len : ∀ i j : Fin l, dst (lab u s e i) (u (e i)) = dst (lab u s e j) (u (e j)) → i = j
  lenX : ∀ i : Fin l, ∀ a ∈ X, 2 * ((dst (lab u s e i) (u (e i))).val : ℤ) ≠ a
  pos : ∀ i : Fin l, 0 ∈ X → 1 ≤ (dst (lab u s e i) (u (e i))).val

omit [Fintype C] in
theorem clean {s t : Fin (m+1)} {e : Fin l → C} (h : pw u (ker θ G u (bx m z (rr l r))) s t e ≠ 0) (h0 : z 0 = s.val)
    (hl : z l = t.val) (hz : Spaced (fun i => (z i : ℤ)) X lo hi Δ l) (hΔ : 8 * ((l * r : ℕ) : ℤ) < Δ) :
    Clean u s X (lo - 2 * (l*r : ℕ)) (hi + 2 * (l*r : ℕ)) e := by
  have hn := near_lab h h0
  have ho := (pw_ne h).2
  have he := (pw_ne h).1
  have hn' : ∀ j ≤ l, z j ≤ (lab u s e j).val + 2 * (l * r) ∧ (lab u s e j).val ≤ z j + 2 * (l * r) := fun j hj => by
    rcases Nat.lt_or_ge j l with h1 | h1
    · exact hn j h1
    · obtain rfl : j = l := by omega
      rw [he, hl]; omega
  have hd (j : Fin l) := two_dst s j.2 e (ho j).1
  have hlen (j : Fin l) : |abs ((z (j+1) : ℤ) - z j) - 2 * ((dst (lab u s e j) (u (e j))).val : ℤ)| ≤ 4 * ((l*r : ℕ) : ℤ) := by
    rw [hd j]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le.2 ?_)
    have h1 := hn' j j.2.le
    have h2 := hn' (j+1) j.2
    constructor <;> omega
  have hlenX (i : Fin l) (a) (ha : a ∈ X) : 2 * ((dst (lab u s e i) (u (e i))).val : ℤ) ≠ a := fun h1 => by
    have h2 := hz.lenX i i.2 a ha
    have h3 := hlen i
    rw [h1] at h3
    simp only at h2
    have := h2.trans h3
    omega
  refine ⟨fun i h1 h2 => ?_, fun i j h1 h2 h3 => ?_, fun i h1 h2 a ha h3 => ?_, fun i j h1 => ?_, hlenX, fun i hi => ?_⟩
  · have h3 := hz.mem i h1 h2
    have h4 := hn i h2
    simp only at h3
    constructor <;> omega
  · refine Classical.byContradiction fun h4 => ?_
    have h5 := hn i i.2
    have h6 := hn j j.2
    rw [h3] at h5
    rcases Nat.lt_or_ge j.val i.val with h7 | h7
    · have h8 := hz.lab i h1 i.2 j h2 h7
      simp only at h8
      rcases le_abs.1 h8 with h8 | h8 <;> omega
    · have h8 := hz.lab j h2 j.2 i h1 (by omega)
      simp only at h8
      rcases le_abs.1 h8 with h8 | h8 <;> omega
  · have h4 := hn i h2
    have h5 := hz.labX i h1 h2 a ha
    simp only at h5
    rcases le_abs.1 h5 with h5 | h5 <;> omega
  · refine Classical.byContradiction fun h4 => ?_
    have h5 := abs_le.1 (hlen i)
    have h6 := abs_le.1 (hlen j)
    rw [h1] at h5
    rcases Nat.lt_or_ge j.val i.val with h7 | h7
    · have h8 := hz.len i i.2 j h7
      simp only at h8
      rcases le_abs.1 h8 with h8 | h8 <;> omega
    · have h8 := hz.len j j.2 i (by omega)
      simp only at h8
      rcases le_abs.1 h8 with h8 | h8 <;> omega
  · have := hlenX i 0 hi
    omega

omit [Fintype C] in
/-- Labels and lengths of a clean path are different integers. -/
theorem Clean.apart {s : Fin (m+1)} {e : Fin l → C} (h : Clean u s X lo hi e) (ho : ∀ j : Fin l, ok (lab u s e j) (u (e j)))
    (h1 : (m : ℤ) < 3 * lo) (h2 : hi < 2 * lo) : Apart (pat u s e) := by
  have hx (i j : Fin l) (hi1 : 1 ≤ i.val) : lab u s e i ≠ dst (lab u s e j) (u (e j)) := fun h3 => by
    have h4 : 2 * ((dst (lab u s e j) (u (e j))).val : ℤ) = |((lab u s e (j+1)).val : ℤ) - (lab u s e j).val| := two_dst s j.2 e (ho j)
    have h5 := h.mem i hi1 i.2
    have h6 : ((lab u s e i).val : ℤ) = (dst (lab u s e j) (u (e j))).val := by rw [h3]
    have a1 := (lab u s e j).2
    have a2 := (lab u s e (j+1)).2
    have b1 : j.val = 0 ∨ lo ≤ (lab u s e j).val ∧ ((lab u s e j).val : ℤ) ≤ hi := by
      rcases Nat.eq_zero_or_pos j.val with h7 | h7
      · exact .inl h7
      · exact .inr (h.mem j h7 j.2)
    have b2 : j.val + 1 = l ∨ lo ≤ (lab u s e (j+1)).val ∧ ((lab u s e (j+1)).val : ℤ) ≤ hi := by
      rcases Nat.lt_or_ge (j.val+1) l with h7 | h7
      · exact .inr (h.mem (j+1) (by omega) h7)
      · exact .inl (by omega)
    rcases abs_cases (((lab u s e (j+1)).val : ℤ) - (lab u s e j).val) with ⟨h8, _⟩ | ⟨h8, _⟩ <;> rw [h8] at h4 <;> omega
  intro v hv w hw hvw h3
  rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hw with hw | hw
  · obtain ⟨i, hi', rfl⟩ := mem_image.1 hv
    obtain ⟨j, hj', rfl⟩ := mem_image.1 hw
    exact hvw (by rw [h.inj i j (mem_filter.1 hi').2 (mem_filter.1 hj').2 h3])
  · obtain ⟨i, hi', rfl⟩ := mem_image.1 hv
    obtain ⟨j, _, rfl⟩ := mem_image.1 hw
    exact hx i j (mem_filter.1 hi').2 h3
  · obtain ⟨i, _, rfl⟩ := mem_image.1 hv
    obtain ⟨j, hj', rfl⟩ := mem_image.1 hw
    exact hx j i (mem_filter.1 hj').2 h3.symm
  · obtain ⟨i, _, rfl⟩ := mem_image.1 hv
    obtain ⟨j, _, rfl⟩ := mem_image.1 hw
    exact hvw (by rw [h.len i j h3])

theorem Spaced.mono {z : ℕ → ℤ} {X' : Finset ℤ} (h : Spaced z X' lo hi Δ l) (hX : X ⊆ X') : Spaced z X lo hi Δ l :=
  { h with
    labX := fun i h1 h2 a ha => h.labX i h1 h2 a (hX ha)
    lenX := fun i h1 a ha => h.lenX i h1 a (hX ha) }

end LargeTrees.Rows
