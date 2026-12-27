import LargeTrees.Rows.Survive

/-!
# Choosing targets that avoid a list, and what the paths then avoid
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {l r : ℕ} {lo hi Δ : ℤ} {Av : Finset ℤ}

/-- Sizes of the box radius, the separation and the window of the targets. -/
structure Size (m l r : ℕ) (lo hi Δ : ℤ) : Prop where
  l3 : 3 ≤ l
  sep : 8 * ((l * r : ℕ) : ℤ) < Δ
  low : (m : ℤ) < 3 * (lo - 2 * (l*r : ℕ))
  hig : hi + 2 * (l*r : ℕ) < 2 * (lo - 2 * (l*r : ℕ))
  top : 10 * (hi + 2 * (l*r : ℕ)) ≤ 7 * m
  room : ((15 * l + 61 : ℕ) : ℤ) * (4*Δ+1) < hi - lo

theorem Spaced.congr {z z' : ℕ → ℤ} (h : Spaced z Av lo hi Δ l) (hz : ∀ i ≤ l, z i = z' i) : Spaced z' Av lo hi Δ l where
  mem i h1 h2 := by rw [← hz i h2.le]; exact h.mem i h1 h2
  lab i h1 h2 j h3 h4 := by rw [← hz i h2.le, ← hz j (by omega)]; exact h.lab i h1 h2 j h3 h4
  labX i h1 h2 a ha := by rw [← hz i h2.le]; exact h.labX i h1 h2 a ha
  len i hi j hj := by rw [← hz i hi.le, ← hz (i+1) hi, ← hz j (by omega), ← hz (j+1) (by omega)]; exact h.len i hi j hj
  lenX i hi a ha := by rw [← hz i hi.le, ← hz (i+1) hi]; exact h.lenX i hi a ha

/-- **Targets avoiding a list.** -/
theorem Size.targets (h : Size m l r lo hi Δ) {s t : Fin (m+1)} (hp : s.val % 2 = t.val % 2) (hA : Av.card ≤ 2 * l + 10) :
    ∃ f : Fin (l+1) → Fin (m+1), f 0 = s ∧ f (Fin.last l) = t ∧ Tg (insert 0 Av) lo hi Δ f := by
  have hsep := h.sep
  have hlow := h.low
  have htop := h.top
  have hc := card_insert_le (0:ℤ) Av
  obtain ⟨z, h0, hl, hz⟩ := Rows.targets s.val t.val (insert 0 Av) (lo:=lo) (hi:=hi) (Δ:=Δ) (by omega) h.l3
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by omega)).trans_lt h.room)
  have hb : ∀ i ≤ l, 0 ≤ z i ∧ z i ≤ m := fun i hi' => by
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [h0]; have := s.2; omega
    · rcases Nat.lt_or_ge i l with h2 | h2
      · have := hz.mem i h1 h2; omega
      · obtain rfl : i = l := by omega
        rw [hl]; have := t.2; omega
  let f : Fin (l+1) → Fin (m+1) := fun i => ⟨(z i).toNat, by have := hb i (by omega); omega⟩
  have hf : ∀ i ≤ l, z i = (ez f i : ℤ) := fun i hi' => by
    have h1 : ez f i = (z i).toNat := dif_pos (by omega)
    have := hb i hi'
    omega
  have f0 : f 0 = s := Fin.ext (by have := h0; show (z 0).toNat = _; omega)
  have fl : f (Fin.last l) = t := Fin.ext (by have := hl; show (z l).toNat = _; omega)
  exact ⟨f, f0, fl, hz.congr hf, by rw [f0, fl]; exact hp⟩

variable {f : Fin (l+1) → Fin (m+1)} {e : Fin l → C}

/-- Position of a path of positive weight relative to its targets and to the avoided values. -/
structure Track (u : C → Fin (m+1)) (Av : Finset ℤ) (ρ : ℤ) {l : ℕ} (f : Fin (l+1) → Fin (m+1)) (e : Fin l → C) : Prop where
  lab : ∀ i, i < l → |2 * ((Rows.lab u (f 0) e i).val : ℤ) - 2 * ez f i| ≤ ρ
  len : ∀ i : Fin l, |2 * ((dst (Rows.lab u (f 0) e i) (u (e i))).val : ℤ) - abs ((ez f (i+1) : ℤ) - ez f i)| ≤ ρ
  labX : ∀ i, 1 ≤ i → i < l → ∀ a ∈ Av, ρ < |2 * ((Rows.lab u (f 0) e i).val : ℤ) - a|
  lenX : ∀ i : Fin l, ∀ a ∈ Av, ρ < |2 * ((dst (Rows.lab u (f 0) e i) (u (e i))).val : ℤ) - a|

omit [Fintype C] in
theorem near_path (hb : bw u θ G r f e ≠ 0) (hf : Tg (insert 0 Av) lo hi Δ f) (hΔ : 8 * ((l * r : ℕ) : ℤ) < Δ) :
    Track u Av (4 * (l * r : ℕ)) f e ∧ Clean u (f 0) (insert 0 Av) (lo - 2 * (l*r : ℕ)) (hi + 2 * (l*r : ℕ)) e := by
  have hn := near_lab hb (ez_zero f)
  have ho := (pw_ne hb).2
  have he := (pw_ne hb).1
  have hn' : ∀ j ≤ l, ez f j ≤ (lab u (f 0) e j).val + 2 * (l * r) ∧ (lab u (f 0) e j).val ≤ ez f j + 2 * (l * r) := fun j hj => by
    rcases Nat.lt_or_ge j l with h1 | h1
    · exact hn j h1
    · obtain rfl : j = l := by omega
      rw [he, ez_last]; omega
  have hlen (j : Fin l) : |2 * ((dst (lab u (f 0) e j) (u (e j))).val : ℤ) - abs ((ez f (j+1) : ℤ) - ez f j)| ≤ 4 * ((l*r : ℕ) : ℤ) := by
    have hd : 2 * ((dst (lab u (f 0) e j) (u (e j))).val : ℤ) = |((lab u (f 0) e (j+1)).val : ℤ) - (lab u (f 0) e j).val| :=
      two_dst (f 0) j.2 e (ho j).1
    rw [hd]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le.2 ?_)
    have h1 := hn' j j.2.le
    have h2 := hn' (j+1) j.2
    constructor <;> omega
  have hlab (i : ℕ) (hi : i < l) : |2 * ((lab u (f 0) e i).val : ℤ) - 2 * ez f i| ≤ 4 * ((l*r : ℕ) : ℤ) := by
    have h1 := hn i hi
    exact abs_le.2 (by constructor <;> omega)
  refine ⟨⟨hlab, hlen, fun i h1 h2 a ha => ?_, fun i a ha => ?_⟩, clean hb (ez_zero f) (ez_last f) hf.1 hΔ⟩
  · have h3 : Δ ≤ |2 * (ez f i : ℤ) - a| := hf.1.labX i h1 h2 a (mem_insert_of_mem ha)
    have h4 := abs_le.1 (hlab i h2)
    rcases le_abs.1 h3 with h5 | h5 <;> rw [lt_abs] <;> omega
  · have h3 : Δ ≤ |abs ((ez f (i+1) : ℤ) - ez f i) - a| := hf.1.lenX i i.2 a (mem_insert_of_mem ha)
    have h4 := abs_le.1 (hlen i)
    rcases le_abs.1 h3 with h5 | h5 <;> rw [lt_abs] <;> omega

end LargeTrees.Rows
