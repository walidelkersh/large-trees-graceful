import LargeTrees.Rows.AbsorbTriple
import LargeTrees.Rows.Available
import LargeTrees.Rows.PathPick

/-!
# Allowed choices, explicitly
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {L p l r : ℕ} {ε c₀ : ℝ}
  {X Y : Finset (Nm m)} {Uc : C → Prop} {lo hi Δ : ℤ}

/-- Available objects. -/
def gav (Y X : Finset (Nm m)) (Uc : C → Prop) : Finset (Md C m) :=
  univ.filter (Sum.elim (fun c => ¬ Uc c) (Sum.elim (fun y => ((1 : Fin 3), y) ∈ Y \ X) fun d => ((2 : Fin 3), d) ∈ Y \ X))

theorem gav_pc {c : C} : pc c ∈ gav Y X Uc ↔ ¬ Uc c := by simp [gav, pc]
theorem gav_lb {y : Fin (m+1)} : (lb y : Md C m) ∈ gav Y X Uc ↔ ((1 : Fin 3), y) ∈ Y \ X := by
  rw [gav, mem_filter]; exact and_iff_right (mem_univ _)
theorem gav_ln {d : Fin (m+1)} : (ln d : Md C m) ∈ gav Y X Uc ↔ ((2 : Fin 3), d) ∈ Y \ X := by
  rw [gav, mem_filter]; exact and_iff_right (mem_univ _)

/-- Targets from `s` to `t` avoiding `Av`, if there are any. -/
def tgOf (l : ℕ) (lo hi Δ : ℤ) (s t : Fin (m+1)) (Av : Finset ℤ) : Fin (l+1) → Fin (m+1) :=
  if h : ∃ f : Fin (l+1) → Fin (m+1), f 0 = s ∧ f (Fin.last l) = t ∧ Tg (insert 0 Av) lo hi Δ f then h.choose else fun _ => 0

theorem Size.tgOf (h : Size m l r lo hi Δ) {s t : Fin (m+1)} (hp : s.val % 2 = t.val % 2) {Av : Finset ℤ} (hA : Av.card ≤ 2 * l + 10) :
    tgOf l lo hi Δ s t Av 0 = s ∧ tgOf l lo hi Δ s t Av (Fin.last l) = t ∧ Tg (insert 0 Av) lo hi Δ (tgOf l lo hi Δ s t Av) := by
  have h1 := h.targets hp hA
  unfold Rows.tgOf
  rw [dif_pos h1]
  exact h1.choose_spec

/-- The path uses only available objects. -/
theorem Use.sub {s : Fin (m+1)} {e : Fin l → C} (h : Use u Y X Uc s e) : pobj u s e ⊆ gav Y X Uc := by
  intro v hv
  rcases mem_union.1 hv with hv | hv
  · rcases mem_union.1 hv with hv | hv
    · obtain ⟨j, _, rfl⟩ := mem_image.1 hv; exact gav_pc.2 (h.2 j)
    · obtain ⟨j, _, rfl⟩ := mem_image.1 hv; exact gav_ln.2 (h.1 (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
    exact gav_lb.2 (h.1 (mem_union_left _ (mem_image.2 ⟨j, hj, rfl⟩)))

omit [Fintype C] in
theorem Use.strip {s : Fin (m+1)} {e : Fin l → C} (h : Use u (insert ((1 : Fin 3), s) Y) (X.erase ((1 : Fin 3), s)) Uc s e)
    (hs : ∀ i, 1 ≤ i → i < l → lab u s e i ≠ s) : Use u Y X Uc s e := by
  refine ⟨fun v hv => ?_, h.2⟩
  have h1 := mem_sdiff.1 (h.1 hv)
  have h2 : v ≠ ((1 : Fin 3), s) := by
    rintro rfl
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨j, hj, h3⟩ := mem_image.1 hv
      exact hs j (mem_filter.1 hj).2 j.2 (Prod.ext_iff.1 h3).2
    · obtain ⟨j, _, h3⟩ := mem_image.1 hv
      exact absurd (Prod.ext_iff.1 h3).1 (show (2 : Fin 3) ≠ 1 by decide)
  exact mem_sdiff.2 ⟨(mem_insert.1 h1.1).resolve_left h2, fun h3 => h1.2 (mem_erase.2 ⟨h2, h3⟩)⟩

omit [Fintype C] in
/-- Copies on a path of positive weight. -/
theorem bw_group {i : ℕ} {f : Fin (l+1) → Fin (m+1)} {e : Fin l → C} (h : bw u θ (fun j => G (i+j)) r f e ≠ 0) (j : Fin l) : e j ∈ G (i+j) :=
  (Classical.byContradiction fun h2 => ((pw_ne h).2 j).2 (if_neg h2) : e j ∈ G (i+j) ∧ _).1

theorem Centres.path_inj (h : Centres u θ G L p l r ε c₀) {i : ℕ} (hi' : i + l ≤ L) {f : Fin (l+1) → Fin (m+1)} {e : Fin l → C}
    (hb : bw u θ (fun j => G (i+j)) r f e ≠ 0) : Injective e := by
  have key : ∀ a b : Fin l, a.val < b.val → e a ≠ e b := fun a b hab he =>
    disjoint_left.1 (h.dis (i+b) (by omega) (i+a) (by omega)) (bw_group hb a) (he ▸ bw_group hb b)
  intro a b hab
  rcases Nat.lt_trichotomy a.val b.val with h1 | h1 | h1
  · exact absurd hab (key a b h1)
  · exact Fin.ext h1
  · exact absurd hab.symm (key b a h1)

/-- **An allowed choice absorbs.** -/
theorem Centres.absorbs (h : Centres u θ G (2*l+1) p l r ε c₀) (hS : Size m l r lo hi Δ) {t₀ a : C} {t₁ t₂ d x₀ w x₂ : Fin (m+1)}
    {avA avB : Finset ℤ} {f f' : Fin (l+1) → Fin (m+1)} {e e' : Fin l → C}
    (h0 : ((u t₀).val : ℤ) - x₀.val = d.val ∨ (x₀.val : ℤ) - (u t₀).val = d.val)
    (h1 : ((u a).val : ℤ) - w.val = d.val ∨ (w.val : ℤ) - (u a).val = d.val)
    (h2 : ((u a).val : ℤ) - x₂.val = t₂.val ∨ (x₂.val : ℤ) - (u a).val = t₂.val)
    (hf : f 0 = t₁ ∧ f (Fin.last l) = x₀ ∧ Tg (insert 0 avA) lo hi Δ f) (hf' : f' 0 = x₂ ∧ f' (Fin.last l) = w ∧ Tg (insert 0 avB) lo hi Δ f')
    (hAv : 2 * (t₁.val : ℤ) ∈ avA ∧ 2 * (x₀.val : ℤ) ∈ avA ∧ 2 * (w.val : ℤ) ∈ avA ∧ 2 * (x₂.val : ℤ) ∈ avA ∧ 2 * (d.val : ℤ) ∈ avA)
    (hAB : avA ⊆ avB) (hz : ∀ i < l, 2 * (ez f i : ℤ) ∈ avB) (hz' : ∀ i < l, abs ((ez f (i+1) : ℤ) - ez f i) ∈ avB)
    (n1 : x₀ ≠ w) (n2 : x₀ ≠ x₂) (n3 : w ≠ x₂) (ha : a ∈ G (2*l)) (haU : ¬ Uc a)
    (o1 : ((2 : Fin 3), d) ∈ Y \ X) (o2 : ((1 : Fin 3), x₀) ∈ Y \ X) (o3 : ((1 : Fin 3), w) ∈ Y \ X) (o4 : ((1 : Fin 3), x₂) ∈ Y \ X)
    (hb : bw u θ (fun j => G (0+j)) r f e ≠ 0) (hu : Use u (insert ((1 : Fin 3), t₁) Y) (X.erase ((1 : Fin 3), t₁)) Uc t₁ e)
    (hb' : bw u θ (fun j => G (l+j)) r f' e' ≠ 0) (hu' : Use u Y X Uc x₂ e') :
    sob u t₁ (fun _ => x₀) (fun _ _ => w) (fun _ => x₂) (d, a, e, e') ⊆ gav Y X Uc ∧
      (med u).Flex (sob u t₁ (fun _ => x₀) (fun _ _ => w) (fun _ => x₂) (d, a, e, e')).val ({pc t₀} + {lb t₁} + {ln t₂}) := by
  obtain ⟨tA, cA⟩ := near_path hb hf.2.2 hS.sep
  obtain ⟨tB, cB⟩ := near_path hb' hf'.2.2 hS.sep
  obtain ⟨f0, fl, _⟩ := hf
  obtain ⟨f0', fl', _⟩ := hf'
  have gA := bw_group hb
  have gB := bw_group hb'
  have iA := h.path_inj (i:=0) (by omega) hb
  have iB := h.path_inj (i:=l) (by omega) hb'
  have oA := (pw_ne hb).2
  have oB := (pw_ne hb').2
  have lA := (pw_ne hb).1
  have lB := (pw_ne hb').1
  subst f0 f0'
  have hρ : (0:ℤ) ≤ 4 * (l * r : ℕ) := by positivity
  -- labels and lengths differ from avoided values
  have labA {i : ℕ} (h3 : 1 ≤ i) (h4 : i < l) {v : Fin (m+1)} (hv : 2 * (v.val : ℤ) ∈ avA) : lab u (f 0) e i ≠ v := fun h5 => by
    have h6 := tA.labX i h3 h4 _ hv
    rw [h5, sub_self, abs_zero] at h6; omega
  have labB {i : ℕ} (h3 : 1 ≤ i) (h4 : i < l) {v : Fin (m+1)} (hv : 2 * (v.val : ℤ) ∈ avA) : lab u (f' 0) e' i ≠ v := fun h5 => by
    have h6 := tB.labX i h3 h4 _ (hAB hv)
    rw [h5, sub_self, abs_zero] at h6; omega
  have lenA (i : Fin l) : dst (lab u (f 0) e i) (u (e i)) ≠ d := fun h5 => by
    have h6 := tA.lenX i _ hAv.2.2.2.2
    rw [h5, sub_self, abs_zero] at h6; omega
  have lenB (i : Fin l) : dst (lab u (f' 0) e' i) (u (e' i)) ≠ d := fun h5 => by
    have h6 := tB.lenX i _ (hAB hAv.2.2.2.2)
    rw [h5, sub_self, abs_zero] at h6; omega
  have hu1 : Use u Y X Uc (f 0) e := hu.strip fun i h3 h4 => labA h3 h4 hAv.1
  -- outer objects do not occur on the paths
  have outA : Disjoint ({pc a, ln d, lb x₀, lb w, lb (f' 0)} : Finset (Md C m)) (pobj u (f 0) e) := by
    rw [disjoint_right]
    intro v hv hv'
    simp only [mem_insert, mem_singleton] at hv'
    rcases mem_union.1 hv with hv | hv
    · rcases mem_union.1 hv with hv | hv
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hv
        have h3 : e j = a := by simpa [pc, ln, lb] using hv'
        exact disjoint_left.1 (h.dis (2*l) (by omega) (0+j) (by omega)) (gA j) (h3 ▸ ha)
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hv
        exact lenA j (by simpa [pc, ln, lb] using hv')
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
      have h3 := (mem_filter.1 hj).2
      have h4 : lab u (f 0) e j = x₀ ∨ lab u (f 0) e j = w ∨ lab u (f 0) e j = f' 0 := by simpa [pc, ln, lb] using hv'
      rcases h4 with h4 | h4 | h4
      · exact labA h3 j.2 hAv.2.1 h4
      · exact labA h3 j.2 hAv.2.2.1 h4
      · exact labA h3 j.2 hAv.2.2.2.1 h4
  have outB : Disjoint ({pc a, ln d, lb x₀, lb w, lb (f' 0)} : Finset (Md C m)) (pobj u (f' 0) e') := by
    rw [disjoint_right]
    intro v hv hv'
    simp only [mem_insert, mem_singleton] at hv'
    rcases mem_union.1 hv with hv | hv
    · rcases mem_union.1 hv with hv | hv
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hv
        have h3 : e' j = a := by simpa [pc, ln, lb] using hv'
        exact disjoint_left.1 (h.dis (2*l) (by omega) (l+j) (by omega)) (gB j) (h3 ▸ ha)
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hv
        exact lenB j (by simpa [pc, ln, lb] using hv')
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
      have h3 := (mem_filter.1 hj).2
      have h4 : lab u (f' 0) e' j = x₀ ∨ lab u (f' 0) e' j = w ∨ lab u (f' 0) e' j = f' 0 := by simpa [pc, ln, lb] using hv'
      rcases h4 with h4 | h4 | h4
      · exact labB h3 j.2 hAv.2.1 h4
      · exact labB h3 j.2 hAv.2.2.1 h4
      · exact labB h3 j.2 hAv.2.2.2.1 h4
  have inAB : Disjoint (pobj u (f 0) e) (pobj u (f' 0) e') := by
    rw [disjoint_left]
    intro v hv hv'
    rcases mem_union.1 hv with hv | hv
    · rcases mem_union.1 hv with hv | hv
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hv
        rcases mem_union.1 hv' with hv' | hv'
        · rcases mem_union.1 hv' with hv' | hv'
          · obtain ⟨j', _, h3⟩ := mem_image.1 hv'
            have h4 : e' j' = e j := pc_inj h3
            exact disjoint_left.1 (h.dis (l+j') (by omega) (0+j) (by omega)) (gA j) (h4 ▸ gB j')
          · obtain ⟨j', _, h3⟩ := mem_image.1 hv'; simp [pc, ln] at h3
        · obtain ⟨j', _, h3⟩ := mem_image.1 hv'; simp [pc, lb] at h3
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hv
        rcases mem_union.1 hv' with hv' | hv'
        · rcases mem_union.1 hv' with hv' | hv'
          · obtain ⟨j', _, h3⟩ := mem_image.1 hv'; simp [pc, ln] at h3
          · obtain ⟨j', _, h3⟩ := mem_image.1 hv'
            have h4 := ln_inj h3
            have h5 := tB.lenX j' _ (hz' j j.2)
            rw [h4] at h5
            exact absurd (tA.len j) (not_le.2 h5)
        · obtain ⟨j', _, h3⟩ := mem_image.1 hv'; simp [ln, lb] at h3
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
      rcases mem_union.1 hv' with hv' | hv'
      · rcases mem_union.1 hv' with hv' | hv'
        · obtain ⟨j', _, h3⟩ := mem_image.1 hv'; simp [pc, lb] at h3
        · obtain ⟨j', _, h3⟩ := mem_image.1 hv'; simp [ln, lb] at h3
      · obtain ⟨j', hj', h3⟩ := mem_image.1 hv'
        have h4 := lb_inj h3
        have h5 := tB.labX j' (mem_filter.1 hj').2 j'.2 _ (hz j j.2)
        rw [h4] at h5
        exact absurd (tA.lab j j.2) (not_le.2 h5)
  constructor
  · refine union_subset (fun v hv => ?_) (union_subset hu1.sub hu'.sub)
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact gav_pc.2 haU
    · exact gav_ln.2 o1
    · exact gav_lb.2 o2
    · exact gav_lb.2 o3
    · exact gav_lb.2 o4
  · have hv := sob_val (u:=u) (y:=f 0) (x₀:=fun _ => x₀) (w:=fun _ _ => w) (x₂:=fun _ => f' 0) (x:=(d, a, e, e'))
      (pobj_val iA cA.inj cA.len) (pobj_val iB cB.inj cB.len) inAB (disjoint_union_right.2 ⟨outA, outB⟩) n1 n2 n3
    have hl0 : 0 < l := by have := hS.l3; omega
    unfold Obj.Flex
    rw [hv]
    refine absorb h0 h1 h2 (inside_start hl0 e) ?_ ?_ (inside_start hl0 e')
    · rw [← fl, ← lA]; exact inside_end hl0 e fun j => (oA j).1
    · rw [← fl', ← lB]; exact inside_end hl0 e' fun j => (oB j).1

end LargeTrees.Rows
