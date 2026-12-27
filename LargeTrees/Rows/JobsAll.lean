import LargeTrees.Rows.GadgetJobs
import LargeTrees.Rows.GadgetLower
import LargeTrees.Rows.Jobs

/-!
# Disjoint absorbers for all jobs: the statement
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C J : Type} [Fintype C] [Fintype J] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {p l r : ℕ}
  {ε c₀ c₁ c₂ τ cd ca β t₀ : ℝ} {X Y : Finset (Nm m)} {Uc : C → Prop} {lo hi Δ : ℤ}

omit [Fintype C] in
theorem vt_nonneg (hθ : ∀ c, 0 ≤ θ c) (a : C) : 0 ≤ vt θ G l u a := by unfold vt; split; exact hθ a; exact le_rfl

omit [Fintype C] in
theorem vt_le (hθ : ∀ c, 0 ≤ θ c) (a : C) : vt θ G l u a ≤ θ a := by unfold vt; split; exact le_rfl; exact hθ a

theorem sum_vt (hθ : ∀ c, 0 ≤ θ c) (h1 : ∑ a ∈ G (2*l), θ a = 1) : ∑ a, vt θ G l u a ≤ 1 := by
  rw [← h1, ← sum_subset (f:=vt θ G l u) (subset_univ (G (2*l))) fun a _ ha => if_neg fun h2 => ha h2.1]
  exact sum_le_sum fun a _ => vt_le hθ a

/-- Charges of the terminal labels and lengths of the jobs. -/
structure Charges (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (l : ℕ) (β : ℝ) (tl td : J → Fin (m+1)) : Prop where
  lab : ∀ v : Fin (m+1), ∑ T, ∑ c, (if (tl T).val + v.val = 2 * (u c).val then (if c ∈ G 0 then θ c else 0) else 0) ≤ β
  len : ∀ v : Fin (m+1), ∑ T, ∑ c, (if ok (tl T) (u c) then (if c ∈ G 0 then θ c else 0) * (if dst (tl T) (u c) = v then 1 else 0) else 0) ≤ 2 * β
  far : ∀ v : Fin (m+1), ∑ T, ∑ a, vt θ G l u a * dl (mi (u a) (td T)) v ≤ β

theorem sum_starts (y : J → Fin (m+1)) (g : Fin (m+1) → ℝ) : ∑ x, (∑ T, dl (y T) x) * g x = ∑ T, g (y T) := by
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun T _ => sum_dl_mul (y T) g

theorem Env.jobs {As : Finset (Nm m)} (hE : Env u θ G p l r ε c₀ lo hi Δ As Y X Uc c₁ c₂ τ) {tl td : J → Fin (m+1)}
    (hc : Charges u θ G l β tl td) (ht : ∀ c, θ c ≤ t₀) (ht0 : 0 ≤ t₀) (tc : J → C) :
    Jobs u (fk θ G u 0) (fk θ G u l) (vt θ G l u) θ (fun j => G (0+j)) (fun j => G (l+j)) (wd m) β t₀ l tl
      (fun T => xo (u (tc T))) (fun a => pl (u a)) (fun T a => mi (u a) (td T)) := by
  have h := hE.cen
  have hl := hE.lp
  have hl3 := hE.siz.l3
  have hθ := h.nn
  have hK (i j x c) : 0 ≤ fk θ G u i j x c := ker_nonneg hθ j x c
  have hK' (i j x c) : fk θ G u i j x c ≤ if c ∈ G (i+j) then θ c else 0 := ker_le hθ j x c
  have hv := vt_nonneg (G:=G) (l:=l) (u:=u) hθ
  have hsum := sum_vt (u:=u) hθ (h.one (2*l) (by omega))
  have hF (x) : 0 ≤ ∑ T, ∑ a, vt θ G l u a * dl (mi (u a) (td T)) x :=
    sum_nonneg fun T _ => sum_nonneg fun a _ => mul_nonneg (hv a) (dl_nonneg _ _)
  have g0 (x : Fin (m+1)) (c : C) : fk θ G u 0 0 x c ≤ if c ∈ G 0 then θ c else 0 := hK' 0 0 x c
  exact {
    nn₀ := hK 0
    nn₁ := hK l
    le₀ := hK' 0
    le₁ := hK' l
    one₀ := fun k hk => (h.one (0+k) (by omega)).le
    one₁ := fun k hk => (h.one (l+k) (by omega)).le
    th := fun c => ⟨hθ c, ht c⟩
    vt := fun a => ⟨hv a, (vt_le hθ a).trans (ht a)⟩
    sum := hsum
    t0 := ht0
    sp₀ := fun s t => h.up 0 l (by omega) (by omega) s t
    sp₁ := fun s t => h.up l l (by omega) (by omega) s t
    injx := fun T => xo_inj _
    injw := fun a ha => pl_inj ha
    ends := hc.far
    st₀ := {
      nn := fun x => sum_nonneg fun T _ => dl_nonneg _ _
      tot := by rw [sum_comm]; simp [sum_dl]
      toLab := fun y => by
        unfold adv
        rw [sum_starts tl fun x => ∑ c, if x.val + y.val = 2 * (u c).val then fk θ G u 0 0 x c else 0]
        refine (sum_le_sum fun T _ => sum_le_sum fun c _ => ?_).trans (hc.lab y)
        split
        · exact g0 _ _
        · exact le_rfl
      toLen := fun d => by
        rw [sum_starts tl fun x => ∑ c, if ok x (u c) then fk θ G u 0 0 x c * (if dst x (u c) = d then 1 else 0) else 0]
        refine (sum_le_sum fun T _ => sum_le_sum fun c _ => ?_).trans (hc.len d)
        split
        · exact mul_le_mul_of_nonneg_right (g0 _ _) (by split <;> norm_num)
        · exact le_rfl }
    st₁ := {
      nn := hF
      tot := by
        rw [sum_comm]
        refine (sum_le_sum (g:=fun _ : J => (1:ℝ)) fun T _ => ?_).trans (by simp)
        rw [sum_comm]
        refine (sum_le_sum fun a _ => ?_).trans hsum
        rw [← mul_sum, sum_dl, mul_one]
      toLab := fun y => adv_le (G:=G (l+0)) hθ (h.one (l+0) (by omega)).le (hK l 0) (hK' l 0) hF hc.far y
      toLen := fun d => by
        have hβ : 0 ≤ β := (hF 0).trans (hc.far 0)
        calc _ ≤ ∑ x, ∑ c, (if c ∈ G (l+0) then θ c else 0) *
              ((∑ T, ∑ a, vt θ G l u a * dl (mi (u a) (td T)) x) * (if dst x (u c) = d then 1 else 0)) := by
              refine sum_le_sum fun x _ => ?_
              rw [mul_sum]
              refine sum_le_sum fun c _ => ?_
              have h1 : (0:ℝ) ≤ if dst x (u c) = d then 1 else 0 := by split <;> norm_num
              have h2 : (0:ℝ) ≤ if c ∈ G (l+0) then θ c else 0 := by split; exact hθ c; exact le_rfl
              split
              · rw [mul_left_comm]
                exact mul_le_mul_of_nonneg_right (hK' l 0 x c) (mul_nonneg (hF x) h1)
              · rw [mul_zero]; exact mul_nonneg h2 (mul_nonneg (hF x) h1)
          _ = ∑ c, (if c ∈ G (l+0) then θ c else 0) *
              ∑ x, (∑ T, ∑ a, vt θ G l u a * dl (mi (u a) (td T)) x) * (if dst x (u c) = d then 1 else 0) := by
              rw [sum_comm]; exact sum_congr rfl fun c _ => by rw [mul_sum]
          _ ≤ ∑ c, (if c ∈ G (l+0) then θ c else 0) * (2 * β) := sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left (sum_dst_le hF hc.far (u c) d) (by split; exact hθ c; exact le_rfl)
          _ = 2 * β := by
              rw [← sum_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, h.one (l+0) (by omega), one_mul] } }

/-- **Disjoint absorbers for all jobs.** -/
theorem Env.absorbers {As : Finset (Nm m)} (hE : Env u θ G p l r ε c₀ lo hi Δ As Y X Uc c₁ c₂ τ) (hm : 1 ≤ m) {tc : J → C} {tl td : J → Fin (m+1)}
    (hj : ∀ T, JobOk u θ G l As Y X Uc τ cd ca (u (tc T)) (tl T) (td T)) (hcd : 0 < cd) (hca : 0 < ca)
    (hc : Charges u θ G l β tl td) (ht : ∀ c, θ c ≤ t₀) (ht0 : 0 ≤ t₀)
    (hs : ((5 + 6*l : ℕ) : ℝ) * ((Fintype.card J * (9 * t₀ + 27 / ((m+1 : ℕ) : ℝ)) + 9 * β + 6 * (l * (3 * β + Fintype.card J * t₀))) /
      (cd * ca * c₂^2)) ≤ 1/4) :
    ∃ s : J → Finset (Md C m), (∀ T, s T ⊆ gav Y X Uc ∧ (med u).Flex (s T).val ({pc (tc T)} + {lb (tl T)} + {ln (td T)}) ∧
      (s T).card ≤ 5 + 6*l) ∧ ∀ T T', T ≠ T' → Disjoint (s T) (s T') := by
  have h := hE.cen
  have hl3 := hE.siz.l3
  have hc2 := hE.c2
  let E (T : J) (d : Fin (m+1)) (a : C) (e : Fin l → C) : Prop :=
    bw u θ (fun j => G (0+j)) r (fA u l lo hi Δ (u (tc T)) (tl T) (td T) d a) e ≠ 0 ∧
      Use u (insert ((1 : Fin 3), tl T) Y) (X.erase ((1 : Fin 3), tl T)) Uc (tl T) e
  let E' (T : J) (d : Fin (m+1)) (a : C) (e : Fin l → C) : Prop :=
    bw u θ (fun j => G (l+j)) r (fB u l lo hi Δ (u (tc T)) (tl T) (td T) d a) e ≠ 0 ∧ Use u Y X Uc (mi (u a) (td T)) e
  have hsub (Av : Finset ℤ) : ({0} : Finset ℤ) ⊆ insert 0 Av := singleton_subset_iff.2 (mem_insert_self _ _)
  obtain ⟨f, hf, hd⟩ := (hE.jobs hc ht ht0 tc).choose
    (fun T x => x.1 ∈ dOk Y X (u (tc T)) (td T) ∧ aOk u Y X Uc (u (tc T)) (td T) x.1 x.2.1 ∧ E T x.1 x.2.1 x.2.2.1 ∧ E' T x.1 x.2.1 x.2.2.2)
    (Z:=cd * ca * c₂^2) (by positivity) (fun T => by
      refine (sum_allowed (u:=u) (K₀:=fk θ G u 0) (K₁:=fk θ G u l) (ϑ:=vt θ G l u) (W:=wd m) (y:=tl T) (x₀:=xo (u (tc T))) (w:=fun a => pl (u a))
        (x₂:=fun a => mi (u a) (td T)) (D:=dOk Y X (u (tc T)) (td T)) (A:=aOk u Y X Uc (u (tc T)) (td T)) (E:=E T) (E':=E' T)
        (vt_nonneg h.nn) (filter_subset _ _) (hj T).dlist (hj T).alist hca.le hc2.le (fun d hd a ha h0 => ?_) fun d hd a ha h0 => ?_).trans
        (le_of_eq (sum_congr rfl fun x _ => by dsimp only; congr))
      · obtain ⟨_, _, _, fa, _⟩ := aOk_facts hE hm (hj T).par (hj T).short hd h0
        exact (h.path_lower' (i:=0) (by omega) hE.lp hE.t0 hE.k₀ hE.sub (hj T).mem hE.tst hE.c12 fa.1 fa.2.1 ⟨fa.2.2.1.mono (hsub _), fa.2.2.2⟩ (hj T).tst
          (mem_filter.1 hd).2.2.1).trans (le_of_eq (sum_congr rfl fun e _ => by dsimp only [E]; congr))
      · obtain ⟨_, _, _, _, fb⟩ := aOk_facts hE hm (hj T).par (hj T).short hd h0
        exact (h.path_lower (i:=l) (by omega) hE.lp hE.t0 hE.k₁ hE.sub hE.tst hE.c12 fb.1 fb.2.1 ⟨fb.2.2.1.mono (hsub _), fb.2.2.2⟩ ha.2.2.1 ha.2.1).trans
          (le_of_eq (sum_congr rfl fun e _ => by dsimp only [E']; congr))) hs
  refine ⟨_, fun T => ?_, hd⟩
  obtain ⟨⟨hdT, haT, hET, hET'⟩, h0⟩ := hf T
  have hv : vt θ G l u (f T).2.1 ≠ 0 := fun h1 => h0 (by unfold fw; rw [h1, zero_mul, mul_zero, ite_self])
  obtain ⟨g1, g2, g3, fa, fb⟩ := aOk_facts hE hm (hj T).par (hj T).short hdT hv
  obtain ⟨hw, o1, o2, _⟩ := mem_filter.1 hdT
  have key := h.absorbs hE.siz (t₀:=tc T) (a:=(f T).2.1) (xo_spec (u (tc T)) hw) g1 g2 fa fb (by simp [avA]) subset_union_left
    (fun i hi' => mem_union_right _ (mem_union_left _ (mem_image.2 ⟨i, mem_range.2 hi', rfl⟩)))
    (fun i hi' => mem_union_right _ (mem_union_right _ (mem_image.2 ⟨i, mem_range.2 hi', rfl⟩)))
    haT.2.2.2.1 haT.2.2.2.2 g3 (vt_ne hv).1 haT.1 o1 o2 haT.2.1 haT.2.2.1 hET.1 hET.2 hET'.1 hET'.2
  exact ⟨key.1, key.2, card_sob _ _ _ _ _⟩

end LargeTrees.Rows
