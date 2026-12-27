import LargeTrees.Rows.Medium.BaseLoads
import LargeTrees.Rows.Medium.CentreLoss
import LargeTrees.Rows.Medium.CompletionCharges
import LargeTrees.Rows.Medium.EditCosts
import LargeTrees.Rows.Medium.FillDeficits
import LargeTrees.Rows.Medium.Loads

/-!
# Loads after edits

`MEd`: the labels and lengths `X` differ little from the drawn numbers `G` at every depth, counted plainly and by copies, and few copies are
rejected. Then the loads inside the remaining objects are close to the loads of the draw.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

variable {C C' : Type} [Fintype C] [Fintype C'] {m J : ℕ} {u : C → Fin (m+1)} {ι : C' → C} {Uc : C → Prop} {q τ Z ρ ν ξ O : ℝ} {pd : ℕ → ℝ} {G X : Finset (Nm m)}

/-- All copies, with the labels and lengths in `X`. -/
def ME (X : Finset (Nm m)) : Finset (Md C m) := gav X ∅ fun _ => False

theorem ME_pc (c : C) : pc c ∈ ME X := gav_pc.2 not_false
theorem ME_lb {y : Fin (m+1)} : (lb y : Md C m) ∈ ME X ↔ ((1 : Fin 3), y) ∈ X := gav_lb.trans (by rw [sdiff_empty])
theorem ME_ln {d : Fin (m+1)} : (ln d : Md C m) ∈ ME X ↔ ((2 : Fin 3), d) ∈ X := gav_ln.trans (by rw [sdiff_empty])

/-- Edited labels and lengths. -/
def Vd (X G : Finset (Nm m)) : Finset (Nm m) := univ.filter fun v => v.1 ≠ 0 ∧ ¬ (v ∈ X ↔ v ∈ G)

theorem mem_Vd1 {y : Fin (m+1)} : ((1 : Fin 3), y) ∈ Vd X G ↔ ¬ (((1 : Fin 3), y) ∈ X ↔ ((1 : Fin 3), y) ∈ G) :=
  mem_filter.trans ⟨fun h => h.2.2, fun h => ⟨mem_univ _, show (1 : Fin 3) ≠ 0 by decide, h⟩⟩
theorem mem_Vd2 {y : Fin (m+1)} : ((2 : Fin 3), y) ∈ Vd X G ↔ ¬ (((2 : Fin 3), y) ∈ X ↔ ((2 : Fin 3), y) ∈ G) :=
  mem_filter.trans ⟨fun h => h.2.2, fun h => ⟨mem_univ _, show (2 : Fin 3) ≠ 0 by decide, h⟩⟩

/-- Few edits. -/
structure MEd (u : C → Fin (m+1)) (ι : C' → C) (J : ℕ) (ρ ν : ℝ) (G X : Finset (Nm m)) (Uc : C → Prop) : Prop where
  kept : Kept ι Uc
  pos : ∀ c, 1 ≤ (u (ι c)).val
  lab : ∀ y : Fin (m+1), ((1 : Fin 3), y) ∈ X → 1 ≤ y.val
  len : ∀ d : Fin (m+1), ((2 : Fin 3), d) ∈ X → 1 ≤ d.val ∧ d.val + J ≤ m
  few : ∀ k, J ≤ k → k ≤ m → (((Vd X G).filter fun v => dp v ≤ k).card : ℝ) ≤ ρ * k
  ch1 : ∀ y, ((1 : Fin 3), y) ∈ X → ∀ k, J ≤ k → k ≤ m → ((univ.filter fun c => ((2 : Fin 3), dst y (u c)) ∈ Vd X G ∧ m - (dst y (u c)).val ≤ k).card : ℝ) ≤ ρ * k
  chp : ∀ d : Fin (m+1), ((2 : Fin 3), d) ∈ X → d.val + J ≤ m → ((univ.filter fun c => (u c).val + d.val ≤ m ∧ ((1 : Fin 3), pl (u c) d) ∈ Vd X G).card : ℝ) ≤ ρ * (m - d.val : ℕ)
  chm : ∀ d : Fin (m+1), ((2 : Fin 3), d) ∈ X → d.val + J ≤ m → ((univ.filter fun c => d.val ≤ (u c).val ∧ ((1 : Fin 3), mi (u c) d) ∈ Vd X G).card : ℝ) ≤ ρ * (m - d.val : ℕ)
  ch3 : ∀ y, ((1 : Fin 3), y) ∈ X → ((univ.filter fun c => ok y (u c) ∧ ((1 : Fin 3), nxt y (u c)) ∈ Vd X G).card : ℝ) ≤ ρ * m
  rej : ((univ.filter Uc).card : ℝ) ≤ ν * m
  bal : Balanced ((med (fun c => u (ι c))).cnt (ME X).val)

/-! ### Sums over copies -/

theorem sum_occ (F : Nm m × Nm m × Nm m → ℝ) (hF : ∀ e, F e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) :
    ∑ e, ((univ.filter fun c => u c = e.1.2).card : ℝ) * F e = ∑ c, ∑ x, F (nr (u c) x) := by
  have h1 (e : Nm m × Nm m × Nm m) : ((univ.filter fun c => u c = e.1.2).card : ℝ) * F e = ∑ c, if u c = e.1.2 then F e else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  symm
  refine sum_of_injOn (fun x => nr (u c) x) (fun x _ x' _ h => ?_) (fun _ _ => mem_coe.2 (mem_univ _)) (fun e _ he => ?_) fun x _ => (if_pos rfl).symm
  · exact congrArg (fun e : Nm m × Nm m × Nm m => e.2.1.2) h
  · by_cases h2 : u c = e.1.2
    · rw [if_pos h2]
      refine Classical.byContradiction fun h3 => he ?_
      rw [row_nr (hF e h3), ← h2]
      exact ⟨_, mem_coe.2 (mem_univ _), rfl⟩
    · rw [if_neg h2]

theorem mem_tri_nr {a x : Fin (m+1)} {v : Nm m} : v ∈ tri (nr a x) ↔ v = (0, a) ∨ v = (1, x) ∨ v = (2, dst x a) := by simp [tri, nr]
theorem tri_nr1 {a x y : Fin (m+1)} : ((1 : Fin 3), y) ∈ tri (nr a x) ↔ x = y := by
  rw [mem_tri_nr]; simp [Prod.ext_iff, eq_comm]
theorem tri_nr2 {a x d : Fin (m+1)} : ((2 : Fin 3), d) ∈ tri (nr a x) ↔ dst x a = d := by
  rw [mem_tri_nr]; simp [Prod.ext_iff, eq_comm]

theorem Sm_nr1 {a x : Fin (m+1)} : Sm (1, x) (nr a x) ⊆ G ↔ ((2 : Fin 3), dst x a) ∈ G := by
  unfold Sm
  constructor
  · intro h
    exact h (mem_erase.2 ⟨by simp [nr], mem_erase.2 ⟨by simp, mem_tri_nr.2 (.inr (.inr rfl))⟩⟩)
  · intro h v hv
    obtain ⟨h1, h2⟩ := mem_erase.1 hv
    obtain ⟨h3, h4⟩ := mem_erase.1 h2
    rcases mem_tri_nr.1 h4 with rfl | rfl | rfl
    exacts [absurd rfl h1, absurd rfl h3, h]
theorem Sm_nr2 {a x : Fin (m+1)} : Sm (2, dst x a) (nr a x) ⊆ G ↔ ((1 : Fin 3), x) ∈ G := by
  unfold Sm
  constructor
  · intro h
    exact h (mem_erase.2 ⟨by simp [nr], mem_erase.2 ⟨by simp, mem_tri_nr.2 (.inr (.inl rfl))⟩⟩)
  · intro h v hv
    obtain ⟨h1, h2⟩ := mem_erase.1 hv
    obtain ⟨h3, h4⟩ := mem_erase.1 h2
    rcases mem_tri_nr.1 h4 with rfl | rfl | rfl
    exacts [absurd rfl h1, h, absurd rfl h3]

variable {w : Nm m × Nm m × Nm m → ℝ}

/-- Number of copies at a position. -/
def oc (u : C → Fin (m+1)) (a : Fin (m+1)) : ℝ := ((univ.filter fun c => u c = a).card : ℝ)

theorem TM_sum (hr : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) (s : Nm m) :
    TM w (oc u) s G = ∑ c, ∑ x, if Sm s (nr (u c) x) ⊆ G then (if s ∈ tri (nr (u c) x) ∧ nc (nr (u c) x) then w (nr (u c) x) else 0) else 0 := by
  rw [← sum_occ (u:=u) (fun e => if Sm s e ⊆ G then (if s ∈ tri e ∧ nc e then w e else 0) else 0) fun e he => hr e fun h => he (by simp [h])]
  exact sum_congr rfl fun e _ => by
    dsimp only
    split <;> simp [oc]

theorem TM_lb (hr : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) (y : Fin (m+1)) :
    TM w (oc u) (1, y) G = ∑ c, if ((2 : Fin 3), dst y (u c)) ∈ G ∧ nc (nr (u c) y) then w (nr (u c) y) else 0 := by
  rw [TM_sum hr]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single y (fun x _ hx => by simp [tri_nr1, hx]) (fun h => absurd (mem_univ _) h)]
  by_cases h1 : ((2 : Fin 3), dst y (u c)) ∈ G <;> by_cases h2 : nc (nr (u c) y) <;> simp [Sm_nr1, tri_nr1, h1, h2]

theorem TM_ln (hr : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) (d : Fin (m+1)) :
    TM w (oc u) (2, d) G = ∑ c, ∑ x, if dst x (u c) = d ∧ ((1 : Fin 3), x) ∈ G ∧ nc (nr (u c) x) then w (nr (u c) x) else 0 := by
  rw [TM_sum hr]
  refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
  by_cases h1 : dst x (u c) = d
  · subst h1
    by_cases h2 : ((1 : Fin 3), x) ∈ G <;> by_cases h3 : nc (nr (u c) x) <;> simp [Sm_nr2, tri_nr2, h2, h3]
  · rw [if_neg (fun h : ((2 : Fin 3), d) ∈ tri (nr (u c) x) ∧ _ => h1 (tri_nr2.1 h.1)), ite_self, if_neg fun h => h1 h.1]

theorem rw_ME {u' : C' → Fin (m+1)} {x : Fin (m+1)} {c : C'} :
    tri (rw' u' x c) ⊆ ME X ↔ ((1 : Fin 3), x) ∈ X ∧ ((2 : Fin 3), dst x (u' c)) ∈ X := by
  constructor
  · intro h; exact ⟨ME_lb.1 (h (mem_rw_lb.2 rfl)), ME_ln.1 (h (mem_rw_ln.2 rfl))⟩
  · intro h v hv
    simp only [rw', tri, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [ME_pc c, ME_lb.2 h.1, ME_ln.2 h.2]

theorem load_ME {u' : C' → Fin (m+1)} (hr : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) (s : Md C' m) :
    load tri (cut (wM w u') (ME X)) s = ∑ c, ∑ x, if s ∈ tri (rw' u' x c) ∧ ((1 : Fin 3), x) ∈ X ∧ ((2 : Fin 3), dst x (u' c)) ∈ X then w (nr (u' c) x) else 0 := by
  rw [load_eq]
  have h1 := sum_wM (u:=u') hr fun e => s ∈ tri e ∧ tri e ⊆ ME X
  refine Eq.trans (sum_congr rfl fun e _ => ?_) (h1.trans (sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_))
  · unfold cut
    by_cases h2 : s ∈ tri e <;> by_cases h3 : tri e ⊆ ME X <;> simp [h2, h3]
  · by_cases h2 : s ∈ tri (rw' u' x c) ∧ ((1 : Fin 3), x) ∈ X ∧ ((2 : Fin 3), dst x (u' c)) ∈ X
    · rw [if_pos h2, if_pos ⟨h2.1, rw_ME.2 h2.2⟩]; rfl
    · rw [if_neg h2, if_neg fun h => h2 ⟨h.1, rw_ME.1 h.2⟩]

theorem load_ME_lb (hk : Kept ι Uc) (hr : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) {y : Fin (m+1)} (hy : ((1 : Fin 3), y) ∈ X) :
    load tri (cut (wM w (fun c => u (ι c))) (ME X)) (lb y) = ∑ c, if ¬ Uc c ∧ ((2 : Fin 3), dst y (u c)) ∈ X then w (nr (u c) y) else 0 := by
  rw [load_ME hr]
  have h1 := hk.sum fun c => if ((2 : Fin 3), dst y (u c)) ∈ X then w (nr (u c) y) else 0
  refine Eq.trans (sum_congr rfl fun c _ => ?_) (h1.trans (sum_congr rfl fun c _ => ?_))
  · rw [sum_eq_single y (fun x _ hx => if_neg fun h => hx (mem_rw_lb.1 h.1)) (fun h => absurd (mem_univ _) h)]
    exact if_congr ⟨fun h => h.2.2, fun h => ⟨mem_rw_lb.2 rfl, hy, h⟩⟩ rfl rfl
  · by_cases h2 : Uc c <;> simp [h2]

theorem load_ME_ln (hk : Kept ι Uc) (hr : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) {d : Fin (m+1)} (hd : ((2 : Fin 3), d) ∈ X) :
    load tri (cut (wM w (fun c => u (ι c))) (ME X)) (ln d) =
      ∑ c, ∑ x, if ¬ Uc c ∧ dst x (u c) = d ∧ ((1 : Fin 3), x) ∈ X then w (nr (u c) x) else 0 := by
  rw [load_ME hr]
  have h1 := hk.sum fun c => ∑ x, if dst x (u c) = d ∧ ((1 : Fin 3), x) ∈ X then w (nr (u c) x) else 0
  refine Eq.trans (sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_) (h1.trans (sum_congr rfl fun c _ => ?_))
  · have h2 : ln d ∈ tri (rw' (fun c => u (ι c)) x c) ↔ dst x (u (ι c)) = d := mem_rw_ln
    refine if_congr ⟨fun h => ⟨h2.1 h.1, h.2.1⟩, fun h => ⟨h2.2 h.1, h.2, ?_⟩⟩ rfl rfl
    show ((2 : Fin 3), dst x (u (ι c))) ∈ X
    rw [h.1]; exact hd
  · by_cases h2 : Uc c <;> simp [h2]

theorem abs_ite_sub {a : ℝ} (ha : 0 ≤ a) {A B D : Prop} [Decidable A] [Decidable B] [Decidable D] (h : ¬ D → (A ↔ B)) :
    |(if A then a else 0) - (if B then a else 0)| ≤ if D then a else 0 := by
  by_cases hD : D
  · rw [if_pos hD]
    split <;> split <;> simp [abs_of_nonneg ha, ha]
  · rw [if_neg hD, if_congr (h hD) rfl rfl, sub_self, abs_zero]

/-- **Loads of labels.** -/
theorem MEd.load_lb (hE : MEd u ι J ρ ν G X Uc) (h : Cfg m J q τ Z pd) (hρ : 0 ≤ ρ) (hν : 0 ≤ ν) (hξ : 0 < ξ) (hJ : ξ*m ≤ J)
    (hO : ∀ w : Fin (m+1), ((univ.filter fun c => u c = w).card : ℝ) ≤ O) {y : Fin (m+1)} (hy : ((1 : Fin 3), y) ∈ X) :
    |load tri (cut (wM (wt m J q τ Z pd) (fun c => u (ι c))) (ME X)) (lb y) - TM (wt m J q τ Z pd) (oc u) (1, y) G| ≤ kq q τ ρ ν ξ O m := by
  have hr (e) (he : wt m J q τ Z pd e ≠ 0) := (lift_row he).1
  rw [load_ME_lb hE.kept hr hy, TM_lb hr, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => ?_).trans (h.cost_lb hρ hν hξ hJ hO hE.rej (hE.ch1 y hy)))
  refine abs_ite_sub (h.wt_bd hξ hJ _).1 fun h1 => ?_
  rw [mem_Vd2] at h1
  tauto

/-- **Loads of lengths.** -/
theorem MEd.load_ln (hE : MEd u ι J ρ ν G X Uc) (h : Cfg m J q τ Z pd) (hρ : 0 ≤ ρ) (hξ : 0 < ξ) (hJ : ξ*m ≤ J)
    (hO : ∀ w : Fin (m+1), ((univ.filter fun c => u c = w).card : ℝ) ≤ O) {d : Fin (m+1)} (hd : ((2 : Fin 3), d) ∈ X) :
    |load tri (cut (wM (wt m J q τ Z pd) (fun c => u (ι c))) (ME X)) (ln d) - TM (wt m J q τ Z pd) (oc u) (2, d) G| ≤ kq q τ ρ ν ξ O m := by
  have hr (e) (he : wt m J q τ Z pd e ≠ 0) := (lift_row he).1
  have hd' := (hE.len d hd).2
  rw [load_ME_ln hE.kept hr hd, TM_ln hr, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => ?_).trans (h.cost_ln hρ hξ hJ hO hE.rej (hE.chp d hd hd') (hE.chm d hd hd')))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine abs_ite_sub (h.wt_bd hξ hJ _).1 fun h1 => ?_
  rw [mem_Vd1] at h1
  tauto

/-- **Loads of copies.** -/
theorem MEd.load_pc (hE : MEd u ι J ρ ν G X Uc) (h : Cfg m J q τ Z pd) (hρ : 0 ≤ ρ) (hξ : 0 < ξ) (hJ : ξ*m ≤ J) (c : C') :
    load tri (cut (wM (wt m J q τ Z pd) (fun c => u (ι c))) (ME X)) (pc c) ≤ T (wt m J q τ Z pd) (0, u (ι c)) G +
      (2*((2/q^2 + 2/(q^2*τ^3*ξ))/m) + 4*ρ/q^2 + 8*ρ*(2/(q^2*τ^3))) := by
  have hr (e) (he : wt m J q τ Z pd e ≠ 0) := (lift_row he).1
  have h0 (e) := (h.wt_bd hξ hJ e).1
  have hb := h.bad (s:=(0, u (ι c))) (Δ:=Vd X G) (W:=∅) hρ hξ hJ hE.few
  rw [card_empty, Nat.cast_zero, mul_zero, add_zero] at hb
  refine le_trans ?_ (add_le_add_left hb _)
  rw [load_ME hr, sum_eq_single c (fun c' _ hc => sum_eq_zero fun x _ => if_neg fun h1 => hc (mem_rw_pc.1 h1.1)) (fun h => absurd (mem_univ _) h)]
  unfold T val
  rw [← sum_add_distrib]
  have hs (x : Fin (m+1)) : ((0 : Fin 3), u (ι c)) ∈ tri (nr (u (ι c)) x) := mem_tri_nr.2 (.inl rfl)
  let F (e : Nm m × Nm m × Nm m) : ℝ := (if (tri e).erase (0, u (ι c)) ⊆ G then (if ((0 : Fin 3), u (ι c)) ∈ tri e ∧ nc e then wt m J q τ Z pd e else 0) else 0) +
    if ((0 : Fin 3), u (ι c)) ∈ tri e ∧ (¬ nc e ∨ ∃ v ∈ Vd X G ∪ ∅, v ≠ (0, u (ι c)) ∧ v ∈ tri e) then wt m J q τ Z pd e else 0
  have hF (e) : 0 ≤ F e := add_nonneg (by split; split; exact h0 e; exact le_rfl; exact le_rfl) (by split; exact h0 e; exact le_rfl)
  calc _ ≤ ∑ x, F (nr (u (ι c)) x) := sum_le_sum fun x _ => ?_
    _ = ∑ e ∈ univ.image fun x => nr (u (ι c)) x, F e := (sum_image fun x _ x' _ h => congrArg (fun e : Nm m × Nm m × Nm m => e.2.1.2) h).symm
    _ ≤ ∑ e, F e := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hF e
  split
  · next h1 =>
      obtain ⟨-, h2, h3⟩ := h1
      have a1 : 0 ≤ if (tri (nr (u (ι c)) x)).erase (0, (u (ι c))) ⊆ G then (if ((0 : Fin 3), u (ι c)) ∈ tri (nr (u (ι c)) x) ∧ nc (nr (u (ι c)) x) then
        wt m J q τ Z pd (nr (u (ι c)) x) else 0) else 0 := by split; split; exact h0 _; exact le_rfl; exact le_rfl
      have a2 : 0 ≤ if ((0 : Fin 3), u (ι c)) ∈ tri (nr (u (ι c)) x) ∧ (¬ nc (nr (u (ι c)) x) ∨ ∃ v ∈ Vd X G ∪ ∅, v ≠ (0, (u (ι c))) ∧ v ∈ tri (nr (u (ι c)) x)) then
        wt m J q τ Z pd (nr (u (ι c)) x) else 0 := by split; exact h0 _; exact le_rfl
      dsimp only [F]
      by_cases h4 : ¬ nc (nr (u (ι c)) x) ∨ ∃ v ∈ Vd X G ∪ ∅, v ≠ (0, (u (ι c))) ∧ v ∈ tri (nr (u (ι c)) x)
      · rw [if_pos (show ((0 : Fin 3), u (ι c)) ∈ tri (nr (u (ι c)) x) ∧ (¬ nc (nr (u (ι c)) x) ∨ ∃ v ∈ Vd X G ∪ ∅, v ≠ (0, (u (ι c))) ∧ v ∈ tri (nr (u (ι c)) x))
          from ⟨hs x, h4⟩)]
        exact le_add_of_nonneg_left a1
      · push_neg at h4
        rw [if_pos (show (tri (nr (u (ι c)) x)).erase (0, (u (ι c))) ⊆ G from fun v hv => ?_), if_pos ⟨hs x, h4.1⟩]
        · exact le_add_of_nonneg_right a2
        · obtain ⟨h5, h6⟩ := mem_erase.1 hv
          have h7 : v ∉ Vd X G := fun h7 => h4.2 v (mem_union_left _ h7) h5 h6
          rcases mem_tri_nr.1 h6 with rfl | rfl | rfl
          · exact absurd rfl h5
          · rw [mem_Vd1, not_not] at h7; exact h7.1 h2
          · rw [mem_Vd2, not_not] at h7; exact h7.1 h3
  · exact hF _

end LargeTrees.Rows
