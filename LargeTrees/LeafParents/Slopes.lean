import LargeTrees.LeafParents.Frame
import LargeTrees.Place.BulkSlopes
import LargeTrees.Struct.Forest

/-!
# Slopes of the bulk around a separator

`exists_slope`: tilts for contacts with private neighbours, or for leaf parents away from the separator.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows LargeTrees.Struct
open scoped Classical

namespace Frame
variable {m n H L : ℕ} {E : Env m H} {X Rz O : Finset (Fin (m+1))} {rep : Fin (m+1) → Fin (m+1)} {A : ℕ} {cl : Fin (m+1) → Bool}
  {D : Finset (Fin (m+1))} {μ : Fin (m+1) → Fin (m+1)} {T : Tilt n} {s b l J₁ : ℕ}

theorem dg_le (v : Fin (m+1)) : (slab E X Rz O rep cl D μ T s b l J₁).dg E v ≤ E.G.degree v := by
  unfold Slab.dg
  rw [← card_biUnion fun k _ k' _ hk => disjoint_left.2 fun a ha ha' => ?_, ← card_neighborFinset_eq_degree]
  · refine le_trans (card_le_card fun a ha => ?_) (card_image_le (s:=E.G.neighborFinset v) (f:=fun u => s(v, u)))
    obtain ⟨k, _, h1⟩ := mem_biUnion.1 ha
    obtain ⟨h2, h3⟩ := mem_filter.1 h1
    induction a using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨h4, _⟩ := Fam.mem_internal.1 h2
      rcases Sym2.mem_iff.1 h3 with rfl | rfl
      · exact mem_image.2 ⟨j, (mem_neighborFinset _ _ _).2 h4, rfl⟩
      · exact mem_image.2 ⟨i, (mem_neighborFinset _ _ _).2 h4.symm, Sym2.eq_swap⟩
  · have h1 := (mem_filter.1 ha).1
    have h2 := (mem_filter.1 ha').1
    induction a using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨_, h3, _⟩ := Fam.mem_internal.1 h1
      obtain ⟨_, h3', _⟩ := Fam.mem_internal.1 h2
      exact hk (Subtype.ext ((mem_Z.1 h3).2.symm.trans (mem_Z.1 h3').2))

variable (h : Frame E X Rz O rep L A)
include h

theorem dg_ge {v : Fin (m+1)} (hv : v ∈ Blk E X Rz O rep) (hn : ∀ u, E.G.Adj v u → u ∈ Blk E X Rz O rep) :
    E.G.degree v ≤ (slab E X Rz O rep cl D μ T s b l J₁).dg E v := by
  let k : {k // k ∈ (Blk E X Rz O rep).image rep} := ⟨rep v, mem_image_of_mem _ hv⟩
  refine le_trans ?_ (single_le_sum (f:=fun k => ((internal E.G ((slab E X Rz O rep cl D μ T s b l J₁).Z k)).filter fun a => v ∈ a).card)
    (fun _ _ => Nat.zero_le _) (mem_univ k))
  rw [← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (fun u => s(v, u)) (fun u hu => ?_) fun u _ u' _ he => ?_
  · have h1 := (mem_neighborFinset _ _ _).1 (mem_coe.1 hu)
    have h2 := hn u h1
    exact mem_coe.2 (mem_filter.2 ⟨Fam.mem_internal.2 ⟨h1, mem_Z.2 ⟨hv, rfl⟩, mem_Z.2 ⟨h2, (h.same hv h2 h1).symm⟩⟩, Sym2.mem_mk_left _ _⟩)
  · rcases Sym2.eq_iff.1 he with ⟨_, h1⟩ | ⟨h1, h2⟩
    · exact h1
    · exact h2.trans h1

theorem nbs_empty {v : Fin (m+1)} (hv : v ∈ Blk E X Rz O rep) (h1 : ∀ y ∈ X, ¬ E.G.Adj v y) : E.nbs v = ∅ :=
  eq_empty_of_forall_not_mem fun y hy => by
    obtain ⟨h2, h3⟩ := mem_filter.1 hy
    exact h1 y (h.nb hv h2 h3) h3

/-- **Tilts with a prescribed slope.** -/
theorem exists_slope (hD : ∀ v ∈ D, v ∈ Blk E X Rz O rep ∧ v ∉ E.PI ∧ μ v ∈ Blk E X Rz O rep ∧ (∀ u ∈ Rz, ¬ E.G.Adj v u) ∧
      (∀ y ∈ X, ¬ E.G.Adj (μ v) y) ∧ E.G.Adj v (μ v)) (hD0 : 0 < D.card) {σ e : ℝ} (hσ : 0 ≤ σ) (hσe : 2*σ*m ≤ e*D.card) (he : e ≤ 1/100) (hn : 0 < n)
    (hm : 0 < m) (mode : (∀ v ∈ D, ∃ y ∈ X, E.G.Adj v y) ∨ ∀ v ∈ D, (∀ y ∈ X, ¬ E.G.Adj v y) ∧ 2 ≤ E.G.degree v ∧ E.G.degree (μ v) = 1) :
    ∃ (T : Tilt n) (ε₁ ε₂ : ℕ → ℝ), Slope T ε₁ e ∧ Slope T.partner ε₂ e ∧ ∀ {s b l J₁ w J₀ s₀ : ℕ},
      (slab E X Rz O rep cl D μ T s b l J₁).Good E w L A J₀ s₀ e ε₁ ε₂ → ∀ d, d + A < n →
      |(slab E X Rz O rep cl D μ T s b l J₁).tot E w ε₁ ε₂ 0 d - (slab E X Rz O rep cl D μ T s b l J₁).Mo E + σ*m*(1 - 2*d/m)| ≤
        σ*m*((2*A + 4*w + 4)/n) := by
  have D0 : (0:ℝ) < D.card := by exact_mod_cast hD0
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have e0 : 0 ≤ e := by
    by_contra h1
    have h2 := mul_neg_of_neg_of_pos (not_le.1 h1) D0
    have h3 := mul_nonneg hσ m0.le
    linarith only [hσe, h2, h3]
  rcases mode with md | md
  · obtain ⟨c, hc⟩ : ∃ c, c = σ*m/D.card := ⟨_, rfl⟩
    have c0 : 0 ≤ c := by rw [hc]; positivity
    have cD : c*D.card = σ*m := by rw [hc, div_mul_cancel₀ _ D0.ne']
    have c1 : |c| ≤ e := by
      rw [abs_of_nonneg c0, hc, div_le_iff₀ D0]
      have := mul_nonneg hσ m0.le
      linarith only [hσe, this]
    obtain ⟨T, h1, h2⟩ := exists_lin hn c1 he
    refine ⟨T, _, _, h1, h2, fun {s b l J₁ w J₀ s₀} hS d hd => ?_⟩
    have h3 := hS.lin_tot c0 (fun v hv => ?_) hd
    · change |_ - _ + c*D.card*_| ≤ c*D.card*_ at h3
      rwa [cD] at h3
    · obtain ⟨g1, g2, g3, _, g5, _⟩ := hD v hv
      obtain ⟨y, hy, ha⟩ := md v hv
      refine ⟨⟨⟨rep v, mem_image_of_mem _ g1⟩, mem_Z.2 ⟨g1, rfl⟩⟩, le_antisymm (h.nbs_le g1) (card_pos.2 ⟨y, mem_filter.2 ⟨h.xy hy, ha⟩⟩),
        h.nbs_empty g3 g5⟩
  · obtain ⟨Sg, hS'⟩ : ∃ Sg : ℝ, Sg = ∑ v ∈ D, ((E.G.degree v : ℝ) - 1) := ⟨_, rfl⟩
    have S1 : (D.card : ℝ) ≤ Sg := by
      rw [hS', card_eq_sum_ones]; push_cast
      refine sum_le_sum fun v hv => ?_
      have : (2:ℝ) ≤ E.G.degree v := by exact_mod_cast (md v hv).2.1
      linarith only [this]
    have S0 := D0.trans_le S1
    obtain ⟨c, hc⟩ : ∃ c, c = 2*σ*m/Sg := ⟨_, rfl⟩
    have c0 : 0 ≤ c := by rw [hc]; positivity
    have cD : c*Sg = 2*σ*m := by rw [hc, div_mul_cancel₀ _ S0.ne']
    have c1 : |c| ≤ e := by
      rw [abs_of_nonneg c0, hc, div_le_iff₀ S0]
      exact hσe.trans (mul_le_mul_of_nonneg_left S1 e0)
    obtain ⟨T, h1, h2⟩ := exists_tent hn c1 he
    refine ⟨T, _, _, h1, h2, fun {s b l J₁ w J₀ s₀} hS d hd => ?_⟩
    have h30 := hS.tent_tot hn (fun v hv => ?_) d
    · have dgv (v) (hv : v ∈ D) : (slab E X Rz O rep cl D μ T s b l J₁).dg E v = E.G.degree v := by
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hD v hv
        refine le_antisymm (dg_le v) (h.dg_ge g1 fun u hu => h.nbr g1 hu (fun h4 => (md v hv).1 u h4 hu) (fun h4 => g4 u h4 hu) fun h4 => g2 ?_)
        rw [h.pen.only u h4 v hu.symm]; exact mem_image_of_mem _ h4
      have dgm (v) (hv : v ∈ D) : (slab E X Rz O rep cl D μ T s b l J₁).dg E (μ v) = 1 := by
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hD v hv
        refine le_antisymm ((dg_le _).trans (md v hv).2.2.le) ?_
        refine (md v hv).2.2.ge.trans (h.dg_ge g3 fun u hu => ?_)
        rw [show u = v from Classical.byContradiction fun hne => by
          have := two_le_degree hu g6.symm hne; have := (md v hv).2.2; omega]
        exact g1
      have h4 : ∑ v ∈ D, (((slab E X Rz O rep cl D μ T s b l J₁).dg E v : ℝ) - (slab E X Rz O rep cl D μ T s b l J₁).dg E (μ v)) = Sg := by
        rw [hS']; exact sum_congr rfl fun v hv => by rw [dgv v hv, dgm v hv, Nat.cast_one]
      have h3 : (slab E X Rz O rep cl D μ T s b l J₁).tot E w (tent n c) (tent n (-c)) 0 d = (slab E X Rz O rep cl D μ T s b l J₁).Mo E +
          c*(1 - 4*(((n-d)/2 : ℕ):ℝ)/n)/2*Sg := by rw [← h4]; exact h30
      have hw := hS.hw
      have hmn := hS.hn
      have h5 := Slab.tent_err hn (by omega) hmn hw hm (d:=d) (by omega)
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 - 4*(((n-d)/2 : ℕ):ℝ)/n := ⟨_, rfl⟩
      rw [← hx] at h3 h5
      have h6 : (slab E X Rz O rep cl D μ T s b l J₁).tot E w (tent n c) (tent n (-c)) 0 d - (slab E X Rz O rep cl D μ T s b l J₁).Mo E +
          σ*m*(1 - 2*d/m) = σ*m*(x + (1 - 2*d/m)) := by
        have h7 : c*x/2*Sg = σ*m*x := by linear_combination x/2*cD
        rw [h3, h7]; ring
      rw [h6, abs_mul, abs_of_nonneg (mul_nonneg hσ m0.le)]
      refine mul_le_mul_of_nonneg_left (h5.trans (div_le_div_of_nonneg_right ?_ n0.le)) (mul_nonneg hσ m0.le)
      have : (0:ℝ) ≤ A := Nat.cast_nonneg _
      linarith only [this]
    · obtain ⟨g1, g2, g3, _, g5, _⟩ := hD v hv
      exact ⟨h.nbs_empty g1 (md v hv).1, h.nbs_empty g3 g5⟩

end Frame
end LargeTrees.Place
