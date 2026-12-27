import LargeTrees.Rows.Medium.PathsAfterEdits
import LargeTrees.Rows.Medium.RemoveSmallSet
import LargeTrees.Rows.Medium.TypicalDraw

/-!
# Loads, floors and lists after edits
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

variable {C C' : Type} [Fintype C] [Fintype C'] {m J l p' r : ℕ} {u : C → Fin (m+1)} {ι : C' → C} {Uc : C → Prop} {ρ ν ξ q τ K cl c₁ ε c₀ O γ : ℝ}
  {pd : ℕ → ℝ} {p : Nm m → ℝ} {θ : C → ℝ} {Gc : ℕ → Finset C} {lo hi Δ : ℤ} {G X : Finset (Nm m)}

/-- **Fit after edits.** -/
theorem MEd.fit (hE : MEd u ι J ρ ν G X Uc) (hT : Typ m J q τ K pd p u θ Gc l p' r lo hi Δ cl c₁ ε c₀ O G) (hC : Cfg m J q τ (1 + (2*K+5)*τ^2) pd)
    (hρ : 0 ≤ ρ) (hν : 0 ≤ ν) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hJ : ξ * m ≤ J) (hJ' : 10 * J ≤ m) (hk : kq q τ ρ ν ξ O m ≤ τ^2)
    (hk' : 2*((2/q^2 + 2/(q^2*τ^3*ξ))/m) + 4*ρ/q^2 + 8*ρ*(2/(q^2*τ^3)) ≤ τ^2) (hcl : 0 < cl) (h1 : 8 * ρ ≤ cl) (h2 : 4 * ν ≤ cl * ξ) (hγ : 40 * γ ≤ cl) :
    Fit (fun c => u (ι c)) (wt m J q τ (1 + (2*K+5)*τ^2) pd) (ME X) J γ 6 (2/q^2 + 2/(q^2*τ^3*ξ)) (τ/(4*q^2)) ((10*K+25)*τ^2) ((22*K+55)*τ^2) := by
  have hτ := sq_nonneg τ
  have hO : ∀ w : Fin (m+1), ((univ.filter fun c => u c = w).card : ℝ) ≤ O := hT.load.occ
  have hln : ∀ d : Fin (m+1), ((2 : Fin 3), d) ∈ X → d.val + J ≤ m := fun d hd => (hE.len d hd).2
  have lb1 {y : Fin (m+1)} (hy : ((1 : Fin 3), y) ∈ X) := abs_le.1 (hE.load_lb hC hρ hν hξ hJ hO hy)
  have ln1 {d : Fin (m+1)} (hd : ((2 : Fin 3), d) ∈ X) := abs_le.1 (hE.load_ln hC hρ hξ hJ hO hd)
  obtain ⟨f1, f2, f3, f4, f5⟩ := (hE.lists hT.list hρ hξ1 hJ hJ' hcl.le h1 h2).fit hE.pos hln Subset.rfl hC.m1 (by positivity) (show 20 * γ ≤ cl/2 by linarith only [hγ])
  constructor
  · exact fun e => (hC.wt_bd hξ hJ e).1
  · exact fun e => (hC.wt_bd hξ hJ e).2
  · exact fun e he => (lift_row he).1
  · intro e he
    obtain ⟨h3, h4⟩ := mem_rowsM.1 he
    obtain ⟨x, c, rfl⟩ := row_form h3
    have h5 := Eo_lb.1 (h4 (mem_rw_lb.2 rfl))
    have h6 := Eo_ln.1 (h4 (mem_rw_ln.2 rfl))
    obtain ⟨h7, h8⟩ := hE.len _ h6.1
    have h9 : Adm m J (u (ι c)).val x.val := ⟨hE.pos c, hE.lab x h5, h7, h8⟩
    show _ ≤ wt m J q τ (1 + (2*K+5)*τ^2) pd (nr (u (ι c)) x)
    rw [wt_nr, if_pos h9]
    linarith only [(hC.un_bd h9).1, hC.no_nn h9]
  · exact fun d hd => hln d (ME_ln.1 hd)
  · intro s hs
    rcases s with c | y | d
    · have h3 := hE.load_pc hC hρ hξ hJ c
      have h4 := hT.up (0, u (ι c))
      exact h3.trans (by linarith only [h4, hk', hτ])
    · have h3 := (lb1 (ME_lb.1 hs)).2
      have h4 := hT.load.up (1, y) (show (1 : Fin 3) ≠ 0 by decide)
      exact show load tri _ (lb y) ≤ 1 by linarith only [h3, h4, hk, hτ]
    · have h3 := (ln1 (ME_ln.1 hs)).2
      have h4 := hT.load.up (2, d) (show (2 : Fin 3) ≠ 0 by decide)
      exact show load tri _ (ln d) ≤ 1 by linarith only [h3, h4, hk, hτ]
  · intro d hd
    have hd' := ME_ln.1 hd
    have h3 := (ln1 hd').1
    have h4 := hT.load.lo d.val (hE.len d hd').1 (hln d hd')
    rw [show (ob 2 d.val : Nm m) = (2, d) from ob_eta ((2 : Fin 3), d)] at h4
    linarith only [h3, h4, hk]
  · intro d
    refine le_trans ?_ (hT.edge d)
    let F (c : C) : ℝ := ∑ y : Fin (m+1), if dst y (u c) = d ∧ 1 ≤ y.val then 1 - EL (wt m J q τ (1 + (2*K+5)*τ^2) pd) p (1, y) + 3*τ^2 else 0
    have hδ (y : Fin (m+1)) : 0 ≤ 1 - EL (wt m J q τ (1 + (2*K+5)*τ^2) pd) p (1, y) + 3*τ^2 := by
      have h3 := hT.load.mean (1, y) (show (1 : Fin 3) ≠ 0 by decide)
      have h4 := hT.load.up (1, y) (show (1 : Fin 3) ≠ 0 by decide)
      linarith only [h3, h4, hτ]
    have hF (c) : 0 ≤ F c := sum_nonneg fun y _ => by split; exact hδ y; exact le_rfl
    calc _ ≤ ∑ c : C', F (ι c) := by
          refine sum_le_sum fun c _ => sum_le_sum fun y _ => ?_
          by_cases h3 : dst y (u (ι c)) = d
          · rw [if_pos h3]
            by_cases h4 : (lb y : Md C' m) ∈ Eo (ME X)
            · have h5 := Eo_lb.1 h4
              rw [if_pos h4, if_pos ⟨h3, hE.lab y h5⟩]
              have h6 := (lb1 h5).1
              have h7 := hT.load.mean (1, y) (show (1 : Fin 3) ≠ 0 by decide)
              linarith only [h6, h7, hk]
            · rw [if_neg h4]; split; exact hδ y; exact le_rfl
          · rw [if_neg h3, if_neg fun h => h3 h.1]
      _ = ∑ c, if ¬ Uc c then F c else 0 := hE.kept.sum F
      _ ≤ ∑ c, F c := sum_le_sum fun c _ => by split; exact le_rfl; exact hF c
  · intro k hk
    refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn ι (fun c hc => ?_) hE.kept.inj.injOn)) (hT.mass k hk)
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hc)).2⟩)
  · exact f1
  · exact f2
  · exact fun d d' hd hd' _ => f3 d d' hd hd'
  · exact f4
  · exact f5
  · exact hE.bal

/-- Paths and lists after edits, in the form needed for the tiling. -/
structure Rdy (u' : C' → Fin (m+1)) (θ' : C' → ℝ) (G' : ℕ → Finset C') (l p' r : ℕ) (lo hi Δ : ℤ) (E : Finset (Md C' m)) (ε' c₀' c' g t : ℝ) : Prop where
  cen : Centres u' θ' G' (2*l+1) p' l r ε' c₀'
  k₀ : Keeps u' θ' (fun j => G' (0+j)) l r lo hi Δ c' (nv (Eo E)) (nv (Eo E))
  k₁ : Keeps u' θ' (fun j => G' (l+j)) l r lo hi Δ c' (nv (Eo E)) (nv (Eo E))
  long : LongLists u' θ' G' l E g
  le : ∀ c, θ' c ≤ t

theorem Keeps.weaken {u : C → Fin (m+1)} {G : ℕ → Finset C} {As Y : Finset (Nm m)} {a b : ℝ} (h : Keeps u θ G l r lo hi Δ a As Y) (hab : b ≤ a) : Keeps u θ G l r lo hi Δ b As Y :=
  fun f hf h1 h2 => hab.trans (h f hf h1 h2)

theorem MEd.ready {ν' t₀ t g : ℝ} (hE : MEd u ι J ρ ν G X Uc) (hT : Typ m J q τ K pd p u θ Gc l p' r lo hi Δ cl c₁ ε c₀ O G) (hm : 1 ≤ m) (hρ : 0 ≤ ρ) (hν : 0 ≤ ν)
    (hξ1 : ξ ≤ 1) (hJ : ξ * m ≤ J) (hJ' : 10 * J ≤ m) (hcl : 0 < cl) (h1 : 8 * ρ ≤ cl) (h2 : 4 * ν ≤ cl * ξ) (hl : 2 * p' ≤ l) (hl1 : 1 ≤ l)
    (hθ : ∀ c, θ c ≤ t₀) (ht₀ : 0 ≤ t₀) (hbig : ∀ c ∈ Gc (2*l), t / m ≤ θ c) (ht : 0 ≤ t) (hν' : ν * m * t₀ ≤ ν') (hν1 : ν' ≤ 1/2) (hν2 : 5/6 ≤ (1 - ν')^(2*l+1))
    (hc1 : l * (6*((2*ρ + ν) * m * t₀)) ≤ c₁/4) (hc2 : 2*(l * (9*ε)) ≤ c₁/4) (g1 : g ≤ cl/2 * ξ) (g2 : g ≤ cl/2 * t) (g3 : g ≤ (cl/2)^2) :
    ∃ c₀', Rdy (fun c => u (ι c)) (fun c => rs θ Gc Uc (2*l+1) (ι c)) (kg Gc ι) l p' r lo hi Δ (ME X) ((1 - ν')⁻¹ * ε) c₀' (c₁/2) g (2*t₀) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hν0 : 0 ≤ ν' := le_trans (by positivity) hν'
  have hlt : ν' < 1 := by linarith only [hν1]
  have hrj (j : ℕ) (_ : j < 2*l+1) : rj θ Gc Uc j ≤ ν' := (hE.rejected hT.cen.nn hθ ht₀ j).trans hν'
  have hrj0 (j : ℕ) : 0 ≤ rj θ Gc Uc j := sum_nonneg fun c _ => by split; exact hT.cen.nn c; exact le_rfl
  have hrs := rs_le (Uc:=Uc) hT.cen.nn hT.cen.dis hrj hlt
  have hinv : (1 - ν')⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith only [hν1]) two_pos]; linarith only [hν1]
  have hln : ∀ d : Fin (m+1), ((2 : Fin 3), d) ∈ X → d.val + J ≤ m := fun d hd => (hE.len d hd).2
  have hJm : J ≤ m := by omega
  have hs : ν * m * t₀ < 1 := hν'.trans_lt hlt
  refine ⟨_, hT.cen.drop hE.kept hT.upp hl hν0 hrj hlt hν2, ?_, ?_, ?_, fun c => ?_⟩
  · exact (hE.keeps hT.cen (i:=0) (by omega) hl hl1 hJm hρ hν hθ ht₀ hs hT.k₀).weaken (by linarith only [hc1, hc2])
  · exact (hE.keeps hT.cen (i:=l) (by omega) hl hl1 hJm hρ hν hθ ht₀ hs hT.k₁).weaken (by linarith only [hc1, hc2])
  · refine (hE.lists hT.list hρ hξ1 hJ hJ' hcl.le h1 h2).long hE.pos hln Subset.rfl hm (by positivity) hJ hξ1 ht (fun c => (hrs _).1) (fun a ha => ?_) g1 g2 g3
    have h3 := (mem_filter.1 ha).2
    refine ⟨mem_filter.2 ⟨mem_univ _, h3⟩, (hbig _ h3).trans ?_⟩
    rw [rs_eq hT.cen.dis (by omega) h3]
    have h4 := hrj (2*l) (by omega)
    exact le_div_self (hT.cen.nn _) (by linarith only [h4, hlt]) (by linarith only [hrj0 (2*l)])
  · exact (hrs _).2.trans (mul_le_mul hinv (hθ _) (hT.cen.nn _) two_pos.le)

end LargeTrees.Rows
