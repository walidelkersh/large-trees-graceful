import LargeTrees.LeafParents.Constants
import LargeTrees.LeafParents.OmittedClasses
import LargeTrees.Struct.Limit

/-!
# Common part of the two cases

`Starting`: a start with reserved rooms on a labelled separator. `core_one`: such a start gives a `Site`.
`Provider`: starts exist for all large indices, with constants in the right order. `Tilts`: linearly many tilted pairs.
`core`: with both, some tree of the sequence is graceful.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function LargeTrees.Struct Filter
open scoped Classical

/-- A start with reserved rooms on the labelled separator `X, f`. -/
structure Starting {m : ℕ} {Cx Vx ρt : Type} [Fintype Cx] [DecidableEq Cx] (G : SimpleGraph (Fin (m+1))) (X : Finset (Fin (m+1)))
    (f : Fin (m+1) → Fin (m+1)) (V₀ : Finset (Fin (m+1))) (good : Fin (m+1) → Prop) (Rz Y₀ : Finset (Fin (m+1)))
    (f₀ : Fin (m+1) → Fin (m+1)) (rm : Fin (m+1) → ρt) (Rr : Finset (Fin (m+1))) (nb : Fin (m+1) → Fin (m+1))
    (e : Cx → Vx → Fin (m+1)) (cr : Cx → ρt) (Tx : Type) [Fintype Tx] (w L r A J₀ Jc C lam : ℕ) (q₂ β ρ ρS γ η K₀ : ℝ) : Prop where
  xy : X ⊆ Y₀
  eq : ∀ y ∈ X, f₀ y = f y
  base : Valid G Y₀ f₀
  zero : ∃ v ∈ Y₀, (f₀ v).val = 0
  lab : ∀ y ∈ Y₀, (f₀ y).val < J₀ ∨ m < (f₀ y).val + J₀
  len : ∀ d ∈ lengths G Y₀ f₀, d ≤ A ∨ m < d + J₀
  cov : ∀ d, 1 ≤ d → d ≤ m → m < d + Jc → d ∈ lengths G Y₀ f₀
  yz : ∀ y ∈ Y₀, y ∉ X → y ∈ Rz ∧ ∀ u, G.Adj y u → u ∈ Rz ∨ u ∈ X
  zx : ∀ v ∈ Rz, v ∉ X
  zs : ∀ v ∈ Rz, (previous G Rzᶜ v).card ≤ 1
  v0 : ∀ v ∈ V₀, v ∉ Rz
  hl : Halls G Y₀ X Rz rm Rr nb e cr
  z1 : β*m ≤ Rz.card
  z2 : (Rz.card : ℝ) ≤ ρ*m
  y0 : (Y₀.card : ℝ) ≤ ρS*m
  jc : (Jc : ℝ) ≤ ρS*m
  j0 : (J₀ : ℝ) ≤ Jc + η*m
  eC : (C : ℝ) ≤ Jc + η*m
  el : (lam : ℝ) ≤ η*m
  rep' : ∀ d, d ≤ m → m < 2*d → d ∉ lengths G Y₀ f₀ → γ*m ≤ ((Rr.filter fun r =>
    ∃ x : Fin (m+1), 1 ≤ x.val ∧ x ∉ Y₀.image f₀ ∧ distLabel x (f₀ r) = d).card : ℝ)
  cx0 : 0 < Fintype.card Cx
  cx1 : Fintype.card Cx ≤ m
  cx2 : (m : ℝ) ≤ K₀*Fintype.card Cx
  cg : ∀ c a, ∀ y ∈ X, G.Adj (e c a) y → good y
  ends : ∀ (H : ℕ) (E : Env m H), E.G = G → E.Y₀ = Y₀ → E.f₀ = f₀ → E.C.q ≤ q₂ → E.Good J₀ A →
    (∀ c a, e c a ∉ E.Λ ∧ e c a ∉ E.PI) → (∀ c a, ∀ y ∈ X, G.Adj (e c a) y → ¬ E.cov (e c a) y → E.C.B ≤ (E.f₀ y).val) →
    (∀ v j, E.ct v = some j → ∃ y ∈ X, G.Adj v y) → EndsFor E e Tx w L r A J₀ C lam β

theorem Starting.up {m w L r A J₀ Jc C lam : ℕ} {Cx Vx ρt Tx : Type} [Fintype Cx] [DecidableEq Cx] [Fintype Tx] {G : SimpleGraph (Fin (m+1))}
    {X V₀ Rz Y₀ Rr : Finset (Fin (m+1))} {f f₀ nb : Fin (m+1) → Fin (m+1)} {good : Fin (m+1) → Prop} {rm : Fin (m+1) → ρt}
    {e : Cx → Vx → Fin (m+1)} {cr : Cx → ρt} {q₂ β ρ ρS γ η η' K₀ : ℝ}
    (h : Starting G X f V₀ good Rz Y₀ f₀ rm Rr nb e cr Tx w L r A J₀ Jc C lam q₂ β ρ ρS γ η' K₀) (hη : η' ≤ η) :
    Starting G X f V₀ good Rz Y₀ f₀ rm Rr nb e cr Tx w L r A J₀ Jc C lam q₂ β ρ ρS γ η K₀ := by
  have h1 := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α:=ℝ) m)
  exact { h with j0 := by linarith only [h.j0, h1], eC := by linarith only [h.eC, h1], el := by linarith only [h.el, h1] }

section one
variable {m H L r B Δ w A J₀ Jc C lam Ah : ℕ} {Cx Vx ρt Tx : Type} [Fintype Cx] [DecidableEq Cx] [Fintype Tx] {G : SimpleGraph (Fin (m+1))}
  {X HD V₀ Pool Rz Y₀ Rr D₀ : Finset (Fin (m+1))} {f f₀ rep lf nb μ : Fin (m+1) → Fin (m+1)} {hub : Fin H → Fin (m+1)} {rm : Fin (m+1) → ρt}
  {e : Cx → Vx → Fin (m+1)} {cr : Cx → ρt} {dep : Bool} {q θ ν ν' q₂ d β ρ ρR ρS γ η η' K₀ κ ε ι : ℝ}

set_option maxHeartbeats 800000 in
/-- **A start gives a site.** -/
theorem core_one (ht : G.IsTree) (hm : 2 ≤ m) (xs : Sealed G X) (cut : Cut G X L rep) (hf : Valid G X f) (hHD : HD ⊆ X)
    (xA : ∀ y ∈ X, (f y).val ≤ A ∧ Even (f y).val) (hubX : ∀ i, hub i ∈ X) (hubA : ∀ i, (f (hub i)).val ≤ Ah) (H0 : 0 < H)
    (hV : ∀ v ∈ V₀, v ∉ X) (hV1 : V₀.card ≤ 1) (hV2 : (∃ v ∈ V₀, Even (G.degree v)) ∨ ∀ v ∉ X, ¬ Even (G.degree v))
    (hS : Starting G X f V₀ (fun y => (∃ i, hub i = y) ∨ (B ≤ (f y).val ∧ (G.degree y : ℝ) < ν'*m)) Rz Y₀ f₀ rm Rr nb e cr Tx w L r A J₀ Jc C lam q₂ β ρ ρS γ η K₀)
    (hl : ∀ v ∈ Pool, G.Adj v (lf v) ∧ G.degree (lf v) = 1)
    (hd : dep = true → ∃ i, (f (hub i)).val = 0 ∧ ∀ v ∈ Pool, G.Adj v (hub i))
    (hι : dep = false → ∀ y, ((Pool.filter fun v => G.Adj v y).card : ℝ) ≤ ι*m)
    (hB : 0 < B) (hq : 0 < q) (hq1 : q ≤ 1/300) (hq2 : q ≤ q₂) (hθ : 0 < θ) (hθ1 : (H+1)*θ ≤ q)
    (hbad : ((∑ v ∈ BadS G X f hub B (ν'*m), G.degree v : ℕ) : ℝ) ≤ 2*κ*m) (hom : (1 + 2*κ*m)*L ≤ η'*m)
    (hη : η' ≤ η) (hνν : ν' ≤ ν) (ν0 : 0 ≤ ν) (hρ : ρ ≤ ρR) (xc : (X.card : ℝ) ≤ η'*m) (ac : (A : ℝ) ≤ η*m)
    (hmass : ((∑ v ∈ univ.filter (fun v => v ∉ HD ∧ Δ < G.degree v), G.degree v : ℕ) : ℝ) ≤ ε/32*m) (hP : ε*m ≤ Pool.card)
    (e1 : η' ≤ ε/32) (e2 : ρ ≤ ε/32) (e3 : H*ι ≤ ε/32) (e4 : q*((Δ*Δ+Δ+1 : ℕ) : ℝ) ≤ ε/4) (e0 : 0 ≤ ε)
    (d0 : d*m ≤ D₀.card) (dx : ∀ v ∈ D₀, v ∉ X ∧ μ v ∉ X ∧ G.Adj v (μ v) ∧ ∀ y ∈ X, ¬ G.Adj (μ v) y)
    (di : Set.InjOn μ (D₀ : Set (Fin (m+1))))
    (mode : (∀ v ∈ D₀, ∃ y ∈ X, G.Adj v y) ∨ ∀ v ∈ D₀, (∀ y ∈ X, ¬ G.Adj v y) ∧ 2 ≤ G.degree v ∧ G.degree (μ v) = 1) :
    ∃ (E : Env m H) (O : Finset (Fin (m+1))), E.G = G ∧ E.C.B = B ∧ E.C.q = q ∧ E.C.θ = θ ∧ (∀ j, E.C.a j ≤ Ah) ∧
      Site E X Rz O rep L A rm Rr nb e cr D₀ μ Tx w r J₀ Jc C lam d β ρR ρS γ η ν K₀ := by
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨O, o1, o2, o3⟩ := exists_omit cut V₀ f hub B (ν'*m)
  have o4 : ((Omt X O rep).card : ℝ) ≤ η'*m := by
    refine le_trans ?_ hom
    have h1 : ((Omt X O rep).card : ℝ) ≤ (V₀.card + (∑ v ∈ BadS G X f hub B (ν'*m), G.degree v : ℕ))*L := by exact_mod_cast o1
    refine h1.trans (mul_le_mul_of_nonneg_right (add_le_add (by exact_mod_cast hV1) hbad) (Nat.cast_nonneg _))
  -- candidates
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin (m+1) → Prop, Q = fun v => dep = false → ∀ j, ¬ G.Adj v (hub j) := ⟨_, rfl⟩
  have c1 := cand_count (Rz:=Rz) (O:=O) (rep:=rep) (Δ:=Δ) (Q:=Q) hl hHD
  have c2 : ((Pool.filter fun v => ¬ Q v).card : ℝ) ≤ ε/32*m := by
    rcases Bool.eq_false_or_eq_true dep with hdep | hdep
    · have h1 : (Pool.filter fun v => ¬ Q v) = ∅ := filter_eq_empty_iff.2 fun v _ h1 => h1 (by
        rw [hQ]; intro h2; rw [hdep] at h2; exact absurd h2 (by simp))
      rw [h1, card_empty, Nat.cast_zero]; positivity
    · have h1 : (Pool.filter fun v => ¬ Q v) ⊆ univ.biUnion fun j => Pool.filter fun v => G.Adj v (hub j) := fun v hv => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hv
        have h3 : ∃ j, G.Adj v (hub j) := Classical.byContradiction fun h3 => h2 (by rw [hQ]; exact fun _ j h4 => h3 ⟨j, h4⟩)
        obtain ⟨j, h3⟩ := h3
        exact mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨h1, h3⟩⟩
      have h2 : ((Pool.filter fun v => ¬ Q v).card : ℝ) ≤ ∑ j : Fin H, ((Pool.filter fun v => G.Adj v (hub j)).card : ℝ) := by
        exact_mod_cast (card_le_card h1).trans card_biUnion_le
      refine h2.trans ((sum_le_sum fun j _ => hι hdep (hub j)).trans ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right e3 m0.le
  have c3 : ⌊q*m⌋₊*(Δ*Δ+Δ+1) ≤ (Cand G Pool X Rz O rep lf Δ Q).card := by
    have h1 : (Pool.card : ℝ) ≤ (Cand G Pool X Rz O rep lf Δ Q).card + 2*X.card + 2*Rz.card + (Omt X O rep).card +
      2*(∑ v ∈ univ.filter (fun v => v ∉ HD ∧ Δ < G.degree v), G.degree v : ℕ) + (Pool.filter fun v => ¬ Q v).card := by exact_mod_cast c1
    have h2 : ((⌊q*m⌋₊*(Δ*Δ+Δ+1) : ℕ) : ℝ) ≤ q*((Δ*Δ+Δ+1 : ℕ) : ℝ)*m := by
      rw [Nat.cast_mul]
      have h3 := mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ q*m by positivity)) (Nat.cast_nonneg (α:=ℝ) (Δ*Δ+Δ+1))
      linarith only [h3]
    have h3 := mul_le_mul_of_nonneg_right e4 m0.le
    have h4 := mul_le_mul_of_nonneg_right e1 m0.le
    have h5 := mul_le_mul_of_nonneg_right e2 m0.le
    have h6 := hS.z2
    have h7 : 0 ≤ ε*m := by positivity
    have h8 : ((⌊q*m⌋₊*(Δ*Δ+Δ+1) : ℕ) : ℝ) ≤ (Cand G Pool X Rz O rep lf Δ Q).card := by
      linarith only [h1, h2, h3, h4, h5, h6, h7, c2, o4, xc, hmass, hP]
    exact_mod_cast h8
  obtain ⟨E, eG, eY, ef, eB, eq, eθ, ea, hF, eΛ, ecov, ect⟩ := exists_env ht hm (L:=L) (A:=A) (f₀:=f₀) (Y₀:=Y₀) xs cut hS.xy ⟨_, hubX ⟨0, H0⟩⟩
    (fun y hy => by rw [hS.eq y hy]; exact (xA y hy).1) hS.yz hS.zx hS.zs hubX hB hq hq1 hθ hθ1
    (fun v h1 h2 y hy h3 => by rw [hS.eq y hy]; exact (o3 v h1 h2 y hy h3).imp_right And.left) hl
    (fun h => by obtain ⟨i, h1, h2⟩ := hd h; exact ⟨i, by rw [hS.eq _ (hubX i)]; exact h1, h2⟩) (hQ ▸ c3)
  subst eG; subst eY; subst ef
  refine ⟨E, O, rfl, eB, eq, eθ, fun j => by rw [ea, hS.eq _ (hubX j)]; exact hubA j, ?_⟩
  have good : E.Good J₀ A :=
  { base := hS.base
    sub₀ := fun y hy => mem_compl.2 fun h1 => (hF.lx y h1).2 (hF.yz y hy (hF.lx y h1).1).1
    zero := hS.zero
    par₀ := fun v hv h1 => (hF.px v hv).2.1 (hF.yz _ h1 (hF.px v hv).1).1
    lab := hS.lab
    len := hS.len }
  have cz (c a) : e c a ∈ Rz := (hS.hl.cz c a).1
  have cc : ∀ c a, ∀ y ∈ X, E.G.Adj (e c a) y → ¬ E.cov (e c a) y → E.C.B ≤ (E.f₀ y).val := fun c a y hy h1 h2 => by
    rcases hS.cg c a y hy h1 with ⟨i, rfl⟩ | h3
    · exact (h2 (ecov _ (hS.zx _ (cz c a)) i h1)).elim
    · rw [eB, hS.eq y hy]; exact h3.1
  exact
  { F := hF
    hl := hS.hl
    good := good
    cov := hS.cov
    xc := xc.trans (mul_le_mul_of_nonneg_right hη m0.le)
    oc := o4.trans (mul_le_mul_of_nonneg_right hη m0.le)
    ac := ac
    z1 := hS.z1
    z2 := hS.z2.trans (mul_le_mul_of_nonneg_right hρ m0.le)
    l1 := by rw [eΛ, eq]; linarith only [Nat.lt_floor_add_one (q*m)]
    l2 := by rw [eΛ, eq]; exact Nat.floor_le (by positivity)
    y0 := hS.y0
    jc := hS.jc
    j0 := hS.j0
    d0 := d0
    dx := dx
    di := di
    mode := mode
    sp := fun y hy => by
      by_cases h1 : ∃ v, E.G.Adj v y ∧ (v ∈ Blk E X Rz O rep ∨ ∃ c a, e c a = v) ∧ ¬ E.cov v y
      · obtain ⟨v, h1, h2, h3⟩ := h1
        have h4 : (E.G.degree y : ℝ) < ν'*m := by
          have h5 : (∃ i, hub i = y) ∨ (E.G.degree y : ℝ) < ν'*m := by
            rcases h2 with h2 | ⟨c, a, rfl⟩
            · obtain ⟨h4, _, _, h5⟩ := Frame.mem_blk.1 h2
              exact (o3 v h4 h5 y hy h1).imp_right And.right
            · exact (hS.cg c a y hy h1).imp_right And.right
          rcases h5 with ⟨i, rfl⟩ | h5
          · refine (h3 (ecov v ?_ i h1)).elim
            rcases h2 with h2 | ⟨c, a, rfl⟩
            · exact (Frame.mem_blk.1 h2).1
            · exact hS.zx _ (cz c a)
          · exact h5
        refine le_trans ?_ (h4.le.trans (mul_le_mul_of_nonneg_right hνν m0.le))
        rw [← card_neighborFinset_eq_degree]
        refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
        obtain ⟨_, h5, _⟩ := mem_filter.1 hu
        exact (mem_neighborFinset _ _ _).2 h5.symm
      · rw [filter_eq_empty_iff.2 fun v _ h2 => h1 ⟨v, h2⟩, card_empty, Nat.cast_zero]; positivity
    rep' := hS.rep'
    par := by
      rcases hV2 with ⟨v, h1, h2⟩ | h1
      · exact .inl ⟨v, h2, hV v h1, hS.v0 v h1, o2 v h1⟩
      · exact .inr ⟨fun v _ h2 => Classical.byContradiction fun h3 => h1 v h3 h2, fun y hy => by rw [hS.eq y hy]; exact (xA y hy).2⟩
    cx0 := hS.cx0
    cx1 := hS.cx1
    cx2 := hS.cx2
    ends := hS.ends H E rfl rfl rfl (eq.le.trans hq2) good (fun c a => ⟨fun h1 => (hF.lx _ h1).2 (cz c a), fun h1 =>
      (Frame.mem_blk.1 (hF.pi_blk h1)).2.1 (cz c a)⟩) cc fun v j h1 => (ect v j h1).2
    eC := hS.eC
    el := hS.el }
end one

/-- Linearly many tilted pairs for every small separator. -/
def Tilts (𝒰 : Ultrafilter ℕ) (M : ℕ → ℕ) (G : ∀ j, SimpleGraph (Fin (M j+1))) (HD : ∀ j, Finset (Fin (M j+1))) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in 𝒰, ∀ X, HD j ⊆ X → Sealed (G j) X → (X.card : ℝ) ≤ δ*M j →
    ∃ (D₀ : Finset (Fin (M j+1))) (μ : Fin (M j+1) → Fin (M j+1)), d*M j ≤ D₀.card ∧
      (∀ v ∈ D₀, v ∉ X ∧ μ v ∉ X ∧ (G j).Adj v (μ v) ∧ ∀ y ∈ X, ¬ (G j).Adj (μ v) y) ∧ Set.InjOn μ (D₀ : Set (Fin (M j+1))) ∧
      ((∀ v ∈ D₀, ∃ y ∈ X, (G j).Adj v y) ∨ ∀ v ∈ D₀, (∀ y ∈ X, ¬ (G j).Adj v y) ∧ 2 ≤ (G j).degree v ∧ (G j).degree (μ v) = 1)

/-- Starts exist, with constants in the right order. `zz` gets label zero when `dep` holds. -/
def Provider (𝒰 : Ultrafilter ℕ) (M : ℕ → ℕ) (G : ∀ j, SimpleGraph (Fin (M j+1))) (HD : ∀ j, Finset (Fin (M j+1))) (dep : Bool)
    (zz : ∀ j, Fin (M j+1)) : Prop :=
  ∃ q₂ : ℝ, 0 < q₂ ∧ ∃ (Tx Vx : Type) (_ : Fintype Tx) (L₀ r₀ : ℕ), ∀ ρ : ℝ, 0 < ρ → ∃ β K₀ : ℝ, 0 < β ∧ β ≤ ρ ∧ 0 < K₀ ∧
    ∀ ρS : ℝ, 0 < ρS → ∃ γ : ℝ, 0 < γ ∧ ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ H₀ : ℕ, 0 < H₀ → ∃ Ah : ℕ,
    ∀ L ≥ L₀, ∀ r ≥ r₀, (L+1)^2 ≤ r → ∀ w ≥ 100, ∀ᶠ j in 𝒰, ∀ (hub : Fin H₀ → Fin (M j+1)) (T : Finset (Fin (M j+1))),
      HD j ⊆ T → (T.card : ℝ) ≤ δ*M j → ∃ (X : Finset (Fin (M j+1))) (f : Fin (M j+1) → Fin (M j+1)) (A : ℕ) (hub' : Fin (H₀+1) → Fin (M j+1)),
        T ⊆ X ∧ Sealed (G j) X ∧ Valid (G j) X f ∧ (X.card : ℝ) ≤ η*M j ∧ (∀ y ∈ X, (f y).val ≤ A ∧ Even (f y).val) ∧ (A : ℝ) ≤ η*M j ∧
        (∀ i, ∃ i', hub' i' = hub i) ∧ (∀ i, hub' i ∈ X ∧ (f (hub' i)).val ≤ Ah) ∧
        (dep = true → ∃ i, hub' i = zz j ∧ (f (zz j)).val = 0) ∧
        ∀ (V₀ : Finset (Fin (M j+1))) (good : Fin (M j+1) → Prop), V₀.card ≤ 1 → (∀ v ∈ V₀, v ∉ X) → (∀ i, good (hub' i)) →
          ((∑ y ∈ X.filter (fun y => ¬ good y), (G j).degree y : ℕ) : ℝ) ≤ δ*M j →
          ∃ (Cx ρt : Type) (_ : Fintype Cx) (_ : DecidableEq Cx) (Rz Y₀ : Finset (Fin (M j+1))) (f₀ : Fin (M j+1) → Fin (M j+1))
            (rm : Fin (M j+1) → ρt) (Rr : Finset (Fin (M j+1))) (nb : Fin (M j+1) → Fin (M j+1)) (e : Cx → Vx → Fin (M j+1)) (cr : Cx → ρt)
            (J₀ Jc C lam : ℕ), Starting (G j) X f V₀ good Rz Y₀ f₀ rm Rr nb e cr Tx w L r A J₀ Jc C lam q₂ β ρ ρS γ η K₀

theorem exists_enum {α : Type} [Nonempty α] {S : Finset α} {k : ℕ} (h : S.card ≤ k) : ∃ g : Fin k → α, ∀ v ∈ S, ∃ i, g i = v := by
  let a : α := Classical.arbitrary α
  refine ⟨fun i => if h : i.val < S.card then (S.equivFin.symm ⟨i, h⟩).1 else a, fun v hv => ⟨⟨(S.equivFin ⟨v, hv⟩).val, (S.equivFin ⟨v, hv⟩).isLt.trans_le h⟩, ?_⟩⟩
  simp

set_option maxHeartbeats 1600000 in
/-- **Common part of the parent theorem.** -/
theorem core {𝒰 : Ultrafilter ℕ} {M : ℕ → ℕ} {G : ∀ j, SimpleGraph (Fin (M j+1))} {HD : ∀ j, Finset (Fin (M j+1))} (h : Tame 𝒰 M G HD)
    {Pool : ∀ j, Finset (Fin (M j+1))} {ε : ℝ} (ε0 : 0 < ε) (hP : ∀ j, Pool j ⊆ LP (G j)) (hPε : ∀ᶠ j in 𝒰, ε*M j ≤ (Pool j).card)
    {dep : Bool} {zz : ∀ j, Fin (M j+1)} (hd : dep = true → ∀ j, ∀ v ∈ Pool j, (G j).Adj v (zz j))
    (hι : dep = false → ∀ ι : ℝ, 0 < ι → ∀ᶠ j in 𝒰, ∀ y, (((Pool j).filter fun v => (G j).Adj v y).card : ℝ) ≤ ι*M j)
    (hT : Tilts 𝒰 M G HD) (hS : Provider 𝒰 M G HD dep zz) : ∃ j, Graceful (G j) := by
  obtain ⟨d', d0', δ₁, δ10, T1⟩ := hT
  obtain ⟨q₂, q20, Tx, Vx, _, L₀, r₀, P1⟩ := hS
  obtain ⟨d, hd0, hd1, hdd⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d ≤ d' := ⟨min d' 1, lt_min d0' one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨Δ, hΔ⟩ := h.ui (ε/32) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((Δ*Δ+Δ+1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact_mod_cast Nat.succ_pos _
  obtain ⟨q, q0, q1, qd, qq, qε⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1/300 ∧ q ≤ d/64 ∧ q ≤ q₂ ∧ q*c ≤ ε/4 := by
    refine ⟨min (1/300) (min (d/64) (min q₂ (ε/4/c))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    rw [← le_div_iff₀ c0]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ρR, R0, S1⟩ := site_graceful q0 q1 hd0 hd1 qd
  obtain ⟨ρ, ρ0, ρ1, ρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρR ∧ ρ ≤ ε/32 := ⟨min ρR (ε/32), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨β, K₀, β0, βρ, K0, P2⟩ := P1 ρ ρ0
  obtain ⟨ρS, ρS0, S2⟩ := S1 β β0 (βρ.trans ρ1)
  obtain ⟨γ, γ0, P3⟩ := P2 ρS ρS0
  obtain ⟨η, η0, S3⟩ := S2 γ γ0
  obtain ⟨η', η0', η1, η2, η3⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ η' ≤ ε/32 ∧ η' ≤ δ₁ := ⟨min η (min (ε/32) δ₁), by positivity, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨δ, δ0, P4⟩ := P3 η' η0'
  obtain ⟨L, L1, L2⟩ : ∃ L : ℕ, L₀ ≤ L ∧ 4/δ ≤ L := by
    obtain ⟨N, hN⟩ := exists_nat_ge (4/δ)
    exact ⟨max L₀ N, le_max_left _ _, hN.trans (by exact_mod_cast le_max_right _ _)⟩
  have L0 : (0:ℝ) < L := lt_of_lt_of_le (by positivity) L2
  obtain ⟨r, r1, r2⟩ : ∃ r : ℕ, r₀ ≤ r ∧ (L+1)^2 ≤ r := ⟨max r₀ ((L+1)^2), le_max_left _ _, le_max_right _ _⟩
  have r3 : 1 ≤ r := (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans r2
  obtain ⟨κ, κ0, κ1, κ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ δ/2 ∧ κ*L ≤ η'/4 := by
    refine ⟨min (δ/2) (η'/4/L), by positivity, min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ L0]; exact min_le_right _ _
  obtain ⟨ν₀, ν00, gap⟩ := exists_gap h.tree h.pos κ0
  obtain ⟨H₀, H1, H2⟩ : ∃ H₀ : ℕ, 0 < H₀ ∧ 2/ν₀ ≤ H₀ := by
    obtain ⟨N, hN⟩ := exists_nat_ge (2/ν₀)
    exact ⟨N+1, Nat.succ_pos _, hN.trans (by exact_mod_cast Nat.le_succ _)⟩
  obtain ⟨Ah, P5⟩ := P4 H₀ H1
  obtain ⟨B, θ, ν, B0, θ0, hθ, ν0, w, m₀, w1, S4⟩ := S3 (Fintype.card Tx) L r (H₀+1) Ah K₀ r3 K0
  have B0' : (0:ℝ) < B := by exact_mod_cast B0
  obtain ⟨ν', ν0', ν1, ν2⟩ : ∃ ν' : ℝ, 0 < ν' ∧ ν' ≤ ν ∧ B*ν' ≤ κ := by
    refine ⟨min ν (κ/B), by positivity, min_le_left _ _, ?_⟩
    rw [mul_comm, ← le_div_iff₀ B0']; exact min_le_right _ _
  obtain ⟨ι, ι0, ι1⟩ : ∃ ι : ℝ, 0 < ι ∧ ((H₀+1 : ℕ) : ℝ)*ι ≤ ε/32 := by
    refine ⟨ε/32/((H₀+1 : ℕ) : ℝ), by positivity, le_of_eq ?_⟩
    field_simp; ring
  have hι' : ∀ᶠ j in 𝒰, dep = false → ∀ y, (((Pool j).filter fun v => (G j).Adj v y).card : ℝ) ≤ ι*M j := by
    rcases Bool.eq_false_or_eq_true dep with hdep | hdep
    · exact Eventually.of_forall fun j h1 => by rw [hdep] at h1; exact absurd h1 (by simp)
    · exact (hι hdep ι ι0).mono fun j h1 _ => h1
  have ev : ∀ᶠ j in 𝒰, Graceful (G j) := by
    filter_upwards [P5 L L1 r r1 r2 w w1, gap ν' ν0', T1, h.few (δ/2) (by positivity), hΔ, hPε, hι', h.lim (max m₀ 2), h.big (4*L/η')] with j
      a1 a2 a3 a4 a5 a6 a7 a8 a9
    have ht := h.tree j
    have m2 : 2 ≤ M j := (le_max_right _ _).trans a8
    have m0 := h.mpos j
    have m1 : (1:ℝ) ≤ M j := by exact_mod_cast h.pos j
    -- hubs
    have deg2 : ((∑ v, (G j).degree v : ℕ) : ℝ) = 2*M j := by
      have h1 := ht.card_edgeFinset
      rw [Fintype.card_fin] at h1
      have h2 := (G j).sum_degrees_eq_twice_card_edges
      have h3 : ∑ v, (G j).degree v = 2*M j := by omega
      exact_mod_cast h3
    have hub0 : (univ.filter fun v => ν₀*M j ≤ (G j).degree v).card ≤ H₀ := by
      have h1 : ((univ.filter fun v => ν₀*M j ≤ (G j).degree v).card : ℝ)*(ν₀*M j) ≤ 2*M j := by
        rw [← deg2, ← nsmul_eq_mul]
        push_cast
        refine (card_nsmul_le_sum _ (fun v => ((G j).degree v : ℝ)) _ fun v hv => (mem_filter.1 hv).2).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      have h2 : ((univ.filter fun v => ν₀*M j ≤ (G j).degree v).card : ℝ) ≤ 2/ν₀ := by
        rw [le_div_iff₀ ν00]
        refine le_of_mul_le_mul_right ?_ m0
        linarith only [h1]
      exact_mod_cast h2.trans H2
    obtain ⟨hub, hub1⟩ := exists_enum hub0
    -- separator
    obtain ⟨S₀, rep, s1, s2⟩ := exists_cut ht L
    have hTc : ((HD j ∪ S₀).card : ℝ) ≤ δ*M j := by
      have h1 : ((HD j ∪ S₀).card : ℝ) ≤ (HD j).card + S₀.card := by exact_mod_cast card_union_le _ _
      have h2 : (S₀.card : ℝ)*L ≤ M j + 1 := by exact_mod_cast s1
      have h3 : (S₀.card : ℝ)*(4/δ) ≤ 2*M j := (mul_le_mul_of_nonneg_left L2 (Nat.cast_nonneg _)).trans (by linarith only [h2, m1])
      have h4 : (S₀.card : ℝ) ≤ δ/2*M j := by
        have h5 : (S₀.card : ℝ)*(4/δ)*(δ/4) = S₀.card := by field_simp
        have h6 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ δ/4 by positivity)
        linarith only [h5, h6]
      linarith only [h1, h4, a4]
    obtain ⟨X, f, A, hub', x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ := a1 hub (HD j ∪ S₀) subset_union_left hTc
    have cut := s2.mono (subset_union_right.trans x1)
    have hHD := subset_union_left.trans x1
    -- an even vertex outside
    obtain ⟨V₀, v1, v2, v3⟩ : ∃ V₀ : Finset (Fin (M j+1)), V₀.card ≤ 1 ∧ (∀ v ∈ V₀, v ∉ X) ∧
        ((∃ v ∈ V₀, Even ((G j).degree v)) ∨ ∀ v ∉ X, ¬ Even ((G j).degree v)) := by
      by_cases h1 : ∃ v ∉ X, Even ((G j).degree v)
      · obtain ⟨v, h1, h2⟩ := h1
        exact ⟨{v}, (card_singleton v).le, fun u hu => by rw [mem_singleton.1 hu]; exact h1, .inl ⟨v, mem_singleton_self v, h2⟩⟩
      · push_neg at h1
        exact ⟨∅, by simp, by simp, .inr h1⟩
    have hbad : ((∑ v ∈ BadS (G j) X f hub' B (ν'*M j), (G j).degree v : ℕ) : ℝ) ≤ 2*κ*M j := by
      refine (bad_sum x3.inj (by positivity) (κ:=κ*M j) (le_trans ?_ a2)).trans ?_
      · refine Nat.cast_le.2 (sum_le_sum_of_subset fun v hv => ?_)
        obtain ⟨_, h1, h2⟩ := mem_filter.1 hv
        refine mem_filter.2 ⟨mem_univ _, h2, not_le.1 fun h3 => ?_⟩
        obtain ⟨i, h4⟩ := hub1 v (mem_filter.2 ⟨mem_univ _, h3⟩)
        obtain ⟨i', h5⟩ := x7 i
        exact h1 i' (h5.trans h4)
      · have h1 := mul_le_mul_of_nonneg_right ν2 m0.le
        linarith only [h1]
    obtain ⟨good, hg⟩ : ∃ good : Fin (M j+1) → Prop, good = fun y => (∃ i, hub' i = y) ∨ (B ≤ (f y).val ∧ ((G j).degree y : ℝ) < ν'*M j) := ⟨_, rfl⟩
    obtain ⟨Cx, ρt, _, _, Rz, Y₀, f₀, rm, Rr, nb, e, cr, J₀, Jc, C, lam, hSt⟩ := x10 V₀ good v1 v2 (fun i => by rw [hg]; exact .inl ⟨i, rfl⟩) (by
        refine le_trans (Nat.cast_le.2 (sum_le_sum_of_subset fun v hv => ?_)) (hbad.trans (mul_le_mul_of_nonneg_right (by linarith only [κ1]) m0.le))
        obtain ⟨h1, h2⟩ := mem_filter.1 hv
        rw [hg] at h2
        obtain ⟨h2, h4⟩ := not_or.1 h2
        refine mem_filter.2 ⟨h1, not_exists.1 h2, ?_⟩
        by_cases h3 : (f v).val < B
        · exact .inl h3
        · exact .inr (not_lt.1 fun h5 => h4 ⟨not_lt.1 h3, h5⟩))
    subst hg
    -- leaves
    have hlf : ∃ lf : Fin (M j+1) → Fin (M j+1), ∀ v ∈ Pool j, (G j).Adj v (lf v) ∧ (G j).degree (lf v) = 1 := by
      have h1 (v) : ∃ l, v ∈ Pool j → (G j).Adj v l ∧ (G j).degree l = 1 := by
        by_cases h1 : v ∈ Pool j
        · obtain ⟨l, h2⟩ := (mem_filter.1 (hP j h1)).2
          exact ⟨l, fun _ => h2⟩
        · exact ⟨v, fun h2 => (h1 h2).elim⟩
      choose lf hlf using h1
      exact ⟨lf, hlf⟩
    obtain ⟨lf, hlf⟩ := hlf
    obtain ⟨D₀, μ, t1, t2, t3, t4⟩ := a3 X hHD x2 (x4.trans (mul_le_mul_of_nonneg_right η3 m0.le))
    have hom : (1 + 2*κ*M j)*L ≤ η'*M j := by
      have h1 := mul_le_mul_of_nonneg_right κ2 m0.le
      rw [div_le_iff₀ η0'] at a9
      linarith only [h1, a9, mul_pos η0' m0]
    obtain ⟨E, O, eG, eB, eq, eθ, ea, site⟩ := core_one ht m2 x2 cut x3 hHD x5 (fun i => (x8 i).1) (fun i => (x8 i).2) (Nat.succ_pos _) v2 v1 v3
      (hSt.up η1) hlf (fun h1 => by
        obtain ⟨i, h2, h3⟩ := x9 h1
        exact ⟨i, by rw [h2]; exact h3, fun v hv => by rw [h2]; exact hd h1 j v hv⟩) a7 B0 q0 q1 qq θ0 (by exact_mod_cast hθ) hbad hom η1 ν1 ν0.le ρ1 x4
      (x6.trans (mul_le_mul_of_nonneg_right η1 m0.le)) a5 a6 η2 ρ2 ι1 (by rw [← hc]; exact qε) ε0.le
      ((mul_le_mul_of_nonneg_right hdd m0.le).trans t1) t2 t3 t4
    have := S4 (M j) ((le_max_left _ _).trans a8) E Cx Tx Vx ρt X Rz O rep A rm Rr nb e cr D₀ μ J₀ Jc C lam rfl eB eq eθ ea site
    rwa [eG] at this
  exact ev.exists

end LargeTrees.Place
