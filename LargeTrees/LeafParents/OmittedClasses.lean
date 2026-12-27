import LargeTrees.LeafParents.Select

/-!
# Environment and omitted classes

`exists_env`: labels of the start, hubs and distinguished parents give an environment with a `Frame`.
`exists_omit`: the classes touching non-hubs with small label or large degree are few.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function LargeTrees.Struct
open scoped Classical

variable {m H L A B : ℕ} {G : SimpleGraph (Fin (m+1))} {X : Finset (Fin (m+1))} {rep : Fin (m+1) → Fin (m+1)}

theorem Sealed.uniq (h : Sealed G X) {v y y' : Fin (m+1)} (hv : v ∉ X) (hy : y ∈ X) (hy' : y' ∈ X) (h1 : G.Adj v y)
    (h2 : G.Adj v y') : y = y' :=
  card_le_one.1 (h v hv) y (mem_inter.2 ⟨hy, (mem_neighborFinset _ _ _).2 h1⟩) y' (mem_inter.2 ⟨hy', (mem_neighborFinset _ _ _).2 h2⟩)

/-- Colours with constant frequencies. -/
def flat (m H B : ℕ) (a : Fin H → ℕ) (q θ : ℝ) (dep : Bool) (hB : 0 < B) (hq : 0 < q) (hq1 : q ≤ 1/300) (hθ : 0 < θ)
    (hθ1 : (H+1)*θ ≤ q) : Colours m H where
  B := B
  a := a
  q := q
  θ := θ
  pd _ := 0
  β _ _ := 1/(H+1)
  t _ _ := θ
  dep := dep
  B0 := hB
  q0 := hq
  q1 := by linarith only [hq1]
  th0 := hθ
  thq := by nlinarith only [hθ1, hθ, (Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  pd0 _ := le_rfl
  pd1 _ := by norm_num
  bnn _ _ := by positivity
  bsum _ := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
    linarith only
  t0 _ _ := le_rfl
  t1 _ _ := by
    have h1 : (0:ℝ) < H+1 := by positivity
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h1]
    nlinarith only [hθ1, hq1, hq]

theorem exists_env (ht : G.IsTree) (hm : 2 ≤ m) {Rz O Y₀ Pool : Finset (Fin (m+1))} {f₀ lf : Fin (m+1) → Fin (m+1)}
    {hub : Fin H → Fin (m+1)} {dep : Bool} {q θ : ℝ} {Δ k : ℕ} (xs : Sealed G X) (cut : Cut G X L rep) (xy : X ⊆ Y₀)
    (xne : X.Nonempty) (xA : ∀ y ∈ X, (f₀ y).val ≤ A) (yz : ∀ y ∈ Y₀, y ∉ X → y ∈ Rz ∧ ∀ u, G.Adj y u → u ∈ Rz ∨ u ∈ X)
    (zx : ∀ v ∈ Rz, v ∉ X) (zs : ∀ v ∈ Rz, (previous G Rzᶜ v).card ≤ 1) (hubX : ∀ j, hub j ∈ X)
    (hB : 0 < B) (hq : 0 < q) (hq1 : q ≤ 1/300) (hθ : 0 < θ) (hθ1 : (H+1)*θ ≤ q)
    (hgap : ∀ v ∉ X, rep v ∉ O → ∀ y ∈ X, G.Adj v y → (∃ j, hub j = y) ∨ B ≤ (f₀ y).val)
    (hl : ∀ v ∈ Pool, G.Adj v (lf v) ∧ G.degree (lf v) = 1)
    (hd : dep = true → ∃ j, (f₀ (hub j)).val = 0 ∧ ∀ v ∈ Pool, G.Adj v (hub j))
    (hk : k*(Δ*Δ+Δ+1) ≤ (Cand G Pool X Rz O rep lf Δ fun v => dep = false → ∀ j, ¬ G.Adj v (hub j)).card) :
    ∃ E : Env m H, E.G = G ∧ E.Y₀ = Y₀ ∧ E.f₀ = f₀ ∧ E.C.B = B ∧ E.C.q = q ∧ E.C.θ = θ ∧ (∀ j, E.C.a j = (f₀ (hub j)).val) ∧
      Frame E X Rz O rep L A ∧ E.Λ.card = k ∧ (∀ v ∉ X, ∀ j, G.Adj v (hub j) → E.cov v (hub j)) ∧
      ∀ v j, E.ct v = some j → v ∉ X ∧ ∃ y ∈ X, G.Adj v y := by
  obtain ⟨Λ, par, p1, p2, p3, p4, p5⟩ := exists_pi ht hm (X:=X) (fun v hv => by
    obtain ⟨h1, _, h2, _⟩ := mem_cand.1 hv
    exact ⟨(hl v h1).1, (hl v h1).2, h2⟩) hk
  have hC {v} (hv : v ∈ Λ) := (mem_cand.1 (p3 v hv).1).2
  let ct : Fin (m+1) → Option (Fin H) := fun v => if h : v ∉ X ∧ ∃ j, G.Adj v (hub j) then some h.2.choose else none
  have hct {v j} (h : ct v = some j) : v ∉ X ∧ G.Adj v (hub j) := by
    by_cases h1 : v ∉ X ∧ ∃ j, G.Adj v (hub j)
    · simp only [ct] at h
      rw [dif_pos h1] at h
      exact ⟨h1.1, Option.some.inj h ▸ h1.2.choose_spec⟩
    · simp only [ct] at h
      rw [dif_neg h1] at h; exact absurd h (by simp)
  let E : Env m H := ⟨flat m H B (fun j => (f₀ (hub j)).val) q θ dep hB hq hq1 hθ hθ1, G, Λ, par, Y₀, f₀, ct⟩
  have hPI {v} (hv : v ∈ E.PI) : ∃ l ∈ Λ, par l = v := mem_image.1 hv
  have cov : ∀ v ∉ X, ∀ j, G.Adj v (hub j) → E.cov v (hub j) := fun v hv j h1 => by
    refine ⟨xy (hubX j), ?_⟩
    by_cases h2 : v ∈ Λ.image par
    · refine .inl ⟨h2, ?_⟩
      obtain ⟨l, h3, rfl⟩ := mem_image.1 h2
      have h4 := (hC h3).2.2
      cases hdep : dep with
      | false => exact (h4 hdep j h1).elim
      | true =>
        obtain ⟨j', h5, h6⟩ := hd hdep
        refine ⟨hdep, ?_⟩
        show (f₀ (hub j)).val = 0
        rw [xs.uniq hv (hubX j) (hubX j') h1 (h6 _ (mem_cand.1 (p3 l h3).1).1)]; exact h5
    · refine .inr ⟨h2, ?_⟩
      have h3 : v ∉ X ∧ ∃ j, G.Adj v (hub j) := ⟨hv, j, h1⟩
      have h4 : ct v = some h3.2.choose := by simp only [ct]; rw [dif_pos h3]
      refine ⟨_, h4, ?_⟩
      show (f₀ (hub j)).val = (f₀ (hub h3.2.choose)).val
      rw [xs.uniq hv (hubX j) (hubX _) h1 h3.2.choose_spec]
  refine ⟨E, rfl, rfl, rfl, rfl, rfl, rfl, fun j => rfl, ?_, p1, cov, fun v j h => ⟨(hct h).1, hub j, hubX j, (hct h).2⟩⟩
  exact
  { tree := ht
    xs := xs
    cut := cut
    xy := xy
    xne := xne
    xA := xA
    yz := yz
    zx := zx
    zs := zs
    pen := p2
    lx := fun v hv => by rw [(p3 v hv).2]; exact ⟨(hC hv).1.2.2.2.1, (hC hv).1.2.2.2.2⟩
    px := fun v hv => ⟨(hC hv).1.1, (hC hv).1.2.1, (hC hv).1.2.2.1⟩
    pp := fun v hv u hu u' hu' => p4 v hv u hu u' hu'
    ind := p5
    gap := fun v hv y hy h1 h2 => by
      obtain ⟨h3, _, _, h4⟩ := Frame.mem_blk.1 hv
      rcases hgap v h3 h4 y hy h1 with ⟨j, rfl⟩ | h5
      · exact (h2 (cov v h3 j h1)).elim
      · exact h5
    ctj := fun v _ j h => ⟨hub j, hubX j, (hct h).2, rfl⟩
    dep0 := fun h v hv => by
      obtain ⟨l, h1, rfl⟩ := hPI hv
      obtain ⟨j, h2, h3⟩ := hd h
      exact ⟨hub j, hubX j, h3 _ (mem_cand.1 (p3 l h1).1).1, h2⟩ }

/-- Non-hubs with small label or large degree. -/
def BadS (G : SimpleGraph (Fin (m+1))) (X : Finset (Fin (m+1))) (f : Fin (m+1) → Fin (m+1)) (hub : Fin H → Fin (m+1)) (B : ℕ) (x : ℝ) :
    Finset (Fin (m+1)) := X.filter fun y => (∀ j, hub j ≠ y) ∧ ((f y).val < B ∨ x ≤ G.degree y)

theorem bad_sum {f : Fin (m+1) → Fin (m+1)} {hub : Fin H → Fin (m+1)} {x κ : ℝ} (hf : Set.InjOn f (X : Set (Fin (m+1)))) (hx : 0 ≤ x)
    (h : ((∑ v ∈ univ.filter (fun v => (∀ j, hub j ≠ v) ∧ x ≤ G.degree v), G.degree v : ℕ) : ℝ) ≤ κ) :
    ((∑ v ∈ BadS G X f hub B x, G.degree v : ℕ) : ℝ) ≤ κ + B*x := by
  have h1 : BadS G X f hub B x ⊆ univ.filter (fun v => (∀ j, hub j ≠ v) ∧ x ≤ G.degree v) ∪
      X.filter fun y => (f y).val < B ∧ (G.degree y : ℝ) < x := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hy
    by_cases h4 : x ≤ G.degree y
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h2, h4⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h1, h3.resolve_right h4, not_le.1 h4⟩)
  have h2 : (X.filter fun y => (f y).val < B ∧ (G.degree y : ℝ) < x).card ≤ B := by
    refine (card_le_card_of_injOn (t:=range B) (fun y => (f y).val) (fun y hy => mem_coe.2 (mem_range.2 (mem_filter.1 hy).2.1))
      fun y hy y' hy' he => ?_).trans (card_range B).le
    exact hf (mem_coe.2 (mem_filter.1 hy).1) (mem_coe.2 (mem_filter.1 hy').1) (Fin.ext he)
  have h3 : ((∑ v ∈ X.filter (fun y => (f y).val < B ∧ (G.degree y : ℝ) < x), G.degree v : ℕ) : ℝ) ≤ B*x := by
    push_cast
    refine (sum_le_sum (g:=fun _ => x) fun y hy => (mem_filter.1 hy).2.2.le).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hx
  have h4 : ∑ v ∈ BadS G X f hub B x, G.degree v ≤ ∑ v ∈ univ.filter (fun v => (∀ j, hub j ≠ v) ∧ x ≤ G.degree v), G.degree v +
      ∑ v ∈ X.filter (fun y => (f y).val < B ∧ (G.degree y : ℝ) < x), G.degree v :=
    (sum_le_sum_of_subset h1).trans (by rw [← sum_union_inter]; exact Nat.le_add_right _ _)
  have h5 : ((∑ v ∈ BadS G X f hub B x, G.degree v : ℕ) : ℝ) ≤ ((∑ v ∈ univ.filter (fun v => (∀ j, hub j ≠ v) ∧ x ≤ G.degree v), G.degree v : ℕ) : ℝ) +
      ((∑ v ∈ X.filter (fun y => (f y).val < B ∧ (G.degree y : ℝ) < x), G.degree v : ℕ) : ℝ) := by exact_mod_cast h4
  linarith only [h, h3, h5]

theorem exists_omit (cut : Cut G X L rep) (V₀ : Finset (Fin (m+1))) (f : Fin (m+1) → Fin (m+1)) (hub : Fin H → Fin (m+1)) (B : ℕ) (x : ℝ) :
    ∃ O, (Omt X O rep).card ≤ (V₀.card + ∑ v ∈ BadS G X f hub B x, G.degree v)*L ∧ (∀ v ∈ V₀, rep v ∈ O) ∧
      ∀ v ∉ X, rep v ∉ O → ∀ y ∈ X, G.Adj v y → (∃ j, hub j = y) ∨ (B ≤ (f y).val ∧ (G.degree y : ℝ) < x) := by
  refine ⟨(V₀ ∪ (BadS G X f hub B x).biUnion fun y => G.neighborFinset y).image rep, ?_, fun v hv => mem_image_of_mem _ (mem_union_left _ hv),
    fun v _ h1 y hy h2 => ?_⟩
  · have h1 : Omt X ((V₀ ∪ (BadS G X f hub B x).biUnion fun y => G.neighborFinset y).image rep) rep ⊆
        ((V₀ ∪ (BadS G X f hub B x).biUnion fun y => G.neighborFinset y).image rep).biUnion fun k => univ.filter fun v => v ∉ X ∧ rep v = k :=
      fun v hv => by
        obtain ⟨h1, h2⟩ := Frame.mem_omt.1 hv
        exact mem_biUnion.2 ⟨rep v, h2, mem_filter.2 ⟨mem_univ _, h1, rfl⟩⟩
    refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ L fun k _ => cut.size k).trans (Nat.mul_le_mul_right _ ?_))
    refine card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _))
    exact le_of_eq (sum_congr rfl fun v _ => card_neighborFinset_eq_degree _ _)
  · refine Classical.byContradiction fun h3 => ?_
    push_neg at h3
    obtain ⟨h3, h4⟩ := h3
    refine h1 (mem_image_of_mem _ (mem_union_right _ (mem_biUnion.2 ⟨y, mem_filter.2 ⟨hy, h3, ?_⟩, (mem_neighborFinset _ _ _).2 h2.symm⟩)))
    by_cases h5 : (f y).val < B
    · exact .inl h5
    · exact .inr (h4 (not_lt.1 h5))

end LargeTrees.Place
