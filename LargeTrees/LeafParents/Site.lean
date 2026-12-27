import LargeTrees.LeafParents.Frame
import LargeTrees.Place.HubEnds
import LargeTrees.Place.Rooms
import LargeTrees.Struct.UnbalancedSubtrees

/-!
# A site gives a layout

`Halls`: the reserved rooms with the start, the repair vertices and the cells. `EndsFor`: end pieces for every profile.
`Site.layout`: frame, halls and ends give a `Layout` under explicit numerical conditions.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows LargeTrees.Struct
open scoped Classical

variable {m n H L w : ℕ} {Cx Tx V ρ : Type} [Fintype Cx] [DecidableEq Cx] [Fintype Tx]

/-- Reserved rooms: `rm v` is the room of `v`, `cr c` the room of the cell `c`. -/
structure Halls (G : SimpleGraph (Fin (m+1))) (Y₀ X Rz : Finset (Fin (m+1))) (rm : Fin (m+1) → ρ) (Rr : Finset (Fin (m+1))) (nb : Fin (m+1) → Fin (m+1))
    (e : Cx → V → Fin (m+1)) (cr : Cx → ρ) : Prop where
  cl : ∀ v ∈ Rz, ∀ u ∈ Rz, G.Adj v u → rm u = rm v
  cz : ∀ c v, e c v ∈ Rz ∧ rm (e c v) = cr c ∧ ∀ u, G.Adj (e c v) u → u ∈ Rz ∨ u ∈ X
  ci : Injective cr
  yc : ∀ y ∈ Y₀, y ∈ Rz → ∀ c, rm y ≠ cr c
  nc : ∀ r ∈ Rr, ∀ c, rm (nb r) ≠ cr c
  nz : ∀ r ∈ Rr, nb r ∈ Rz ∧ ∀ u, G.Adj (nb r) u → u ∈ Rz
  ninj : Set.InjOn nb (Rr : Set (Fin (m+1)))
  nadj : ∀ r ∈ Rr, r ∈ Y₀ ∧ G.Adj (nb r) r ∧ nb r ∉ Y₀
  nonly : ∀ r ∈ Rr, ∀ u, G.Adj (nb r) u → u ≠ r → u ∉ Y₀
  nsep : ∀ r ∈ Rr, ∀ r' ∈ Rr, ¬ G.Adj (nb r) (nb r')
  st : ∀ Q ⊆ Rr, ∀ v ∈ Rz, v ∉ Y₀ ∪ Q.image nb →
    (previous G ((Y₀ ∪ Q.image nb).filter fun u => u ∈ Rz ∧ rm u = rm v) v).card ≤ 1

section halls
variable {E : Env m H} {X Rz O : Finset (Fin (m+1))} {rep : Fin (m+1) → Fin (m+1)} {A : ℕ} {rm : Fin (m+1) → ρ}
  {Rr : Finset (Fin (m+1))} {nb : Fin (m+1) → Fin (m+1)} {e : Cx → V → Fin (m+1)} {cr : Cx → ρ} {cl : Fin (m+1) → Bool}
  {D : Finset (Fin (m+1))} {μ : Fin (m+1) → Fin (m+1)} {T : Tilt n} {s b l J₁ : ℕ} {R : Tiles m Cx Tx V}

theorem Halls.rooms (h : Halls E.G E.Y₀ X Rz rm Rr nb e cr) (hF : Frame E X Rz O rep L A) (hRe : R.e = e)
    (hs : ∀ c τ, Sub E.G ((R.A τ).image (e c))) :
    Rooms E (slab E X Rz O rep cl D μ T s b l J₁) R X Rzᶜ Rz rm Rr nb where
  s0 := hF.xs
  s1 v hv := hF.zs v (not_not.1 fun h1 => hv (mem_compl.2 h1))
  xx v hv := mem_compl.2 fun h1 => hF.zx v h1 hv
  xy := hF.xy
  zx v hv h1 := mem_compl.1 h1 hv
  cl v hv u ha hu := by
    have hu := not_not.1 fun h1 => hu (mem_compl.2 h1)
    exact ⟨hu, h.cl v hv u hu ha⟩
  yz y hy hx := ⟨(hF.yz y hy hx).1, fun u hu ha => ((hF.yz y hy hx).2 u ha).resolve_left (mem_compl.1 hu)⟩
  cz c τ v _ := by
    rw [hRe]
    exact ⟨(h.cz c v).1, fun u hu ha => ((h.cz c v).2.2 u ha).resolve_left (mem_compl.1 hu)⟩
  nz r hr := ⟨(h.nz r hr).1, fun u hu ha => mem_compl.1 hu ((h.nz r hr).2 u ha)⟩
  kz k v hv := ⟨(Frame.mem_blk.1 (Frame.mem_Z.1 hv).1).2.1, (Frame.mem_blk.1 (Frame.mem_Z.1 hv).1).1⟩
  kc k v hv u ha h1 h2 h3 := by
    obtain ⟨g1, g2⟩ := Frame.mem_Z.1 hv
    have g3 := hF.nbr g1 ha h1 h2 (mem_compl.1 h3)
    exact Frame.mem_Z.2 ⟨g3, (hF.same g1 g3 ha).symm.trans g2⟩
  pp := hF.pp
  one T hT Q hQ v hv hvW := by
    rw [hRe] at hvW ⊢
    have key {u} (hu : u ∈ (E.Y₀ ∪ (T.biUnion fun z => (R.A z.2).image (e z.1)) ∪ Q.image nb).filter fun u => u ∈ Rz ∧ rm u = rm v) :
        (u ∈ E.Y₀ ∪ Q.image nb ∨ ∃ z ∈ T, u ∈ (R.A z.2).image (e z.1)) ∧ u ∈ Rz ∧ rm u = rm v := by
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      refine ⟨?_, h2⟩
      rcases mem_union.1 h1 with h1 | h1
      · rcases mem_union.1 h1 with h1 | h1
        · exact .inl (mem_union_left _ h1)
        · exact .inr (mem_biUnion.1 h1)
      · exact .inl (mem_union_right _ h1)
    by_cases hc : ∃ c, rm v = cr c
    · obtain ⟨c, hc⟩ := hc
      have no {u} (hu : u ∈ E.Y₀ ∪ Q.image nb) (h1 : u ∈ Rz) (h2 : rm u = rm v) : False := by
        rcases mem_union.1 hu with h3 | h3
        · exact h.yc u h3 h1 c (h2.trans hc)
        · obtain ⟨r, hr, rfl⟩ := mem_image.1 h3
          exact h.nc r (hQ hr) c (h2.trans hc)
      have cc {c' τ a} (h2 : rm (e c' a) = rm v) (_ : (c', τ) ∈ T) : c' = c := h.ci ((h.cz c' a).2.1.symm.trans (h2.trans hc))
      by_cases h1 : ∃ τ, (c, τ) ∈ T
      · obtain ⟨τ, hτ⟩ := h1
        refine prev_mono (B:=(R.A τ).image (e c)) (fun u hu _ => ?_) ((hs c τ).prev hF.tree fun h2 => hvW ?_)
        · obtain ⟨h2 | ⟨⟨c', τ'⟩, h2, h3⟩, h4, h5⟩ := key hu
          · exact (no h2 h4 h5).elim
          · obtain ⟨a, _, rfl⟩ := mem_image.1 h3
            obtain rfl := cc h5 h2
            have h6 := hT (mem_coe.2 h2) (mem_coe.2 hτ) rfl
            rw [Prod.mk.injEq] at h6
            rw [← h6.2]; exact h3
        · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨_, hτ, h2⟩))
      · refine prev_mono (B:=∅) (fun u hu _ => ?_) (by unfold previous; rw [empty_inter]; exact Nat.zero_le _)
        obtain ⟨h2 | ⟨⟨c', τ'⟩, h2, h3⟩, h4, h5⟩ := key hu
        · exact (no h2 h4 h5).elim
        · obtain ⟨a, _, rfl⟩ := mem_image.1 h3
          obtain rfl := cc h5 h2
          exact (h1 ⟨_, h2⟩).elim
    · refine prev_mono (fun u hu _ => ?_) (h.st Q hQ v hv fun h1 => hvW ?_)
      · obtain ⟨h2 | ⟨⟨c', τ'⟩, h2, h3⟩, h4, h5⟩ := key hu
        · exact mem_filter.2 ⟨h2, h4, h5⟩
        · obtain ⟨a, _, rfl⟩ := mem_image.1 h3
          exact (hc ⟨c', h5.symm.trans (h.cz c' a).2.1⟩).elim
      · rcases mem_union.1 h1 with h1 | h1
        · exact mem_union_left _ (mem_union_left _ h1)
        · exact mem_union_right _ h1

omit [DecidableEq Cx] [Fintype Tx] in
/-- Vertices in the rooms of the start are not placed later. -/
theorem Halls.off (h : Halls E.G E.Y₀ X Rz rm Rr nb e cr) (hRe : R.e = e) {u : Fin (m+1)} (hu : u ∈ Rz) (h1 : ∀ c, rm u ≠ cr c) :
    ∀ i, u ∉ (E.all (slab E X Rz O rep cl D μ T s b l J₁) R w).Z i := by
  rintro (z | ⟨c, τ⟩) h2
  · exact (Frame.mem_blk.1 (Frame.mem_Z.1 (Slab.part_sub (z:=z) h2).1).1).2.1 hu
  · obtain ⟨a, _, rfl⟩ := mem_image.1 (show u ∈ (R.A τ).image (R.e c) from h2)
    rw [hRe] at h1
    exact h1 c (h.cz c a).2.1

omit [DecidableEq Cx] [Fintype Tx] in
theorem Halls.ready (h : Halls E.G E.Y₀ X Rz rm Rr nb e cr) (hF : Frame E X Rz O rep L A) (hRe : R.e = e) :
    Ready E.G E.Λ E.Y₀ (E.all (slab E X Rz O rep cl D μ T s b l J₁) R w).Z Rr nb where
  inj := h.ninj
  mem r hr := ⟨(h.nadj r hr).1, (h.nadj r hr).2.1, mem_compl.2 fun h1 => (hF.lx _ h1).2 (h.nz r hr).1, (h.nadj r hr).2.2,
    h.off hRe (h.nz r hr).1 (h.nc r hr)⟩
  only r hr u ha hne := by
    have h1 := (h.nz r hr).2 u ha
    exact ⟨h.nonly r hr u ha hne, h.off hRe h1 fun c hc => h.nc r hr c ((h.cl _ (h.nz r hr).1 u h1 ha).symm.trans hc)⟩
  sep := h.nsep

end halls

/-- End pieces on the cells `e` for every profile. -/
def EndsFor (E : Env m H) (e : Cx → V → Fin (m+1)) (Tx : Type) [Fintype Tx] (w L r A J₀ C lam : ℕ) (β : ℝ) : Prop :=
  ∀ (n b l J₂ : ℕ) (Eh : ℕ → ℝ), m + 2 = n + w → 0 < b → 0 < l → Prof Eh b l → ((2^l*b : ℕ) : ℝ) ≤ β*m → C ≤ J₂ →
    ∃ R : Tiles m Cx Tx V, R.e = e ∧ (∀ c τ, Sub E.G ((R.A τ).image (e c))) ∧ (∀ τ k, R.g τ k ≤ 1) ∧
    ∃ hR : R.Good E w L r A J₀ A (2^l*b), (∑ τ, ∑ k ∈ range n, R.g τ k ≤ Fintype.card Cx) ∧
    (∀ x ≤ m, (E.fam w (R.part n w)).LV (fun v => v ∉ E.PI) x ≤ (1 - 5*E.C.q)*(1 - prof b l (min x (m-x)))) ∧
    (∃ tq : Fin H → ℝ, (∀ j, 0 ≤ tq j) ∧ ∑ j, tq j ≤ 1 - 5*E.C.q ∧ ∀ j, ∀ x ≤ m,
      (E.fam w (R.part n w)).LV (fun v => v ∉ E.PI ∧ E.ct v = some j) x ≤ tq j*(1 - prof b l (min x (m-x)))) ∧
    (∀ d, 1 ≤ d → d ≤ m → (E.fam w (R.part n w)).LD hR.hw (E.fam w (R.part n w)).new d ≤ Eh (m-d)) ∧
    ∑ d ∈ (Icc 1 m).filter (fun d => d + J₂ ≤ m), (Eh (m-d) -
      (E.fam w (R.part n w)).LD hR.hw (E.fam w (R.part n w)).new d) ≤ (lam : ℝ)

/-- Everything the assembly needs from a tree. -/
structure Site (E : Env m H) (X Rz O : Finset (Fin (m+1))) (rep : Fin (m+1) → Fin (m+1)) (L A : ℕ) (rm : Fin (m+1) → ρ)
    (Rr : Finset (Fin (m+1))) (nb : Fin (m+1) → Fin (m+1)) (e : Cx → V → Fin (m+1)) (cr : Cx → ρ) (D₀ : Finset (Fin (m+1)))
    (μ : Fin (m+1) → Fin (m+1)) (Tx : Type) [Fintype Tx] (w r J₀ Jc C lam : ℕ) (d β ρR ρS γ η ν K₀ : ℝ) : Prop where
  F : Frame E X Rz O rep L A
  hl : Halls E.G E.Y₀ X Rz rm Rr nb e cr
  good : E.Good J₀ A
  cov : ∀ d, 1 ≤ d → d ≤ m → m < d + Jc → d ∈ lengths E.G E.Y₀ E.f₀
  xc : (X.card : ℝ) ≤ η*m
  oc : ((Omt X O rep).card : ℝ) ≤ η*m
  ac : (A : ℝ) ≤ η*m
  z1 : β*m ≤ Rz.card
  z2 : (Rz.card : ℝ) ≤ ρR*m
  l1 : E.C.q*m - 1 ≤ E.Λ.card
  l2 : (E.Λ.card : ℝ) ≤ E.C.q*m
  y0 : (E.Y₀.card : ℝ) ≤ ρS*m
  jc : (Jc : ℝ) ≤ ρS*m
  j0 : (J₀ : ℝ) ≤ Jc + η*m
  d0 : d*m ≤ D₀.card
  dx : ∀ v ∈ D₀, v ∉ X ∧ μ v ∉ X ∧ E.G.Adj v (μ v) ∧ ∀ y ∈ X, ¬ E.G.Adj (μ v) y
  di : Set.InjOn μ (D₀ : Set (Fin (m+1)))
  mode : (∀ v ∈ D₀, ∃ y ∈ X, E.G.Adj v y) ∨ ∀ v ∈ D₀, (∀ y ∈ X, ¬ E.G.Adj v y) ∧ 2 ≤ E.G.degree v ∧ E.G.degree (μ v) = 1
  sp : ∀ y ∈ X, ((univ.filter fun v => E.G.Adj v y ∧ (v ∈ Blk E X Rz O rep ∨ ∃ c a, e c a = v) ∧ ¬ E.cov v y).card : ℝ) ≤ ν*m
  rep' : ∀ d, d ≤ m → m < 2*d → d ∉ lengths E.G E.Y₀ E.f₀ → γ*m ≤ ((Rr.filter fun r =>
    ∃ x : Fin (m+1), 1 ≤ x.val ∧ x ∉ E.Y₀.image E.f₀ ∧ distLabel x (E.f₀ r) = d).card : ℝ)
  par : (∃ v, Even (E.G.degree v) ∧ v ∉ X ∧ v ∉ Rz ∧ rep v ∈ O) ∨
    ((∀ v ∈ E.Λᶜ, Even (E.G.degree v) → v ∈ X) ∧ ∀ y ∈ X, Even (E.f₀ y).val)
  cx0 : 0 < Fintype.card Cx
  cx1 : Fintype.card Cx ≤ m
  cx2 : (m : ℝ) ≤ K₀*Fintype.card Cx
  ends : EndsFor E e Tx w L r A J₀ C lam β
  eC : (C : ℝ) ≤ Jc + η*m
  el : (lam : ℝ) ≤ η*m

variable {E : Env m H} {X Rz O : Finset (Fin (m+1))} {rep : Fin (m+1) → Fin (m+1)} {A : ℕ} {rm : Fin (m+1) → ρ}
  {Rr : Finset (Fin (m+1))} {nb : Fin (m+1) → Fin (m+1)} {e : Cx → V → Fin (m+1)} {cr : Cx → ρ} {D₀ : Finset (Fin (m+1))}
  {μ : Fin (m+1) → Fin (m+1)} {r J₀ Jc C lam : ℕ} {d β ρR ρS γ η ν K₀ : ℝ}

omit [DecidableEq Cx] in
/-- Parity of the start. -/
theorem Site.parity (h : Site E X Rz O rep L A rm Rr nb e cr D₀ μ Tx w r J₀ Jc C lam d β ρR ρS γ η ν K₀)
    {cl : Fin (m+1) → Bool} {D : Finset (Fin (m+1))} {T : Tilt n} {s b l J₁ : ℕ} {R : Tiles m Cx Tx V} (hRe : R.e = e) :
    (∃ v ∈ E.Λᶜ, Even (E.G.degree v) ∧ v ∉ E.Y₀ ∧ (∀ i, v ∉ (E.all (slab E X Rz O rep cl D μ T s b l J₁) R w).Z i) ∧ v ∉ Rr.image nb) ∨
      ((∀ v ∈ E.Λᶜ, Even (E.G.degree v) → v ∈ E.Y₀) ∧
        (∑ v ∈ E.Λᶜ.filter (fun v => Even (E.G.degree v)), (E.f₀ v).val) % 2 = 0) := by
  rcases h.par with ⟨v, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · refine .inl ⟨v, mem_compl.2 fun h5 => ?_, h1, fun h5 => h3 (h.F.yz v h5 h2).1, ?_, fun h5 => ?_⟩
    · have h6 : E.G.degree v = 1 := by
        rw [← card_neighborFinset_eq_degree, card_eq_one]
        refine ⟨E.par v, ?_⟩
        ext u
        rw [mem_neighborFinset, mem_singleton]
        exact ⟨h.F.pen.only v h5 u, fun h6 => h6 ▸ h.F.pen.adj v h5⟩
      rw [h6] at h1; exact absurd h1 (by decide)
    · rintro (z | ⟨c, τ⟩) h5
      · exact (Frame.mem_blk.1 (Frame.mem_Z.1 (Slab.part_sub (z:=z) h5).1).1).2.2.2 h4
      · obtain ⟨a, _, rfl⟩ := mem_image.1 (show v ∈ (R.A τ).image (R.e c) from h5)
        rw [hRe] at h3
        exact h3 (h.hl.cz c a).1
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 h5
      exact h3 (h.hl.nz r hr).1
  · refine .inr ⟨fun v hv h3 => h.F.xy (h1 v hv h3), ?_⟩
    rw [← Nat.even_iff]
    exact even_sum _ fun v hv => h2 v (h1 v (mem_filter.1 hv).1 (mem_filter.1 hv).2)

end LargeTrees.Place
