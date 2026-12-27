import LargeTrees.Place.SealedGrowth
import LargeTrees.Rows.Core

/-!
# Rules for placing the core of a tree

`COrd`: an order of the vertices of `C` outside the start `X₀`, each with at most two earlier neighbours. `crules`: a vertex takes a label that keeps the
labelling valid, from its window, or its random position if it is a completion site. `core_place`: the resulting labelling, with small charges.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune LargeTrees.Rows Function Real
open RandomTree.Colour (mean product)
open scoped Classical

variable {m T : ℕ} {G : SimpleGraph (Fin (m+1))} {X₀ C : Finset (Fin (m+1))} {f₀ : Fin (m+1) → Fin (m+1)} {vt : Fin T → Fin (m+1)} {Bs : ℕ → Finset (Fin (m+1))}

/-- An order of `C` outside `X₀`. -/
structure COrd (G : SimpleGraph (Fin (m+1))) (X₀ C : Finset (Fin (m+1))) (vt : Fin T → Fin (m+1)) (Bs : ℕ → Finset (Fin (m+1))) : Prop where
  b0 : Bs 0 = X₀
  bT : Bs T = C
  new : ∀ j : Fin T, vt j ∉ Bs j.val
  step : ∀ j : Fin T, Bs (j.val+1) = insert (vt j) (Bs j.val)
  prev : ∀ j : Fin T, (previous G (Bs j.val) (vt j)).card ≤ 2

theorem exists_ord (ht : G.IsTree) (hs : Sealed G X₀) (hC : X₀ ⊆ C) : ∃ (vt : Fin (C \ X₀).card → Fin (m+1)) (Bs : _), COrd G X₀ C vt Bs := by
  obtain ⟨B, b0, b1, b2⟩ := order_seq hC (orderable_of ht (K:=1) fun v hv => hs v (mem_sdiff.1 hv).2)
  choose! v hv using b2
  exact ⟨fun j => v j.val, B, b0, b1, fun j => (hv _ j.2).2.1, fun j => (hv _ j.2).2.2.2.1, fun j => (hv _ j.2).2.2.2.2.2.2⟩

namespace COrd

theorem mem (h : COrd G X₀ C vt Bs) {p : Fin (m+1)} : ∀ i ≤ T, (p ∈ Bs i ↔ p ∈ X₀ ∨ ∃ j : Fin T, j.val < i ∧ vt j = p) := by
  intro i
  induction i with
  | zero => intro _; rw [h.b0]; exact ⟨.inl, fun h1 => h1.elim id fun ⟨_, h2, _⟩ => absurd h2 (Nat.not_lt_zero _)⟩
  | succ i ih =>
    intro hi
    have h1 := h.step ⟨i, hi⟩
    dsimp only at h1
    rw [h1, mem_insert, ih (by omega)]
    constructor
    · rintro (rfl | h2 | ⟨j, h2, h3⟩)
      · exact .inr ⟨⟨i, hi⟩, Nat.lt_succ_self i, rfl⟩
      · exact .inl h2
      · exact .inr ⟨j, by omega, h3⟩
    · rintro (h2 | ⟨j, h2, h3⟩)
      · exact .inr (.inl h2)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h4 | h4
        · exact .inr (.inr ⟨j, h4, h3⟩)
        · exact .inl (h3.symm.trans (congrArg vt (Fin.ext h4)))

theorem inj (h : COrd G X₀ C vt Bs) : Injective vt := by
  have key {i j : Fin T} (hij : i.val < j.val) : vt i ≠ vt j := fun h1 => h.new j ((h.mem _ j.2.le).2 (.inr ⟨i, hij, h1⟩))
  intro i j hij
  refine Classical.byContradiction fun hne => ?_
  rcases Nat.lt_or_gt_of_ne fun h1 => hne (Fin.ext h1) with h1 | h1
  · exact key h1 hij
  · exact key h1 hij.symm

theorem out (h : COrd G X₀ C vt Bs) (j : Fin T) : vt j ∉ X₀ := fun h1 => h.new j ((h.mem _ j.2.le).2 (.inl h1))
theorem sub (h : COrd G X₀ C vt Bs) {i : ℕ} (hi : i ≤ T) : Bs i ⊆ C := fun p hp => by
  rw [← h.bT, h.mem _ le_rfl]
  exact ((h.mem _ hi).1 hp).imp id fun ⟨j, _, h2⟩ => ⟨j, j.2, h2⟩
theorem start (h : COrd G X₀ C vt Bs) {i : ℕ} (hi : i ≤ T) : X₀ ⊆ Bs i := fun _ hp => (h.mem _ hi).2 (.inl hp)

/-- Edges appear one after another. -/
theorem edges (h : COrd G X₀ C vt Bs) {a : Sym2 (Fin (m+1))} : ∀ i ≤ T, a ∈ internal G (Bs i) → a ∈ internal G X₀ ∨ ∃ j : Fin T, ∃ p ∈ previous G (Bs j.val) (vt j), a = s(vt j, p) := by
  intro i
  induction i with
  | zero => intro _ ha; rw [h.b0] at ha; exact .inl ha
  | succ i ih =>
    intro hi ha
    have h1 := h.step ⟨i, hi⟩
    dsimp only at h1
    rw [h1] at ha
    rcases old_or_new ha with ha | ⟨p, hp, rfl⟩
    · exact ih (by omega) ha
    · exact .inr ⟨⟨i, hi⟩, p, hp, rfl⟩

end COrd

/-- Labels from the start and from the steps. -/
def clab (vt : Fin T → Fin (m+1)) (f₀ : Fin (m+1) → Fin (m+1)) (g : Fin T → Fin (m+1)) (v : Fin (m+1)) : Fin (m+1) := if h : ∃ j, vt j = v then g h.choose else f₀ v

theorem clab_at (hi : Injective vt) (g : Fin T → Fin (m+1)) (j : Fin T) : clab vt f₀ g (vt j) = g j := by
  have h : ∃ i, vt i = vt j := ⟨j, rfl⟩
  rw [clab, dif_pos h, hi h.choose_spec]
theorem clab_off {g : Fin T → Fin (m+1)} {v : Fin (m+1)} (h : ∀ j, vt j ≠ v) : clab vt f₀ g v = f₀ v := dif_neg fun ⟨j, hj⟩ => h j hj
theorem clab_upd (hi : Injective vt) (g : Fin T → Fin (m+1)) (j : Fin T) (x : Fin (m+1)) : clab vt f₀ (update g j x) = update (clab vt f₀ g) (vt j) x := by
  funext v
  by_cases h : ∃ i, vt i = v
  · obtain ⟨i, rfl⟩ := h
    rw [clab_at hi]
    by_cases hij : i = j
    · subst hij; rw [update_self, update_self]
    · rw [update_of_ne hij, update_of_ne (fun h => hij (hi h)), clab_at hi]
  · push_neg at h
    rw [clab_off h, update_of_ne (fun e => h j e.symm), clab_off h]

/-- Length to a vertex with label `a`, with both signs, and doubled. -/
def lobs (a : ℤ) : Finset (Fin 4 × ℤ × ℤ) := {(2, 1, -a), (2, -1, a), (3, 2, -(2*a)), (3, -2, 2*a)}
/-- Objects of a step. -/
def cnew (G : SimpleGraph (Fin (m+1))) (vt : Fin T → Fin (m+1)) (Bs : ℕ → Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1)) (j : Fin T) (g : Fin T → Fin (m+1)) : Finset (Fin 4 × ℤ × ℤ) :=
  {(0, 1, 0), (1, 2, 0)} ∪ (previous G (Bs j.val) (vt j)).biUnion fun p => lobs ((clab vt f₀ g p).val : ℤ)

/-- Rules for the core. -/
def crules (G : SimpleGraph (Fin (m+1))) (vt : Fin T → Fin (m+1)) (Bs : ℕ → Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1)) (co : Fin T → Prop) (Zc : Finset (Fin (m+1)))
    (Win : Fin T → (Fin T → Fin (m+1)) → Finset (Fin (m+1))) : Rules m T where
  inv i g := Valid G (Bs i) (clab vt f₀ g) ∧ ∀ j : Fin T, j.val < i → (co j ∧ g j ∈ Zc) ∨ g j ∈ Win j g
  co := co
  acc j g z := co j ∧ z ∈ Zc ∧ Valid G (insert (vt j) (Bs j.val)) (update (clab vt f₀ g) (vt j) z)
  opt j g := (Win j g).filter fun x => Valid G (insert (vt j) (Bs j.val)) (update (clab vt f₀ g) (vt j) x)
  new := cnew G vt Bs f₀

variable {co : Fin T → Prop} {Zc : Finset (Fin (m+1))} {Win : Fin T → (Fin T → Fin (m+1)) → Finset (Fin (m+1))}

theorem lobs_card (a : ℤ) : (lobs a).card ≤ 4 := card_le_four

/-- Options that stay valid. -/
theorem crules_opt (ht : G.IsTree) (h : COrd G X₀ C vt Bs) (hX : X₀.Nonempty) {c : ℝ} (j : Fin T) (g : Fin T → Fin (m+1)) (hc : c + 5*C.card ≤ (Win j g).card)
    (hg : (crules G vt Bs f₀ co Zc Win).inv j.val g) : c ≤ ((crules G vt Bs f₀ co Zc Win).opt j g).card := by
  have bad : (univ.filter fun x => ¬ Valid G (insert (vt j) (Bs j.val)) (update (clab vt f₀ g) (vt j) x)).card ≤ 5*C.card :=
    (win_bad ht hg.1 (hX.mono (h.start j.2.le)) (h.new j) (h.prev j)).trans (Nat.mul_le_mul_left _ (card_le_card (h.sub j.2.le)))
  have h1 := filter_card_add_filter_neg_card_eq_card (s:=Win j g) fun x => Valid G (insert (vt j) (Bs j.val)) (update (clab vt f₀ g) (vt j) x)
  have h2 := (card_le_card (filter_subset_filter (fun x => ¬ Valid G (insert (vt j) (Bs j.val)) (update (clab vt f₀ g) (vt j) x)) (subset_univ (Win j g)))).trans bad
  have h3 : ((Win j g).card : ℝ) ≤ ((crules G vt Bs f₀ co Zc Win).opt j g).card + 5*C.card := by
    have h4 : (Win j g).card ≤ ((crules G vt Bs f₀ co Zc Win).opt j g).card + 5*C.card := by rw [← h1]; exact Nat.add_le_add_left h2 _
    exact_mod_cast h4
  linarith only [h3, hc]

theorem crules_ok (ht : G.IsTree) (h : COrd G X₀ C vt Bs) (hX : X₀.Nonempty) {c₁ : ℝ} (hc : ∀ j g, c₁ + 5*C.card ≤ (Win j g).card) (hWl : ∀ j g g', (∀ i : Fin T, i.val < j.val → g i = g' i) → Win j g = Win j g') :
    (crules G vt Bs f₀ co Zc Win).Ok c₁ 10 fun _ => (Zcᶜ.card : ℝ) + 5*C.card := by
  have bad (j : Fin T) (g) (hg : (crules G vt Bs f₀ co Zc Win).inv j.val g) :
      (univ.filter fun x => ¬ Valid G (insert (vt j) (Bs j.val)) (update (clab vt f₀ g) (vt j) x)).card ≤ 5*C.card :=
    (win_bad ht hg.1 (hX.mono (h.start j.2.le)) (h.new j) (h.prev j)).trans (Nat.mul_le_mul_left _ (card_le_card (h.sub j.2.le)))
  have next (j : Fin T) (g x) (hg : (crules G vt Bs f₀ co Zc Win).inv j.val g) (hx : Valid G (insert (vt j) (Bs j.val)) (update (clab vt f₀ g) (vt j) x)) (hx' : (co j ∧ x ∈ Zc) ∨ x ∈ Win j g) :
      (crules G vt Bs f₀ co Zc Win).inv (j.val+1) (update g j x) := by
    refine ⟨by rw [h.step, clab_upd h.inj]; exact hx, fun i hi => ?_⟩
    rw [hWl i _ g fun i' h1 => update_of_ne (fun h2 => by subst h2; omega) _ _]
    by_cases hij : i = j
    · subst hij; rw [update_self]; exact hx'
    · rw [update_of_ne hij]; exact hg.2 i (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun h1 => hij (Fin.ext h1))
  refine ⟨fun j g z h1 => h1.1, fun j g z hg h1 => next j g z hg h1.2.2 (.inl ⟨h1.1, h1.2.1⟩), fun j g b hg hb => next j g b hg (mem_filter.1 hb).2 (.inr (mem_filter.1 hb).1), fun j g hg => ?_,
    fun j g hg hj => ?_, fun j g _ => ?_, fun j g _ n hn => ?_, fun j g g' hgg => ?_⟩
  · exact crules_opt ht h hX j g (hc j g) hg
  · refine (card_mem (S:=Zcᶜ ∪ univ.filter fun x => ¬ Valid G (insert (vt j) (Bs j.val)) (update (clab vt f₀ g) (vt j) x)) fun z hz => ?_).trans ?_
    · by_cases h1 : z ∈ Zc
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun h2 => hz ⟨hj, h1, h2⟩⟩)
      · exact mem_union_left _ (mem_compl.2 h1)
    · exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (bad j g hg) _)
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_le_two (card_biUnion_le_card_mul _ _ 4 fun p _ => lobs_card _)).trans ?_)
    have := h.prev j
    omega
  · rcases mem_union.1 hn with hn | hn
    · rcases mem_insert.1 hn with rfl | hn
      · exact one_ne_zero
      · rw [mem_singleton.1 hn]; exact two_ne_zero
    · obtain ⟨p, _, hn⟩ := mem_biUnion.1 hn
      simp only [lobs, mem_insert, mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> norm_num
  · refine congrArg (({(0, 1, 0), (1, 2, 0)} : Finset (Fin 4 × ℤ × ℤ)) ∪ ·) (biUnion_congr rfl fun p hp => ?_)
    have h1 : clab vt f₀ g p = clab vt f₀ g' p := by
      rcases (h.mem _ j.2.le).1 (mem_inter.1 hp).1 with h2 | ⟨i, hi, rfl⟩
      · have h3 : ∀ i, vt i ≠ p := fun i h3 => h.out i (h3 ▸ h2)
        rw [clab_off h3, clab_off h3]
      · rw [clab_at h.inj, clab_at h.inj, hgg i hi]
    rw [h1]

/-! ### Used labels and lengths -/

/-- Labels and lengths of a labelled set. -/
def Uo (G : SimpleGraph (Fin (m+1))) (C : Finset (Fin (m+1))) (f : Fin (m+1) → Fin (m+1)) : Finset (Nm m) :=
  univ.filter fun v => (v.1 = 1 ∧ v.2 ∈ C.image f) ∨ (v.1 = 2 ∧ v.2.val ∈ lengths G C f)

/-- Objects of the start, signed and doubled. -/
def cobs (G : SimpleGraph (Fin (m+1))) (X₀ : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1)) : Finset (Fin 4 × ℤ) :=
  (X₀.biUnion fun v => {(0, ((f₀ v).val : ℤ)), (1, 2 * ((f₀ v).val : ℤ))}) ∪ (lengths G X₀ f₀).biUnion fun d => {(2, (d : ℤ)), (3, 2 * (d : ℤ))}

theorem cobs_card (ht : G.IsTree) (hX : X₀.Nonempty) : (cobs G X₀ f₀).card ≤ 4 * X₀.card := by
  have h1 : (lengths G X₀ f₀).card + 1 ≤ X₀.card := (Nat.succ_le_succ card_image_le).trans (internal_le ht hX)
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_biUnion_le_card_mul _ _ 2 fun _ _ => card_le_two) (card_biUnion_le_card_mul _ _ 2 fun _ _ => card_le_two)).trans ?_)
  omega

/-- Tag of an object with its factor. -/
def tg (i : Fin 3) (α : ℤ) : Fin 4 := if i = 1 then (if α = 1 then 0 else 1) else (if α = 1 then 2 else 3)

/-- Every used object is tracked. -/
theorem used_ex (h : COrd G X₀ C vt Bs) {g : Fin T → Fin (m+1)} {α : ℤ} (hα : α = 1 ∨ α = 2) {o : Nm m} (ho : o ∈ Uo G C (clab vt f₀ g)) :
    (∃ o' ∈ cobs G X₀ f₀, o'.1 = tg o.1 α ∧ o'.2 = α * (o.2.val : ℤ)) ∨ ∃ j, ∃ n ∈ cnew G vt Bs f₀ j g, n.1 = tg o.1 α ∧ nval n (g j) = α * (o.2.val : ℤ) := by
  have out {p} (hp : p ∈ X₀) : clab vt f₀ g p = f₀ p := clab_off fun j hj => h.out j (hj ▸ hp)
  rcases (mem_filter.1 ho).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨v, hv, h2⟩ := mem_image.1 h2
    rw [← h.bT] at hv
    rw [h1, ← h2]
    rcases (h.mem _ le_rfl).1 hv with hv | ⟨j, _, rfl⟩
    · left
      rw [out hv]
      rcases hα with rfl | rfl
      · exact ⟨(0, ((f₀ v).val : ℤ)), mem_union_left _ (mem_biUnion.2 ⟨v, hv, mem_insert_self _ _⟩), rfl, (one_mul _).symm⟩
      · exact ⟨(1, 2 * ((f₀ v).val : ℤ)), mem_union_left _ (mem_biUnion.2 ⟨v, hv, mem_insert_of_mem (mem_singleton_self _)⟩), rfl, rfl⟩
    · right
      rw [clab_at h.inj]
      rcases hα with rfl | rfl
      · exact ⟨j, (0, 1, 0), mem_union_left _ (mem_insert_self _ _), rfl, add_zero _⟩
      · exact ⟨j, (1, 2, 0), mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)), rfl, add_zero _⟩
  · obtain ⟨a, ha, h2⟩ := mem_image.1 h2
    rw [h1, ← h2]
    rw [← h.bT] at ha
    rcases h.edges _ le_rfl ha with ha | ⟨j, p, hp, rfl⟩
    · left
      have h3 : partialLength (clab vt f₀ g) a = partialLength f₀ a := same_length G (fun p hp => out (mem_coe.1 hp)) (mem_coe.2 ha)
      rw [h3]
      have h4 := mem_image_of_mem (partialLength f₀) ha
      rcases hα with rfl | rfl
      · exact ⟨(2, _), mem_union_right _ (mem_biUnion.2 ⟨_, h4, mem_insert_self _ _⟩), rfl, (one_mul _).symm⟩
      · exact ⟨(3, _), mem_union_right _ (mem_biUnion.2 ⟨_, h4, mem_insert_of_mem (mem_singleton_self _)⟩), rfl, rfl⟩
    · right
      have h3 : partialLength (clab vt f₀ g) s(vt j, p) = distLabel (g j) (clab vt f₀ g p) := by
        show distLabel (clab vt f₀ g (vt j)) _ = _
        rw [clab_at h.inj]
      rw [h3]
      have h4 {n} (hn : n ∈ lobs ((clab vt f₀ g p).val : ℤ)) : n ∈ cnew G vt Bs f₀ j g := mem_union_right _ (mem_biUnion.2 ⟨p, hp, hn⟩)
      refine ⟨j, ?_⟩
      unfold distLabel
      set a : ℤ := ((g j).val : ℤ) with ha'
      set b : ℤ := ((clab vt f₀ g p).val : ℤ) with hb'
      have v1 : nval (2, 1, -b) (g j) = a - b := by show 1 * a + -b = _; ring
      have v2 : nval (3, 2, -(2*b)) (g j) = 2*(a - b) := by show 2 * a + -(2*b) = _; ring
      have v3 : nval (2, -1, b) (g j) = -(a - b) := by show -1 * a + b = _; ring
      have v4 : nval (3, -2, 2*b) (g j) = 2 * -(a - b) := by show -2 * a + 2*b = _; ring
      rcases le_total (0:ℤ) (a - b) with h5 | h5 <;> rcases hα with rfl | rfl
      · exact ⟨(2, 1, -b), h4 (by simp [lobs]), rfl, by rw [Int.natAbs_of_nonneg h5, v1, one_mul]⟩
      · exact ⟨(3, 2, -(2*b)), h4 (by simp [lobs]), rfl, by rw [Int.natAbs_of_nonneg h5, v2]⟩
      · exact ⟨(2, -1, b), h4 (by simp [lobs]), rfl, by rw [Int.ofNat_natAbs_of_nonpos h5, v3, one_mul]⟩
      · exact ⟨(3, -2, 2*b), h4 (by simp [lobs]), rfl, by rw [Int.ofNat_natAbs_of_nonpos h5, v4]⟩

/-! ### The placement -/

/-- An object made by step `j` itself satisfies the relation trivially. -/
def own (G : SimpleGraph (Fin (m+1))) (vt : Fin T → Fin (m+1)) (Bs : ℕ → Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1)) (g : Fin T → Fin (m+1)) (j : Fin T) (tag : Fin 4) (be t : ℤ) : Prop :=
  ∃ n ∈ cnew G vt Bs f₀ j g, n.1 = tag ∧ n.2.1 = -be ∧ n.2.2 = t

/-- Windows of labels: start and length. -/
abbrev Wy (m : ℕ) := Fin (m+1) × Fin (m+2)
def wdw (y : Wy m) : Finset (Fin (m+1)) := univ.filter fun x => y.1.val ≤ x.val ∧ x.val < y.1.val + y.2.val
theorem wdw_card (y : Wy m) : (wdw y).card ≤ y.2.val := by
  refine (card_le_card_of_injOn (t:=Ico y.1.val (y.1.val + y.2.val)) (fun x => x.val) (fun x hx => ?_) fun a _ b _ h => Fin.ext h).trans (by rw [Nat.card_Ico]; omega)
  exact mem_coe.2 (mem_Ico.2 (mem_filter.1 (mem_coe.1 hx)).2)

def Bes : Finset ℤ := {1, -1, 2, -2, 4, -4}
def Lc (m : ℕ) (Q : Type) [Fintype Q] : ℝ := log (2 * Fintype.card (Tt Q (Wy m) Bes (Icc (-(6*(m:ℤ))) (6*(m:ℤ)))))

/-- **The core is placed.** -/
theorem core_place (ht : G.IsTree) (h : COrd G X₀ C vt Bs) (hX : X₀.Nonempty) (hf : Valid G X₀ f₀) {c₁ : ℝ} (hc0 : 0 < c₁) (hcm : c₁ ≤ ((m+1 : ℕ) : ℝ))
    {cw : Fin T → ℝ} (hcw : ∀ j, c₁ ≤ cw j) (hc : ∀ j g, cw j + 5*C.card ≤ (Win j g).card) (hWl : ∀ j g g', (∀ i : Fin T, i.val < j.val → g i = g' i) → Win j g = Win j g') {Q : Type} [Fintype Q] {w : Q → Fin T → ℝ} {W M : Q → ℝ} {wr : Fin T → ℝ} {Wr : ℝ}
    (hw : ∀ k j, 0 ≤ w k j) (hW : ∀ k j, w k j ≤ W k) (hW0 : ∀ k, 0 < W k) (hM : ∀ k, ∑ j, w k j ≤ M k) (hwr : ∀ j, 0 ≤ wr j) (hWr : ∀ j, wr j ≤ Wr) (hWr0 : 0 < Wr)
    {H : (Fin T → Fin (m+1)) → ℝ} (hH : ∀ z, 0 ≤ H z) (hH1 : mean (product fun _ : Fin T => LargeTrees.Rows.unif m) H < 1/2) :
    ∃ g z : Fin T → Fin (m+1), Valid G C (clab vt f₀ g) ∧ (∀ j, (co j ∧ g j ∈ Zc) ∨ g j ∈ Win j g) ∧ H z < 1 ∧
      ∑ j, wr j * ind (co j ∧ g j ≠ z j) ≤ Wr * Lc m Q + 2 * ∑ j, wr j * (((Zcᶜ.card : ℝ) + 5*C.card) / ((m+1 : ℕ) : ℝ)) ∧
      (∀ k y, ∑ j, w k j * ind ((if co j then z j else g j) ∈ wdw y) ≤ W k * Lc m Q + 2 * ∑ j, w k j * ((y.2.val : ℝ) / (if co j then ((m+1 : ℕ) : ℝ) else cw j))) ∧
      ∀ k (i : Fin 3) (α be t : ℤ), (α = 1 ∨ α = 2) → be ∈ Bes →
        ∑ j, w k j * ind (∃ o ∈ Uo G C (clab vt f₀ g), o.1 = i ∧ α * (o.2.val : ℤ) + be * ((if co j then z j else g j).val : ℤ) = t) ≤
          ((W k + 10 * (W k * Lc m Q + 2 * (M k * (1/c₁)))) * Lc m Q + 8 * (M k * (10 * C.card / c₁))) + ∑ j, w k j * ind (own G vt Bs f₀ g j (tg i α) be t) := by
  have hOk := crules_ok (f₀:=f₀) (co:=co) (Zc:=Zc) (Win:=Win) ht h hX (c₁:=c₁) (fun j g => by linarith only [hc j g, hcw j]) hWl
  have hcard : X₀.card + T ≤ C.card := by
    have h1 : (X₀ ∪ univ.image vt).card = X₀.card + T := by
      rw [card_union_of_disjoint (disjoint_left.2 fun p h1 h2 => by obtain ⟨j, _, rfl⟩ := mem_image.1 h2; exact h.out j h1), card_image_of_injective _ h.inj, card_univ, Fintype.card_fin]
    rw [← h1]
    refine card_le_card (union_subset ?_ fun p hp => ?_)
    · rw [← h.bT]; exact h.start le_rfl
    · obtain ⟨j, _, rfl⟩ := mem_image.1 hp
      rw [← h.bT, h.mem _ le_rfl]; exact .inr ⟨j, j.2, rfl⟩
  have hM0 (k) : 0 ≤ M k := (sum_nonneg fun i _ => hw k i).trans (hM k)
  have hL0 : 0 ≤ Lc m Q := by
    refine log_nonneg ?_
    have h1 : 0 < Fintype.card (Tt Q (Wy m) Bes (Icc (-(6*(m:ℤ))) (6*(m:ℤ)))) := Fintype.card_pos_iff.2 ⟨.inl ()⟩
    have h2 : (1:ℝ) ≤ Fintype.card (Tt Q (Wy m) Bes (Icc (-(6*(m:ℤ))) (6*(m:ℤ)))) := by exact_mod_cast h1
    linarith only [h2]
  have h00 : Valid G (Bs 0) (clab vt f₀ fun _ => 0) := by
    rw [h.b0]
    have h1 : Set.EqOn (clab vt f₀ fun _ => 0) f₀ ↑X₀ := fun p hp => clab_off fun j hj => h.out j (hj ▸ mem_coe.1 hp)
    exact ⟨fun a ha b hb hab => hf.inj ha hb (by rwa [h1 ha, h1 hb] at hab), fun a ha b hb hab => hf.diff ha hb (by rwa [same_length G h1 ha, same_length G h1 hb] at hab)⟩
  have hsing (a : Fin (m+1)) : ∃ y : Wy m, wdw y = {a} := ⟨(a, 1), by
    ext x
    simp only [wdw, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
    have : (1 : Fin (m+2)).val = 1 := by rw [Fin.val_one]
    omega⟩
  obtain ⟨g, z, a1, a2, a3, a4, a5⟩ := Rules.place (R:=crules G vt Bs f₀ co Zc Win) (S:=wdw) (Be:=Bes) (Ts:=Icc (-(6*(m:ℤ))) (6*(m:ℤ))) (V₀:=cobs G X₀ f₀) (n₀:=4*X₀.card) (g₀:=fun _ => 0)
    hOk hc0 hcm hcw (fun j g hg => crules_opt ht h hX j g (hc j g) hg) ⟨h00, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ (cobs_card ht hX) hw hW hW0 hM hsing (by decide) hwr hWr hWr0 (fun _ => by positivity) hH hH1 rfl
  · refine ⟨g, z, by have := a1.1; rwa [h.bT] at this, fun j => a1.2 j j.2, a2, a3, fun k y => (a4 k y).trans (add_le_add_left (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.2 (wdw_card y)) ?_) (hw k j)) two_pos.le) _), fun k i α be t hα hbe => ?_⟩
    · split
      · positivity
      · exact (hc0.trans_le (hcw j)).le
    have hR0 : 0 ≤ (W k + 10 * (W k * Lc m Q + 2 * (M k * (1/c₁)))) * Lc m Q + 8 * (M k * (10 * C.card / c₁)) := by
      have := hM0 k
      have := (hW0 k).le
      positivity
    by_cases htt : t ∈ Icc (-(6*(m:ℤ))) (6*(m:ℤ))
    · refine le_trans (b:=∑ j, (w k j * ind ((crules G vt Bs f₀ co Zc Win).hit (cobs G X₀ f₀) g z T (tg i α) be t j) + w k j * ind (own G vt Bs f₀ g j (tg i α) be t))) (sum_le_sum fun j _ => ?_) ?_
      · rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ((ind_mono fun hj => ?_).trans (ind_or _ _)) (hw k j)
        obtain ⟨o, ho, rfl, h3⟩ := hj
        rcases used_ex h hα ho with ⟨o', h4, h5, h6⟩ | ⟨j', n, h4, h5, h6⟩
        · exact .inl (.inl ⟨o', h4, h5, by rw [h6]; exact h3⟩)
        · by_cases h7 : j' = j ∧ g j = (crules G vt Bs f₀ co Zc Win).trk g z j ∧ n.2.1 + be = 0
          · obtain ⟨rfl, h7, h8⟩ := h7
            refine .inr ⟨n, h4, h5, by omega, ?_⟩
            have h9 : nval n (g j') + be * ((g j').val : ℤ) = t := by rw [h6, h7]; exact h3
            rw [nval, eq_neg_of_add_eq_zero_left h8] at h9
            linarith only [h9]
          · exact .inl (.inr ⟨j', j'.2, n, h4, h5, h7, by rw [h6]; exact h3⟩)
      · rw [sum_add_distrib]
        refine add_le_add_right ((a5 k (tg i α) be hbe t htt).trans (add_le_add (le_of_eq (by rw [Ob, Nat.cast_ofNat]; rfl)) ?_)) _
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hc0.le) (hM0 k)) (by norm_num)
        have h1 : 4*X₀.card + 10*T ≤ 10*C.card := by omega
        exact_mod_cast h1
    · refine le_trans (le_of_eq (sum_eq_zero fun j _ => ?_)) (add_nonneg hR0 (sum_nonneg fun j _ => mul_nonneg (hw k j) (ind_nonneg _)))
      rw [ind_neg, mul_zero]
      rintro ⟨o, _, _, h3⟩
      refine htt (mem_Icc.2 ?_)
      have h4 := Nat.lt_succ_iff.1 o.2.2
      have h5 := Nat.lt_succ_iff.1 (if co j then z j else g j).2
      simp only [Bes, mem_insert, mem_singleton] at hbe
      rcases hα with rfl | rfl <;> rcases hbe with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end LargeTrees.Place
