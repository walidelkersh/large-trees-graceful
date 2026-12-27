import LargeTrees.Place.Absorb
import LargeTrees.Place.Parity

/-!
# From a good partial labelling to a graceful labelling (`finish.tex`, "Greedy completion")

`Stage`: a labelling of all but few of the vertices other than the distinguished leaves, which uses
all long lengths, nearly respects the colours, and leaves only lengths of colour `D₀` up to small
errors at every depth. `Stage.graceful`: the greedy step, the parity identity, the absorption of
extra labels and Lemma `rows` finish the labelling.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune LargeTrees.Rows Function
open scoped Classical

theorem new_edges {N K : ℕ} {H : SimpleGraph (Fin N)} {A W : Finset (Fin N)} (hw : A ⊆ W)
    (ho : Orderable H A W K) : (internal H W \ internal H A).card ≤ K * (W \ A).card := by
  suffices ∀ B : Finset (Fin N), B ⊆ W → A ⊆ B →
      (internal H B \ internal H A).card ≤ K * (B \ A).card from this W Subset.rfl hw
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro hb ha
    by_cases h : B = A
    · subst h; simp
    have hn : (B \ A).Nonempty := by
      obtain ⟨i, hi, hi'⟩ := not_subset.1 (show ¬ B ⊆ A from fun hh => h (Subset.antisymm hh ha))
      exact ⟨i, mem_sdiff.2 ⟨hi, hi'⟩⟩
    obtain ⟨v, hv, hk⟩ := ho B hb ha hn
    obtain ⟨hv', hv''⟩ := mem_sdiff.1 hv
    have h1 := ih _ (erase_ssubset hv') ((erase_subset v B).trans hb)
      fun i hi => mem_erase.2 ⟨fun h' => hv'' (h' ▸ hi), ha hi⟩
    have h2 : internal H B \ internal H A ⊆ (internal H (B.erase v) \ internal H A) ∪
        (previous H (B.erase v) v).image fun i => s(v, i) := by
      intro e he
      obtain ⟨he1, he2⟩ := mem_sdiff.1 he
      rw [← insert_erase hv'] at he1
      rcases old_or_new he1 with h3 | ⟨i, hi, rfl⟩
      · exact mem_union_left _ (mem_sdiff.2 ⟨h3, he2⟩)
      · exact mem_union_right _ (mem_image_of_mem _ hi)
    have h3 : (B \ A).card = ((B.erase v) \ A).card + 1 := by
      rw [erase_sdiff_comm, card_erase_add_one hv]
    calc _ ≤ _ := card_le_card h2
      _ ≤ _ := card_union_le _ _
      _ ≤ K * ((B.erase v) \ A).card + K := Nat.add_le_add h1 (card_image_le.trans hk)
      _ = _ := by rw [h3]; ring

/-- It is enough that unplaced vertices have at most two placed neighbours. -/
theorem orderable_of {N K : ℕ} {H : SimpleGraph (Fin N)} (ht : H.IsTree) {Y W : Finset (Fin N)}
    (h : ∀ v ∈ W \ Y, (previous H Y v).card ≤ K) : Orderable H Y W (K+1) := by
  intro B hB _ hn
  obtain ⟨z, _⟩ := id hn
  obtain ⟨R⟩ := rooted ht z
  obtain ⟨v, hv, hl⟩ := R.last hn
  refine ⟨v, hv, ?_⟩
  have h1 : previous H (B.erase v) v ⊆ previous H Y v ∪ {R.p v} := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_inter.1 hi
    by_cases hY : i ∈ Y
    · exact mem_union_left _ (mem_inter.2 ⟨hY, hi2⟩)
    · exact mem_union_right _ (mem_singleton.2 (hl i (mem_sdiff.2 ⟨mem_of_mem_erase hi1, hY⟩)
        ((H.mem_neighborFinset _ _).1 hi2)))
  have h2 := h v (mem_sdiff.2 ⟨hB (mem_sdiff.1 hv).1, (mem_sdiff.1 hv).2⟩)
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  rw [card_singleton] at h3
  omega

variable {m J : ℕ} {G : SimpleGraph (Fin (m+1))} {Λ Y : Finset (Fin (m+1))}  {par f : Fin (m+1) → Fin (m+1)} {G₀ : Finset (Nm m)} {ρ₁ ρ c : ℝ}

/-- The state before the greedy step. `Λ` are the distinguished leaves, `G₀` the coloured objects. -/
structure Stage (G : SimpleGraph (Fin (m+1))) (Λ : Finset (Fin (m+1))) (par : Fin (m+1) → Fin (m+1))
    (J : ℕ) (ρ₁ : ℝ) (G₀ : Finset (Nm m)) (Y : Finset (Fin (m+1))) (f : Fin (m+1) → Fin (m+1)) :
    Prop where
  valid : Valid G Y f
  sub : Y ⊆ Λᶜ
  zero : ∃ v ∈ Y, (f v).val = 0
  nonzero : ∀ v ∈ Λ, par v ∈ Y → (f (par v)).val ≠ 0
  ord : Orderable G Y Λᶜ 3
  free : ((Λᶜ \ Y).card : ℝ) ≤ ρ₁*m
  parent : ((Λ.filter fun v => par v ∈ Y ∧ (ob 0 (f (par v)).val : Nm m) ∉ G₀).card : ℝ) ≤ ρ₁*J
  parent' : ((univ.filter fun s : Nm m => s ∈ G₀ ∧ s.1 = 0 ∧
    ∀ v ∈ Λ, par v ∈ Y → s.2.val ≠ (f (par v)).val).card : ℝ) ≤ ρ₁*J
  label : ((Y.filter fun v => (ob 1 (f v).val : Nm m) ∈ G₀).card : ℝ) ≤ ρ₁*J
  long : ∀ d, 1 ≤ d → d ≤ m → m < d + J → d ∈ lengths G Y f
  len : ∀ k, J ≤ k → k ≤ m → (((Icc 1 m).filter fun d =>
    m - d ≤ k ∧ d ∉ lengths G Y f ∧ (ob 2 d : Nm m) ∉ G₀).card : ℝ) ≤ ρ₁*k
  len' : (((lengths G Y f).filter fun d => (ob 2 d : Nm m) ∈ G₀).card : ℝ) ≤ ρ₁*J
  parity : (∃ v ∈ Λᶜ \ Y, Even (G.degree v)) ∨
    ((∀ v ∈ Λᶜ, Even (G.degree v) → v ∈ Y) ∧
      (∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), (f v).val) % 2 = 0)

/-- What the greedy step needs from the colours. -/
structure Supply (m : ℕ) (p : ℕ) (ρ₁ c : ℝ) (G₀ : Finset (Nm m)) : Prop where
  base : ∀ s ∈ G₀, 1 ≤ s.2.val
  labels : (p:ℝ) - ρ₁*m ≤ ((univ.filter fun x : Fin (m+1) => (ob 1 x.val : Nm m) ∈ G₀).card : ℝ)
  lists : ∀ b, b < 2 → ∀ C : Finset (Fin (m+1)), C.card ≤ 3 → c*m ≤
    ((univ.filter fun x : Fin (m+1) => x.val % 2 = b ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m ∧
      (ob 1 x.val : Nm m) ∈ G₀ ∧ (∀ y ∈ C, (ob 2 (distLabel x y) : Nm m) ∈ G₀) ∧
        Set.InjOn (distLabel x) ↑C).card : ℝ)
  rows : ∀ y, 1 ≤ y → y ≤ m → c*m ≤ ((((range (m+1)).filter fun a =>
    1 ≤ gap y a ∧ 10*gap y a ≤ 9*m).filter fun a =>
      ({ob 0 a, ob 2 (gap y a)} : Finset (Nm m)) ⊆ G₀).card : ℝ)

theorem dist_le (x y : Fin (m+1)) : distLabel x y ≤ m := by
  have := x.isLt
  have := y.isLt
  unfold distLabel; omega

theorem ob_fin (i : Fin 3) (x : Fin (m+1)) : (ob i x.val : Nm m) = (i, x) :=
  Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt x.isLt))

/-- The available labels in the middle. -/
def mids (G₀ : Finset (Nm m)) (Y : Finset (Fin (m+1))) (f : Fin (m+1) → Fin (m+1)) :
    Finset (Fin (m+1)) :=
  (univ.filter fun x => (ob 1 x.val : Nm m) ∈ G₀ ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m) \ Y.image f

/-- The available lengths. -/
def lens (G : SimpleGraph (Fin (m+1))) (G₀ : Finset (Nm m)) (Y : Finset (Fin (m+1)))
    (f : Fin (m+1) → Fin (m+1)) : Finset ℕ :=
  ((Icc 1 m).filter fun d => (ob 2 d : Nm m) ∈ G₀) \ lengths G Y f

theorem Stage.enough (h : Stage G Λ par J ρ₁ G₀ Y f) (hs : Supply m Λ.card ρ₁ c G₀)
    (hρ : 0 ≤ ρ₁) (hc : 32*ρ₁ < c) (hm : 1 ≤ m) (hJ : J ≤ m) (b : ℕ) (hb : b < 2) :
    Enough ((mids G₀ Y f).filter fun x => x.val % 2 = b) (lens G G₀ Y f) 3 (expense G Y Λᶜ 3) := by
  intro C hC
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hJ0 : (J:ℝ) ≤ m := by exact_mod_cast hJ
  let L := univ.filter fun x : Fin (m+1) => x.val % 2 = b ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m ∧
      (ob 1 x.val : Nm m) ∈ G₀ ∧ (∀ y ∈ C, (ob 2 (distLabel x y) : Nm m) ∈ G₀) ∧
        Set.InjOn (distLabel x) ↑C
  let B₁ := (Y.filter fun v => (ob 1 (f v).val : Nm m) ∈ G₀).image f
  let B₂ := blocked C ((lengths G Y f).filter fun d => (ob 2 d : Nm m) ∈ G₀)
  have h1 : L ⊆ candidates ((mids G₀ Y f).filter fun x => x.val % 2 = b) (lens G G₀ Y f) C ∪
      (B₁ ∪ B₂) := by
    intro x hx
    obtain ⟨_, x1, x2, x3, x4, x5, x6⟩ := mem_filter.1 hx
    rw [mem_union, mem_union]
    by_cases k1 : x ∈ B₁
    · exact Or.inr (Or.inl k1)
    by_cases k2 : x ∈ B₂
    · exact Or.inr (Or.inr k2)
    left
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, x4, x2, x3⟩,
      fun hh => ?_⟩, x1⟩, fun y hy => mem_sdiff.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨?_, dist_le x y⟩, x5 y hy⟩,
        fun hh => ?_⟩, x6⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hh
      exact k1 (mem_image_of_mem _ (mem_filter.2 ⟨hv, x4⟩))
    · have := hs.base _ (x5 y hy)
      rwa [ob_val (dist_le x y)] at this
    · exact k2 (mem_biUnion.2 ⟨y, hy, mem_biUnion.2 ⟨_, mem_filter.2 ⟨hh, x5 y hy⟩,
        mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩)
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le ((blocked_count _ _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hC))))) _))
  have h3 := hs.lists b hb C hC
  have h4 := new_edges h.sub h.ord
  have h5 : expense G Y Λᶜ 3 ≤ 19*(Λᶜ \ Y).card := by unfold expense; omega
  have h6 := h.label
  have h7 := h.len'
  have h8 := h.free
  have h9 : (L.card : ℝ) ≤ ((_ : ℕ) : ℝ) := Nat.cast_le.2 h2
  push_cast at h9
  have h10 : ((expense G Y Λᶜ 3 : ℕ) : ℝ) ≤ 19*((Λᶜ \ Y).card : ℝ) := by exact_mod_cast h5
  have h11 : ρ₁*J ≤ ρ₁*m := mul_le_mul_of_nonneg_left hJ0 hρ
  have h12 : 32*ρ₁*m < c*m := mul_lt_mul_of_pos_right hc (by linarith only [hm0])
  rw [← Nat.cast_lt (α:=ℝ)]
  have h13 : c*m ≤ (L.card : ℝ) := h3
  have h14 : 0 ≤ ρ₁*m := mul_nonneg hρ (by linarith only [hm0])
  linarith only [h13, h9, h6, h7, h8, h10, h11, h12, h14]

theorem mid_dist {x y : Fin (m+1)} (h1 : m ≤ 4*x.val) (h2 : 4*x.val ≤ 3*m) :
    m ≤ 4*(m - distLabel x y) := by
  have := y.isLt
  unfold distLabel; omega

theorem Stage.graceful (ht : G.IsTree) (hΛ : Pendant G Λ par) (h : Stage G Λ par J ρ₁ G₀ Y f)
    (hs : Supply m Λ.card ρ₁ c G₀) (hρ₁ : 0 ≤ ρ₁) (hc0 : 0 < c) (hc1 : c ≤ 4/5) (hρ : 8*ρ ≤ c)
    (hρc : 26*ρ₁ + 48*ρ₁/c ≤ ρ) (hcm : 12 ≤ c*m) (hm : 1 ≤ m) (hJ : J ≤ m)
    (hrow : ∀ X, Edits m J ρ X G₀ → (objs m X).val ∈ (num m).T) : Graceful G := by
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hJ0 : (J:ℝ) ≤ m := by exact_mod_cast hJ
  have hq0 : 0 ≤ 48*ρ₁/c := by positivity
  have hc16 : 32*ρ₁ < c := by nlinarith only [hρ, hρc, hq0, hρ₁, hc0]
  have hen := h.enough hs hρ₁ hc16 hm hJ
  have hp : Disjoint (mids G₀ Y f) (Y.image f) := sdiff_disjoint
  have hd : Disjoint (lens G G₀ Y f) (lengths G Y f) := sdiff_disjoint
  let S := univ.filter fun v : Fin (m+1) => Even (G.degree v)
  -- the greedy step
  obtain ⟨g, hg, hpar⟩ : ∃ g, Extension G Y Λᶜ f g (mids G₀ Y f) (lens G G₀ Y f) ∧
      (∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), (g v).val) % 2 = 0 := by
    have hSW : S ∩ Λᶜ = Λᶜ.filter (fun v => Even (G.degree v)) := by
      ext v; simp only [S, mem_inter, mem_filter, mem_univ, true_and]; exact and_comm
    rcases h.parity with ⟨v, hv, hv'⟩ | ⟨h1, h2⟩
    · obtain ⟨g, hg, h3⟩ := greedy_even h.valid h.sub h.ord hp hd hen S
        ⟨v, mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, hv'⟩, hv⟩⟩ 0
      exact ⟨g, hg, by rw [← hSW, h3]⟩
    · obtain ⟨g, hg⟩ := greedy h.valid h.sub h.ord hp hd fun C hC => (hen 0 (by omega) C hC).trans_le
        (card_le_card fun x hx => by
          obtain ⟨h1, h2⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩)
      refine ⟨g, hg, ?_⟩
      rw [← h2]
      congr 1
      refine sum_congr rfl fun v hv => ?_
      rw [hg.agree (mem_coe.2 (h1 v (mem_filter.1 hv).1 (mem_filter.1 hv).2))]
  have hgi := hg.ok.inj
  have hYs : ∀ v ∈ Y, v ∈ Λᶜ := fun v hv => h.sub hv
  have hlen : ∀ d ∈ lengths G Y f, d ∈ lengths G Λᶜ g := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.1 hd
    exact mem_image.2 ⟨e, internal_mono G h.sub he, same_length G hg.agree he⟩
  have hmid (v) (hv : v ∈ Λᶜ) (hv' : v ∉ Y) : (ob 1 (g v).val : Nm m) ∈ G₀ ∧ m ≤ 4*(g v).val ∧
      4*(g v).val ≤ 3*m := (mem_filter.1 (mem_sdiff.1 (hg.pos v hv hv')).1).2
  have hpC (v) (hv : v ∈ Λ) : par v ∈ Λᶜ := mem_compl.2 (hΛ.out v hv)
  have hf : ((Λᶜ \ Y).card : ℝ) ≤ ρ₁*m := h.free
  -- sizes
  have c0 : (left G Λ par g 0).card = Λ.card := card_image_of_injOn fun v hv w hw hh =>
    hΛ.inj hv hw (hgi (mem_coe.2 (hpC v hv)) (mem_coe.2 (hpC w hw)) (Fin.ext hh))
  have c1 : (left G Λ par g 1).card = Λ.card := by
    show ((univ \ Λᶜ.image g).image Fin.val).card = _
    rw [card_image_of_injective _ Fin.val_injective, card_sdiff (subset_univ _),
      card_image_of_injOn hgi, card_compl, card_univ]
    have := card_le_univ Λ
    omega
  have hlsub : lengths G Λᶜ g ⊆ Icc 1 m := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.1 hd
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨he1, he2⟩ := mem_inter.1 he
      obtain ⟨hi, hj⟩ := mk_mem_sym2_iff.1 he2
      have ha : G.Adj i j := G.mem_edgeSet.1 (mem_edgeFinset.1 he1)
      have h1 : (g i).val ≠ (g j).val := fun hh => ha.ne (hgi hi hj (Fin.ext hh))
      refine mem_Icc.2 ⟨?_, dist_le _ _⟩
      show 1 ≤ distLabel (g i) (g j)
      unfold distLabel; omega
  have c2 : (left G Λ par g 2).card = Λ.card := by
    show (Icc 1 m \ lengths G Λᶜ g).card = _
    rw [card_sdiff hlsub, Nat.card_Icc]
    have h1 : (lengths G Λᶜ g).card = (internal G Λᶜ).card := card_image_of_injOn hg.ok.diff
    have h2 := ht.card_edgeFinset
    have hdisj : Disjoint (internal G Λᶜ) (Λ.image (fun v => s(v, par v))) := by
      rw [disjoint_left]
      intro e he he'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 he'
      exact mem_compl.1 (mk_mem_sym2_iff.1 (mem_inter.1 he).2).1 hv
    rw [edges_split hΛ, card_union_of_disjoint hdisj, card_image_of_injOn hΛ.edge_inj,
      Fintype.card_fin] at h2
    omega
  have csize : ∀ i, (left G Λ par g i).card = Λ.card := fun i => by fin_cases i <;> assumption
  refine graceful_of_rows ht hΛ hg.ok (absorb (κ:=c/8) hc0 hc1 hρ (by ring) hcm hJ hrow hs.rows
    ⌊3*ρ₁*m⌋₊ _ ⟨?_, ?_, fun i => (csize i).trans (csize 0).symm, ?_, ?_, ?_⟩)
  · -- labels are positive
    obtain ⟨z, hz, hz0⟩ := h.zero
    have hgz : (g z).val = 0 := by rw [hg.agree (mem_coe.2 hz)]; exact hz0
    intro i hi x hx
    have hcase : i = 0 ∨ i = 1 := by
      have := i.isLt
      have : i.val ≠ 2 := fun hh => hi (Fin.ext hh)
      rcases Nat.lt_or_ge i.val 1 with h1 | h1
      · exact Or.inl (Fin.ext (by show i.val = 0; omega))
      · exact Or.inr (Fin.ext (by show i.val = 1; omega))
    rcases hcase with rfl | rfl
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 (show x ∈ Λ.image fun v => (g (par v)).val from hx)
      refine ⟨Nat.one_le_iff_ne_zero.2 fun hh => ?_, Nat.lt_succ_iff.1 (g (par v)).isLt⟩
      have h1 : par v = z := hgi (mem_coe.2 (hpC v hv)) (mem_coe.2 (hYs z hz)) (Fin.ext (hh.trans hgz.symm))
      exact h.nonzero v hv (h1 ▸ hz) (by rw [h1]; exact hz0)
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 (show x ∈ (univ \ Λᶜ.image g).image Fin.val from hx)
      refine ⟨Nat.one_le_iff_ne_zero.2 fun hh => (mem_sdiff.1 hv).2 ?_, Nat.lt_succ_iff.1 v.isLt⟩
      exact mem_image.2 ⟨z, hYs z hz, Fin.ext (hgz.trans hh.symm)⟩
  · intro d hd
    obtain ⟨h1, h2⟩ := mem_sdiff.1 (show d ∈ Icc 1 m \ lengths G Λᶜ g from hd)
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    refine ⟨h3, ?_⟩
    by_contra hh
    exact h2 (hlen d (h.long d h3 h4 (by omega)))
  · rw [left_parity hΛ hg.ok]; exact hpar
  · -- extra labels
    refine Nat.le_floor ?_
    let Q := univ.filter fun x : Fin (m+1) => (ob 1 x.val : Nm m) ∈ G₀
    let U := (Y.filter fun v => (ob 1 (f v).val : Nm m) ∈ G₀).image f ∪ (Λᶜ \ Y).image g
    have h1 : (Q \ U).image Fin.val ⊆ (left G Λ par g 1).filter fun y => (ob 1 y : Nm m) ∈ G₀ := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      have hx3 := (mem_filter.1 hx1).2
      refine mem_filter.2 ⟨mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, fun hh => hx2 ?_⟩), hx3⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hh
      by_cases hvY : v ∈ Y
      · have h2 := hg.agree (mem_coe.2 hvY)
        rw [h2] at hx3 ⊢
        exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hvY, hx3⟩))
      · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.2 ⟨hv, hvY⟩))
    have h2 := card_le_card h1
    rw [card_image_of_injective _ Fin.val_injective] at h2
    have h3 := filter_card_add_filter_neg_card_eq_card (s:=left G Λ par g 1)
      fun y => (ob 1 y : Nm m) ∈ G₀
    rw [c1] at h3
    have h4 : Q.card ≤ (Q \ U).card + U.card := by
      have := card_le_card (show Q ⊆ (Q \ U) ∪ U by rw [sdiff_union_self_eq_union]; exact subset_union_left)
      exact this.trans (card_union_le _ _)
    have h5 : U.card ≤ (Y.filter fun v => (ob 1 (f v).val : Nm m) ∈ G₀).card + (Λᶜ \ Y).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have h6 : (Q.card : ℝ) ≤ ((_ : ℕ) : ℝ) := Nat.cast_le.2 (h4.trans (Nat.add_le_add h2 h5))
    have h7 := hs.labels
    have h8 := h.label
    have h9 : (((left G Λ par g 1).filter fun y => (ob 1 y : Nm m) ∈ G₀).card : ℝ) +
      (((left G Λ par g 1).filter fun y => (ob 1 y : Nm m) ∉ G₀).card : ℝ) = Λ.card := by exact_mod_cast h3
    push_cast at h6
    have h10 : ρ₁*J ≤ ρ₁*m := mul_le_mul_of_nonneg_left hJ0 hρ₁
    have h11 : (Λ.card : ℝ) - ρ₁*m ≤ Q.card := h7
    linarith only [h6, h11, h8, h9, h10, hf]
  · -- edits by depth
    intro k h1 h2
    have hk0 : (J:ℝ) ≤ k := by exact_mod_cast h1
    have hk1 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    let S₁ := (Λ.filter fun v => par v ∈ Y ∧ (ob 0 (f (par v)).val : Nm m) ∉ G₀).image
      fun v => (ob 0 (f (par v)).val : Nm m)
    let S₂ := univ.filter fun s : Nm m => s ∈ G₀ ∧ s.1 = 0 ∧
      ∀ v ∈ Λ, par v ∈ Y → s.2.val ≠ (f (par v)).val
    let S₃ := (Y.filter fun v => (ob 1 (f v).val : Nm m) ∈ G₀).image fun v => (ob 1 (f v).val : Nm m)
    let S₄ := ((Icc 1 m).filter fun d => m - d ≤ k ∧ d ∉ lengths G Y f ∧ (ob 2 d : Nm m) ∉ G₀).image
      fun d => (ob 2 d : Nm m)
    let S₅ := ((lengths G Y f).filter fun d => (ob 2 d : Nm m) ∈ G₀).image fun d => (ob 2 d : Nm m)
    let F := Λᶜ \ Y
    let E := internal G Λᶜ \ internal G Y
    let Z := if m ≤ 4*k then F.image (fun v => (ob 0 (g v).val : Nm m)) ∪
      (F.image (fun v => (ob 1 (g v).val : Nm m)) ∪ E.image fun e => (ob 2 (partialLength g e) : Nm m)) else ∅
    have hsub : ((symmDiff (objs m (left G Λ par g)) G₀).filter fun v => dp v ≤ k ∧ ¬(v.1 = 1 ∧ v ∉ G₀)) ⊆
        S₁ ∪ (S₂ ∪ (S₃ ∪ (S₄ ∪ (S₅ ∪ Z)))) := by
      intro s hs'
      obtain ⟨s1, s2, s3⟩ := mem_filter.1 hs'
      have hZ (hh : m ≤ 4*dp s) (hin : s ∈ F.image (fun v => (ob 0 (g v).val : Nm m)) ∪
          (F.image (fun v => (ob 1 (g v).val : Nm m)) ∪
            E.image fun e => (ob 2 (partialLength g e) : Nm m))) : s ∈ Z := by
        show s ∈ ite _ _ _
        rw [if_pos (show m ≤ 4*k by omega)]; exact hin
      have hs2 := s.2.isLt
      obtain ⟨i, x⟩ := s
      have hmem : ((i, x) : Nm m) ∈ objs m (left G Λ par g) ↔ x.val ∈ left G Λ par g i := by
        rw [objs, mem_filter]; exact and_iff_right (mem_univ _)
      simp only [mem_union]
      have hi := i.isLt
      rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
      · rcases mem_symmDiff.1 s1 with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · rw [hmem] at t1
          obtain ⟨v, hv, hvx⟩ := mem_image.1 (show x.val ∈ Λ.image fun v => (g (par v)).val from t1)
          have hvx' : g (par v) = x := Fin.ext hvx
          by_cases hY : par v ∈ Y
          · left
            have e1 : f (par v) = x := by rw [← hg.agree (mem_coe.2 hY)]; exact hvx'
            refine mem_image.2 ⟨v, mem_filter.2 ⟨hv, hY, ?_⟩, ?_⟩
            · rw [e1, ob_fin]; exact t2
            · beta_reduce; rw [e1, ob_fin]
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hZ ?_ (mem_union_left _
              (mem_image.2 ⟨par v, mem_sdiff.2 ⟨hpC v hv, hY⟩, ?_⟩)))))))
            · obtain ⟨_, m1, m2⟩ := hmid (par v) (hpC v hv) hY
              rw [hvx'] at m1 m2
              show m ≤ 4*(if (0 : Fin 3) = 2 then _ else min x.val (m - x.val))
              rw [if_neg (by decide)]; omega
            · beta_reduce; rw [hvx', ob_fin]
        · right; left
          refine mem_filter.2 ⟨mem_univ _, t1, rfl, fun v hv hY hh => t2 ?_⟩
          rw [hmem]
          exact mem_image.2 ⟨v, hv, by rw [hg.agree (mem_coe.2 hY)]; exact hh.symm⟩
      · rcases mem_symmDiff.1 s1 with ⟨_, t2⟩ | ⟨t1, t2⟩
        · exact absurd ⟨rfl, t2⟩ s3
        · rw [hmem] at t2
          have t3 : x ∈ Λᶜ.image g := by
            refine Classical.byContradiction fun hh => t2 ?_
            exact mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hh⟩)
          obtain ⟨v, hv, hvx⟩ := mem_image.1 t3
          by_cases hY : v ∈ Y
          · right; right; left
            have e1 : f v = x := by rw [← hg.agree (mem_coe.2 hY)]; exact hvx
            refine mem_image.2 ⟨v, mem_filter.2 ⟨hY, ?_⟩, ?_⟩
            · rw [e1, ob_fin]; exact t1
            · beta_reduce; rw [e1, ob_fin]
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hZ ?_ (mem_union_right _ (mem_union_left _
              (mem_image.2 ⟨v, mem_sdiff.2 ⟨hv, hY⟩, ?_⟩))))))))
            · obtain ⟨_, m1, m2⟩ := hmid v hv hY
              rw [hvx] at m1 m2
              show m ≤ 4*(if (1 : Fin 3) = 2 then _ else min x.val (m - x.val))
              rw [if_neg (by decide)]; omega
            · beta_reduce; rw [hvx, ob_fin]
      · have s2' : m - x.val ≤ k := by
          have : dp ((2, x) : Nm m) = m - x.val := if_pos rfl
          rwa [this] at s2
        rcases mem_symmDiff.1 s1 with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · rw [hmem] at t1
          obtain ⟨u1, u2⟩ := mem_sdiff.1 (show x.val ∈ Icc 1 m \ lengths G Λᶜ g from t1)
          refine Or.inr (Or.inr (Or.inr (Or.inl (mem_image.2 ⟨x.val, mem_filter.2 ⟨u1, s2',
            fun hh => u2 (hlen _ hh), ?_⟩, ob_fin 2 x⟩))))
          rw [ob_fin]; exact t2
        · rw [hmem] at t2
          have hx1 := hs.base _ t1
          have t3 : x.val ∈ lengths G Λᶜ g := by
            refine Classical.byContradiction fun hh => t2 ?_
            exact mem_sdiff.2 ⟨mem_Icc.2 ⟨hx1, Nat.lt_succ_iff.1 hs2⟩, hh⟩
          obtain ⟨e, he, hex⟩ := mem_image.1 t3
          by_cases hY : e ∈ internal G Y
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_image.2 ⟨x.val, mem_filter.2 ⟨?_, ?_⟩,
              ob_fin 2 x⟩)))))
            · exact mem_image.2 ⟨e, hY, (same_length G hg.agree hY).symm.trans hex⟩
            · rw [ob_fin]; exact t1
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hZ ?_ (mem_union_right _ (mem_union_right _
              (mem_image.2 ⟨e, mem_sdiff.2 ⟨he, hY⟩, by rw [hex, ob_fin]⟩))))))))
            have hdp : dp ((2, x) : Nm m) = m - x.val := if_pos rfl
            rw [hdp, ← hex]
            obtain ⟨he1, he2⟩ := mem_inter.1 he
            induction e using Sym2.inductionOn with
            | _ a b =>
              obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.1 he2
              by_cases haY : a ∈ Y
              · have hbY : b ∉ Y := fun hh => hY (mem_inter.2 ⟨he1, mk_mem_sym2_iff.2 ⟨haY, hh⟩⟩)
                obtain ⟨_, m1, m2⟩ := hmid b hb hbY
                have h5 := mid_dist (y:=g a) m1 m2
                have h6 : partialLength g s(a, b) = distLabel (g b) (g a) := by
                  show distLabel (g a) (g b) = _
                  unfold distLabel; omega
                rw [h6]; exact h5
              · obtain ⟨_, m1, m2⟩ := hmid a ha haY
                exact mid_dist (y:=g b) m1 m2
    have k1 : (S₁.card : ℝ) ≤ ρ₁*J := (Nat.cast_le.2 card_image_le).trans h.parent
    have k2 : (S₂.card : ℝ) ≤ ρ₁*J := h.parent'
    have k3 : (S₃.card : ℝ) ≤ ρ₁*J := (Nat.cast_le.2 card_image_le).trans h.label
    have k4 : (S₄.card : ℝ) ≤ ρ₁*k := (Nat.cast_le.2 card_image_le).trans (h.len k h1 h2)
    have k5 : (S₅.card : ℝ) ≤ ρ₁*J := (Nat.cast_le.2 card_image_le).trans h.len'
    have k6 : (Z.card : ℝ) ≤ 20*ρ₁*k := by
      by_cases hh : m ≤ 4*k
      · have h3 : Z.card ≤ 5*F.card := by
          show (ite _ _ _ : Finset (Nm m)).card ≤ _
          rw [if_pos hh]
          have h4 := new_edges h.sub h.ord
          have h5 : E.card ≤ 3*F.card := h4
          have := (card_union_le (F.image (fun v => (ob 0 (g v).val : Nm m)))
            (F.image (fun v => (ob 1 (g v).val : Nm m)) ∪ E.image fun e => (ob 2 (partialLength g e) : Nm m)))
          have := (card_union_le (F.image (fun v => (ob 1 (g v).val : Nm m)))
            (E.image fun e => (ob 2 (partialLength g e) : Nm m)))
          have := card_image_le (s:=F) (f:=fun v => (ob 0 (g v).val : Nm m))
          have := card_image_le (s:=F) (f:=fun v => (ob 1 (g v).val : Nm m))
          have := card_image_le (s:=E) (f:=fun e => (ob 2 (partialLength g e) : Nm m))
          omega
        have h4 : (Z.card : ℝ) ≤ 5*(F.card : ℝ) := by exact_mod_cast h3
        have h5 : (F.card : ℝ) ≤ ρ₁*m := hf
        have h6 : (m:ℝ) ≤ 4*k := by exact_mod_cast hh
        have h7 := mul_le_mul_of_nonneg_left h6 hρ₁
        linarith only [h4, h5, h7]
      · have h3 : Z = ∅ := if_neg hh
        rw [h3, card_empty, Nat.cast_zero]; positivity
    have k7 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _)) _)) _))
    have k8 : (((symmDiff (objs m (left G Λ par g)) G₀).filter fun v =>
        dp v ≤ k ∧ ¬(v.1 = 1 ∧ v ∉ G₀)).card : ℝ) ≤ ((_ : ℕ) : ℝ) := Nat.cast_le.2 k7
    push_cast at k8
    have k9 : (if c/8*m ≤ k then 2*((⌊3*ρ₁*m⌋₊ : ℕ) : ℝ) else 0) ≤ 48*ρ₁/c*k := by
      split
      · next hh =>
        have h3 : ((⌊3*ρ₁*m⌋₊ : ℕ) : ℝ) ≤ 3*ρ₁*m := Nat.floor_le (by positivity)
        have h4 : 48*ρ₁/c*(c/8*m) ≤ 48*ρ₁/c*k := mul_le_mul_of_nonneg_left hh hq0
        have h5 : 48*ρ₁/c*(c/8*m) = 6*ρ₁*m := by field_simp; ring
        linarith only [h3, h4, h5]
      · positivity
    have k10 : ρ₁*J ≤ ρ₁*k := mul_le_mul_of_nonneg_left hk0 hρ₁
    have k11 := mul_le_mul_of_nonneg_right hρc hk1
    have k12 : 0 ≤ ρ₁*k := mul_nonneg hρ₁ hk1
    linarith only [k8, k1, k2, k3, k4, k5, k6, k9, k10, k11, k12]

end LargeTrees.Place
