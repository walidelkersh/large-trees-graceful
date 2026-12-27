import LargeTrees.Place.Assemble
import LargeTrees.Place.LocalEvents

/-!
# Loads suffice

`graceful_of_plan`: a fractional choice of placements over a fixed start, with token loads at most the
token probabilities and with small shortfalls (`Loads`), makes the tree graceful.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

variable {m H : ℕ} {C : Colours m H} {E ι : Type} [Fintype E] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph (Fin (m+1))} {Λ Y₀ R : Finset (Fin (m+1))} {par f₀ n : Fin (m+1) → Fin (m+1)}
  {s : E → Finset (Tok m H ι)} {w : E → ℝ} {Z : E → Finset (Fin (m+1))}
  {g : E → Fin (m+1) → Fin (m+1)} {J r : ℕ} {ρ₁ η γ : ℝ}

/-- Lengths of a placement with deficit at most `k`. -/
def upTo (G : SimpleGraph (Fin (m+1))) (Y₀ : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1))
    (Z : Finset (Fin (m+1))) (g : Fin (m+1) → Fin (m+1)) (k : ℕ) : ℕ :=
  ((fresh G Y₀ f₀ Z g).filter fun d => m ≤ d + k).card

/-- Shortfalls of the fractional choice. -/
structure Loads (C : Colours m H) (G : SimpleGraph (Fin (m+1))) (Λ : Finset (Fin (m+1)))
    (par : Fin (m+1) → Fin (m+1)) (Y₀ : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1))
    (R : Finset (Fin (m+1))) (n : Fin (m+1) → Fin (m+1)) (s : E → Finset (Tok m H ι)) (w : E → ℝ)
    (Z : E → Finset (Fin (m+1))) (g : E → Fin (m+1) → Fin (m+1)) (J r : ℕ) (ρ₁ η γ : ℝ) : Prop where
  total : ∑ e, w e ≤ 2*m
  size : ∀ e, (Z e).card ≤ r ∧ (fresh G Y₀ f₀ (Z e) (g e)).card ≤ r
  start : (Y₀.card : ℝ) ≤ ρ₁/4*J
  leaves : (Λ.card : ℝ) ≤ C.q*m + ρ₁/2*m
  free : ((Λᶜ \ Y₀).card : ℝ) ≤ ∑ e, w e*(Z e).card + ρ₁/2*m
  anch : C.q*m ≤ ∑ e, w e*((Z e).filter fun u => u ∈ Λ.image par).card + ρ₁/2*J
  len : ∀ k, J ≤ k → k ≤ m → ∑ d ∈ (Icc 1 m).filter (fun d => m ≤ d + k), (1 - C.pd d) ≤
    ∑ e, w e*upTo G Y₀ f₀ (Z e) (g e) k + ρ₁/4*k
  top : ((((Icc 1 m).filter fun d => m < d + J) \ lengths G Y₀ f₀).card : ℝ) ≤
    ∑ e, w e*((fresh G Y₀ f₀ (Z e) (g e)).filter fun d => m < d + J).card + η*m
  rep : ∀ d, d ≤ m → m < d + J → d ∉ lengths G Y₀ f₀ → γ*m ≤ ((R.filter fun r =>
    ∃ x : Fin (m+1), 1 ≤ x.val ∧ x ∉ Y₀.image f₀ ∧ distLabel x (f₀ r) = d).card : ℝ)
  ord : ∀ M, Matching s M → ∀ Q ⊆ R, ∀ v ∈ Λᶜ \ (Y₀ ∪ M.biUnion Z ∪ Q.image n),
    (previous G (Y₀ ∪ M.biUnion Z ∪ Q.image n) v).card ≤ 2
  parity : (∃ v ∈ Λᶜ, Even (G.degree v) ∧ v ∉ Y₀ ∧ (∀ e, v ∉ Z e) ∧ v ∉ R.image n) ∨
      ((∀ v ∈ Λᶜ, Even (G.degree v) → v ∈ Y₀) ∧
        (∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), (f₀ v).val) % 2 = 0)

/-- Integer 0 is not coloured. -/
theorem not_sel {x : Fin (m+1)} (hx : x.val = 0) {z : Col H} (hz : (C.P x).mass z ≠ 0) (i : Fin 3) :
    ¬ Colours.sel H z i := by
  have h1 : (hue (C.qq x) (C.pp x) (C.qq_nn x) (C.qq_le x) (C.pp_nn x) (C.pp_le x)).mass z.1 ≠ 0 :=
    fun h => hz (by show _ * _ = _; rw [h, zero_mul])
  have hq : C.qq x = 0 := if_pos hx
  have hp : C.pp x = 0 := if_pos hx
  simp only [hue, hq, hp] at h1
  have h2 : ¬ z.1.1 = 0 ∧ z.1.2 = false ∧ ¬ z.1.1 = 1 := by simpa using h1
  fin_cases i <;> simp [Colours.sel, h2]

theorem base_ok {y : Fin (m+1) → Col H} (hy : ∀ x, (C.P x).mass (y x) ≠ 0) :
    ∀ o ∈ drawn (Colours.sel H) y, 1 ≤ o.2.val := fun o ho => by
  by_contra h0
  exact not_sel (by omega) (hy o.2) o.1 (mem_drawn.1 ho)
theorem over_start {Z' : Finset (Fin (m+1))} {g' : Fin (m+1) → Fin (m+1)} (hd : Disjoint Z' Y₀) :
    Set.EqOn (over f₀ Z' g') f₀ ↑Y₀ := fun _ hv =>
  if_neg fun h => disjoint_left.1 hd h (mem_coe.1 hv)

/-- New lengths differ from the old ones. -/
theorem fresh_disj {Z' : Finset (Fin (m+1))} {g' : Fin (m+1) → Fin (m+1)} (hd : Disjoint Z' Y₀)
    (h : Valid G (Y₀ ∪ Z') (over f₀ Z' g')) : Disjoint (fresh G Y₀ f₀ Z' g') (lengths G Y₀ f₀) := by
  rw [disjoint_left]
  intro d h1 h2
  obtain ⟨a, ha, rfl⟩ := mem_image.1 h1
  obtain ⟨b, hb, hab⟩ := mem_image.1 h2
  obtain ⟨ha1, ha2⟩ := mem_sdiff.1 ha
  have h3 : b = a := h.diff (mem_coe.2 (internal_mono G subset_union_left hb)) (mem_coe.2 ha1)
    ((same_length G (over_start hd) hb).trans hab)
  exact ha2 (h3 ▸ hb)

theorem dist_unique {x y y' : Fin (m+1)} {d : ℕ} (hd : m < 2*d) (h : distLabel x y = d)
    (h' : distLabel x y' = d) : y = y' := by
  have := x.isLt
  have := y.isLt
  have := y'.isLt
  unfold distLabel at h h'
  exact Fin.ext (by omega)

theorem dist_unique' {x x' y : Fin (m+1)} {d : ℕ} (hd : m < 2*d) (h : distLabel x y = d)
    (h' : distLabel x' y = d) : x = x' := by
  have := x.isLt
  have := x'.isLt
  have := y.isLt
  unfold distLabel at h h'
  exact Fin.ext (by omega)

theorem prob_mem (C : Colours m H) (o : Nm m) :
    prob (product C.P) (fun y => o ∈ drawn (Colours.sel H) y) = pr C.P (Colours.sel H) o := by
  rw [← LargeTrees.Rows.mean_one, prob_eq]
  congr 1
  funext y
  exact if_congr mem_drawn rfl rfl

theorem pr_zero (C : Colours m H) (i : Fin 3) (x : Fin (m+1)) (hx : x.val = 0) :
    pr C.P (Colours.sel H) (i, x) = 0 := by
  unfold pr
  refine sum_eq_zero fun z _ => ?_
  dsimp only
  by_cases h : (C.P x).mass z = 0
  · rw [h, zero_mul]
  · rw [if_neg (not_sel hx h i), mul_zero]

/-- Edits stay edits for a larger budget. -/
theorem edits_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') {X : Fin 3 → Finset ℕ} {G₀ : Finset (Nm m)}
    (hX : Edits m J ρ X G₀) : Edits m J ρ' X G₀ :=
  ⟨hX.lab, hX.len, hX.size, hX.even, fun k h1 h2 => (hX.few k h1 h2).trans
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k))⟩

/-- Numbers with a given window, over `Fin (m+1)` and over `ℕ`. -/
theorem window_sum (φ : ℕ → ℝ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ x ∈ univ.filter (fun x : Fin (m+1) => 1 ≤ x.val ∧ Q x.val), φ x.val =
      ∑ d ∈ (Icc 1 m).filter Q, φ d := by
  refine sum_bij (fun x _ => x.val) (fun x hx => ?_) (fun x _ x' _ h => Fin.ext h)
    (fun d hd => ?_) fun _ _ => rfl
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    exact mem_filter.2 ⟨mem_Icc.2 ⟨h1, Nat.lt_succ_iff.1 x.isLt⟩, h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hd
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    exact ⟨⟨d, Nat.lt_succ_of_le h4⟩, mem_filter.2 ⟨mem_univ _, h3, h2⟩, rfl⟩

/-- Labels that realise the length `d` at a prepared vertex. -/
def fits (Y₀ R : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1)) (d : ℕ) : Finset (Fin (m+1)) :=
  univ.filter fun x => 1 ≤ x.val ∧ x ∉ Y₀.image f₀ ∧ ∃ r ∈ R, distLabel x (f₀ r) = d

section det
variable {M : Finset E} {G₀ : Finset (Nm m)} {y : Fin (m+1) → Col H} {ρr ρ c : ℝ}

omit [Fintype E] in
theorem fresh_pos (hgl : Glue G Y₀ f₀ M Z g) {e : E} (he : e ∈ M) {d : ℕ}
    (hd : d ∈ fresh G Y₀ f₀ (Z e) (g e)) : d ∈ Icc 1 m := by
  refine mem_Icc.2 ⟨?_, fresh_le hd⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hd
  have ha := (mem_sdiff.1 ha).1
  induction a using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨h7, h8⟩ := mem_inter.1 ha
    obtain ⟨hi, hj⟩ := mk_mem_sym2_iff.1 h8
    have h9 : over f₀ (Z e) (g e) i ≠ over f₀ (Z e) (g e) j := fun h => G.ne_of_adj
      (G.mem_edgeSet.1 (mem_edgeFinset.1 h7)) ((hgl.ok e he).inj (mem_coe.2 hi) (mem_coe.2 hj) h)
    have h10 : (over f₀ (Z e) (g e) i).val ≠ (over f₀ (Z e) (g e) j).val := fun h => h9 (Fin.ext h)
    show 1 ≤ distLabel (over f₀ (Z e) (g e) i) (over f₀ (Z e) (g e) j)
    unfold distLabel; omega

omit [Fintype E] in
/-- Unused lengths and lengths of the placements are disjoint. -/
theorem split_card (hgl : Glue G Y₀ f₀ M Z g) (Q : ℕ → Prop) [DecidablePred Q] {U W : Finset ℕ} (hU : U ⊆ W)
    (hU' : ∀ d ∈ U, ∀ e ∈ M, d ∉ fresh G Y₀ f₀ (Z e) (g e))
    (hW : ∀ e ∈ M, (fresh G Y₀ f₀ (Z e) (g e)).filter Q ⊆ W) :
    (U.card : ℝ) + ∑ e ∈ M, (((fresh G Y₀ f₀ (Z e) (g e)).filter Q).card : ℝ) ≤ W.card := by
  have h : U.card + ∑ e ∈ M, ((fresh G Y₀ f₀ (Z e) (g e)).filter Q).card ≤ W.card := by
    rw [← card_biUnion fun e he e' he' hne => (hgl.lens e he e' he' hne).mono
      (filter_subset _ _) (filter_subset _ _), ← card_union_of_disjoint]
    · exact card_le_card (union_subset hU (biUnion_subset.2 hW))
    · rw [disjoint_left]
      intro d h7 h8
      obtain ⟨e, he, h9⟩ := mem_biUnion.1 h8
      exact hU' d h7 e he (mem_filter.1 h9).1
  exact_mod_cast h

omit [Fintype ι] in
/-- **A rounded choice with typical counts gives a graceful labelling.** -/
theorem of_round (hT : G.IsTree) (hΛ : Pendant G Λ par) (hPc : Pieces C G Λ par Y₀ f₀ s Z g)
    (hR : Ready G Λ Y₀ Z R n) (hL : Loads C G Λ par Y₀ f₀ R n s w Z g J r ρ₁ η γ)
    (hM : Matching s M) (hav : ∀ e ∈ M, ∀ t ∈ s e, C.av y t) (hG₀ : G₀ = drawn (Colours.sel H) y)
    (hbase : ∀ o ∈ G₀, 1 ≤ o.2.val) (hρ₁ : 0 < ρ₁) (hη : 0 ≤ η) (hηJ : 8*(η*m) ≤ ρ₁*J)
    (hηγ : 8*η ≤ C.q*γ) (hJ4 : 4*J ≤ m) (g0 : 1 ≤ m) (hc0 : 0 < c) (hc1 : c ≤ 4/5) (hρ2 : 8*ρ ≤ c)
    (hρ₁e : 26*ρ₁ + 48*ρ₁/c ≤ ρ) (hcm : 12 ≤ c*m)
    (o0 : ∑ e, w e*(Z e).card - η*m ≤ ∑ e ∈ M, ((Z e).card : ℝ))
    (o1 : ∑ e, w e*((Z e).filter fun u => u ∈ Λ.image par).card - η*m ≤
      ∑ e ∈ M, (((Z e).filter fun u => u ∈ Λ.image par).card : ℝ))
    (o2 : ∑ e, w e*((fresh G Y₀ f₀ (Z e) (g e)).filter fun d => m < d + J).card - η*m ≤
      ∑ e ∈ M, (((fresh G Y₀ f₀ (Z e) (g e)).filter fun d => m < d + J).card : ℝ))
    (o3 : ∀ k ≤ m, ∑ e, w e*upTo G Y₀ f₀ (Z e) (g e) k - η*m ≤
      ∑ e ∈ M, (upTo G Y₀ f₀ (Z e) (g e) k : ℝ))
    (cA : ((univ.filter fun x : Fin (m+1) => ((0, x) : Nm m) ∈ G₀).card : ℝ) ≤ C.q*m + η*m)
    (cP : C.q*m - η*m ≤ ((univ.filter fun x : Fin (m+1) => ((1, x) : Nm m) ∈ G₀).card : ℝ))
    (cD : ∀ k ≤ m, ∑ d ∈ (Icc 1 m).filter (fun d => m ≤ d + k), C.pd d - η*m ≤
      (((Icc 1 m).filter fun d => m ≤ d + k ∧ (ob 2 d : Nm m) ∈ G₀).card : ℝ))
    (cR : ∀ d ≤ m, C.q*(fits Y₀ R f₀ d).card - η*m ≤
      (((fits Y₀ R f₀ d).filter fun x => ((1, x) : Nm m) ∈ G₀).card : ℝ))
    (hserv : Served m c G₀) (hrow : ∀ X, Edits m J ρ X G₀ → (objs m X).val ∈ (num m).T) :
    Graceful G := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast g0
  have hgl := hPc.glue hM hav
  have hηm : 0 ≤ η*m := mul_nonneg hη hm0.le
  have hJm : (J:ℝ) ≤ m := by exact_mod_cast (by omega : J ≤ m)
  have hρJ : 0 ≤ ρ₁*J := by positivity
  have hρm : ρ₁*J ≤ ρ₁*m := mul_le_mul_of_nonneg_left hJm hρ₁.le
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁, Y₁ = Y₀ ∪ M.biUnion Z := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = glued f₀ M Z g := ⟨_, rfl⟩
  have hlens : lengths G Y₁ F = lengths G Y₀ f₀ ∪ M.biUnion fun e => fresh G Y₀ f₀ (Z e) (g e) := by
    rw [hY₁, hF]; exact hgl.lengths_eq
  have hfl {e} (he : e ∈ M) {d} (hd : d ∈ fresh G Y₀ f₀ (Z e) (g e)) : d ∈ lengths G Y₁ F := by
    rw [hlens]; exact mem_union_right _ (mem_biUnion.2 ⟨e, he, hd⟩)
  have hfr {e} (he : e ∈ M) {d} (hd : d ∈ fresh G Y₀ f₀ (Z e) (g e)) : (ob 2 d : Nm m) ∉ G₀ := by
    obtain ⟨t, ht, h7⟩ := hPc.len e d hd
    rw [hG₀]
    exact disjoint_left.1 (Colours.own_free (hav e he t ht)) h7
  obtain ⟨B, hB⟩ : ∃ B, B = (Icc 1 m).filter fun d => m < d + J ∧ d ∉ lengths G Y₁ F := ⟨_, rfl⟩
  -- few missing long lengths
  have hB0 {d} (hd : d ∈ B) : d ∉ lengths G Y₀ f₀ := fun h => by
    rw [hB] at hd
    exact (mem_filter.1 hd).2.2 (by rw [hlens]; exact mem_union_left _ h)
  have hBc : (B.card : ℝ) ≤ 2*(η*m) := by
    have h1 := split_card hgl (fun d => m < d + J) (U:=B)
      (W:=((Icc 1 m).filter fun d => m < d + J) \ lengths G Y₀ f₀) (fun d hd => by
        have h2 := hB0 hd
        rw [hB] at hd
        obtain ⟨h3, h4, _⟩ := mem_filter.1 hd
        exact mem_sdiff.2 ⟨mem_filter.2 ⟨h3, h4⟩, h2⟩) (fun d hd e he h2 => by
        rw [hB] at hd
        exact (mem_filter.1 hd).2.2 (hfl he h2)) (fun e he d hd => by
        obtain ⟨h2, h3⟩ := mem_filter.1 hd
        exact mem_sdiff.2 ⟨mem_filter.2 ⟨fresh_pos hgl he h2, h3⟩, disjoint_left.1
          (fresh_disj (hPc.out e) (hPc.ok e)) h2⟩)
    linarith only [h1, hL.top, o2]
  have hstate : ∃ Y f, Stage G Λ par J ρ₁ G₀ Y f := by
    refine assemble hT hΛ hPc hM hav hG₀ hbase hR (by omega) hY₁ hF hB ?_ ?_ ?_ ?_
      (fun Q hQ v hv => by rw [hY₁] at hv ⊢; exact hL.ord M hM Q hQ v hv) ?_ ?_
    · linarith only [hL.start, hBc, hηJ, hηm]
    · have h1 : (Λᶜ \ Y₁).card + ∑ e ∈ M, (Z e).card ≤ (Λᶜ \ Y₀).card := by
        rw [← card_biUnion fun e he e' he' hne => hgl.apart e he e' he' hne, ← card_union_of_disjoint]
        · refine card_le_card (union_subset (sdiff_subset_sdiff Subset.rfl ?_) fun v hv => ?_)
          · rw [hY₁]; exact subset_union_left
          · obtain ⟨e, _, hv⟩ := mem_biUnion.1 hv
            exact mem_sdiff.2 ⟨hPc.sub e hv, disjoint_left.1 (hPc.out e) hv⟩
        · rw [disjoint_left]
          intro v hv hv'
          exact (mem_sdiff.1 hv).2 (by rw [hY₁]; exact mem_union_right _ hv')
      have h2 := (Nat.cast_le (α:=ℝ)).2 h1
      push_cast at h2
      linarith only [h2, hL.free, o0, hηJ, hηm, hρm]
    · have h1 : (univ.filter fun o : Nm m => o ∈ G₀ ∧ o.1 = 0).card ≤
          (univ.filter fun x : Fin (m+1) => ((0, x) : Nm m) ∈ G₀).card := by
        refine card_le_card_of_injOn Prod.snd (fun o ho => ?_) fun o ho o' ho' h => ?_
        · obtain ⟨h2, h3⟩ := (mem_filter.1 ho).2
          exact mem_filter.2 ⟨mem_univ _, by rw [← h3]; exact h2⟩
        · exact Prod.ext ((mem_filter.1 ho).2.2.trans (mem_filter.1 ho').2.2.symm) h
      have h2 : ∑ e ∈ M, ((Z e).filter fun u => u ∈ Λ.image par).card ≤
          (univ.filter fun u => u ∈ Λ.image par ∧ u ∈ Y₁).card := by
        rw [← card_biUnion fun e he e' he' hne => (hgl.apart e he e' he' hne).mono
          (filter_subset _ _) (filter_subset _ _)]
        refine card_le_card fun v hv => ?_
        obtain ⟨e, he, hv⟩ := mem_biUnion.1 hv
        obtain ⟨h3, h4⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨mem_univ _, h4, by
          rw [hY₁]; exact mem_union_right _ (mem_biUnion.2 ⟨e, he, h3⟩)⟩
      have h3 := (Nat.cast_le (α:=ℝ)).2 h1
      have h4 := (Nat.cast_le (α:=ℝ)).2 h2
      push_cast at h4
      linarith only [h3, h4, cA, o1, hL.anch, hηJ, hηm]
    · intro k hk hk'
      have h1 := split_card hgl (fun d => m ≤ d + k) (U:=(Icc 1 m).filter fun d =>
          m - d ≤ k ∧ d ∉ lengths G Y₁ F ∧ (ob 2 d : Nm m) ∉ G₀)
        (W:=((Icc 1 m).filter fun d => m ≤ d + k).filter fun d => ¬ (ob 2 d : Nm m) ∈ G₀) (fun d hd => by
          obtain ⟨h2, h3, _, h4⟩ := mem_filter.1 hd
          exact mem_filter.2 ⟨mem_filter.2 ⟨h2, by omega⟩, h4⟩) (fun d hd e he h2 =>
          (mem_filter.1 hd).2.2.1 (hfl he h2)) (fun e he d hd => by
          obtain ⟨h2, h3⟩ := mem_filter.1 hd
          exact mem_filter.2 ⟨mem_filter.2 ⟨fresh_pos hgl he h2, h3⟩, hfr he h2⟩)
      have h2 := filter_card_add_filter_neg_card_eq_card
        (s:=(Icc 1 m).filter fun d => m ≤ d + k) (fun d => (ob 2 d : Nm m) ∈ G₀)
      have h3 := cD k hk'
      rw [← filter_filter] at h3
      have h4 := hL.len k hk hk'
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h4
      have h5 := o3 k hk'
      unfold upTo at h4 h5
      have h6 := (Nat.cast_inj (R:=ℝ)).2 h2
      push_cast at h6
      have h7 : ρ₁*J ≤ ρ₁*k := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hρ₁.le
      linarith only [h1, h3, h4, h5, h6, h7, hηJ, hηm]
    · intro d hd
      have h0 := hB0 hd
      rw [hB] at hd
      obtain ⟨h1, h2, _⟩ := mem_filter.1 hd
      have h1' := (mem_Icc.1 h1).2
      have hd2 : m < 2*d := by omega
      have h3 := hL.rep d h1' h2 h0
      -- as many labels as prepared vertices
      have h4 : (R.filter fun r => ∃ x : Fin (m+1), 1 ≤ x.val ∧ x ∉ Y₀.image f₀ ∧
          distLabel x (f₀ r) = d).card ≤ (fits Y₀ R f₀ d).card := by
        have h5 (r) (hr : r ∈ R.filter fun r => ∃ x : Fin (m+1), 1 ≤ x.val ∧ x ∉ Y₀.image f₀ ∧
          distLabel x (f₀ r) = d) := (mem_filter.1 hr).2
        choose! x hx using h5
        refine card_le_card_of_injOn x (fun r hr => ?_) fun r hr r' hr' h => ?_
        · obtain ⟨h6, h7, h8⟩ := hx r hr
          exact mem_filter.2 ⟨mem_univ _, h6, h7, r, (mem_filter.1 hr).1, h8⟩
        · have h6 := (hx r hr).2.2
          have h7 := (hx r' hr').2.2
          rw [← h] at h7
          exact hPc.base.inj (mem_coe.2 (hR.mem r (mem_filter.1 hr).1).1)
            (mem_coe.2 (hR.mem r' (mem_filter.1 hr').1).1) (dist_unique hd2 h6 h7)
      have h5 : ((fits Y₀ R f₀ d).filter fun x => ((1, x) : Nm m) ∈ G₀).card ≤
          (R.filter fun r => ∃ x : Fin (m+1), ((ob 1 x.val : Nm m) ∈ G₀ ∧ x ∉ Y₀.image f₀) ∧
            distLabel x (f₀ r) = d).card := by
        have h6 (x) (hx : x ∈ (fits Y₀ R f₀ d).filter fun x => ((1, x) : Nm m) ∈ G₀) :
            ∃ r ∈ R, distLabel x (f₀ r) = d := (mem_filter.1 (mem_filter.1 hx).1).2.2.2
        choose! ρ' hρ' using h6
        refine card_le_card_of_injOn ρ' (fun x hx => ?_) fun x hx x' hx' h => ?_
        · obtain ⟨h7, h8⟩ := mem_filter.1 (mem_coe.1 hx)
          exact mem_filter.2 ⟨(hρ' x hx).1, x, ⟨by rw [ob_fin]; exact h8, (mem_filter.1 h7).2.2.1⟩,
            (hρ' x hx).2⟩
        · have h7 := (hρ' x hx).2
          have h8 := (hρ' x' hx').2
          rw [← h] at h8
          exact dist_unique' hd2 h7 h8
      have h6 := (Nat.cast_le (α:=ℝ)).2 h4
      have h7 := (Nat.cast_le (α:=ℝ)).2 h5
      have h8 := cR d h1'
      have h9 := mul_le_mul_of_nonneg_left (h3.trans h6) C.q0.le
      have h10 := mul_le_mul_of_nonneg_right hηγ hm0.le
      have h11 : (2*B.card : ℝ) ≤ ((R.filter fun r => ∃ x : Fin (m+1), ((ob 1 x.val : Nm m) ∈ G₀ ∧
          x ∉ Y₀.image f₀) ∧ distLabel x (f₀ r) = d).card : ℝ) := by
        linarith only [h7, h8, h9, h10, hBc, hηm]
      exact_mod_cast h11
    · refine hL.parity.imp_left fun ⟨v, h1, h2, h3, h4, h5⟩ => ⟨v, h1, h2, fun h6 => ?_, h5⟩
      rw [hY₁] at h6
      rcases mem_union.1 h6 with h6 | h6
      · exact h3 h6
      · obtain ⟨e, _, h6⟩ := mem_biUnion.1 h6
        exact h4 e h6
  obtain ⟨Y, f, hS⟩ := hstate
  refine hS.graceful hT hΛ ⟨hbase, ?_, hserv.1, hserv.2⟩ hρ₁.le hc0 hc1 hρ2 hρ₁e hcm g0 (by omega) hrow
  simp only [ob_fin]
  linarith only [cP, hL.leaves, hηJ, hηm, hρm]

end det

end LargeTrees.Place
