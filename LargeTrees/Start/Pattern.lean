import LargeTrees.Place.Offsets

/-!
# Random patterns

`pattern`: random placements with independent uniform coordinates, whose expected token loads are at most one and whose
token probabilities are small, contain a nearly full system of placements with pairwise disjoint tokens.
-/

noncomputable section

namespace LargeTrees.Start
open Finset Function RandomTree.Colour RandomTree.Rounding LargeTrees.Rows LargeTrees.Round LargeTrees.Place Real
open scoped Classical

variable {O V At T : Type} [Fintype O] [Fintype V] [DecidableEq V] [Fintype At] [Nonempty At] [Fintype T] [DecidableEq T]
  {w : ℕ}

/-- Tokens of a placement determined by few coordinates each. -/
structure Local (tok : O → (V → Fin w) → At → T) (sup : At → Finset V) (k₁ : ℕ) : Prop where
  ne : ∀ a, (sup a).Nonempty
  off : ∀ o X a, ∀ v ∉ sup a, ∀ j, tok o (update X v j) a = tok o X a
  few : ∀ o X a, ∀ v ∈ sup a, ∀ t, (univ.filter fun j => tok o (update X v j) a = t).card ≤ k₁
  cross : ∀ a a', a ≠ a' → (∃ v ∈ sup a, v ∉ sup a') ∨ ∃ v ∈ sup a', v ∉ sup a

variable {tok : O → (V → Fin w) → At → T} {sup : At → Finset V} {k₁ : ℕ} (hw : 0 < w)

omit [Fintype O] [Fintype At] [Nonempty At] [Fintype T] in
theorem Local.one (h : Local tok sup k₁) (o : O) (a : At) (t : T) :
    prob (offs V w hw) (fun X => tok o X a = t) ≤ (k₁:ℝ)/w := by
  obtain ⟨v, hv⟩ := h.ne a
  have h1 := one_offset hw v (Q:=fun X => tok o X a = t) (Q':=fun _ => True) (k:=k₁)
    (fun X => ⟨_, h.few o X a v hv t, fun j hj => mem_filter.2 ⟨mem_univ _, hj⟩⟩) fun _ _ _ => trivial
  exact h1.trans (mul_le_of_le_one_right (by positivity) (prob_one_le _ _))

omit [Fintype O] [Fintype At] [Nonempty At] [Fintype T] in
theorem Local.two (h : Local tok sup k₁) (o : O) {a a' : At} (hne : a ≠ a') (t t' : T) :
    prob (offs V w hw) (fun X => tok o X a = t ∧ tok o X a' = t') ≤ (k₁:ℝ)/w*((k₁:ℝ)/w) := by
  have key {a a' : At} {t t' : T} {v : V} (hv : v ∈ sup a) (hv' : v ∉ sup a') :
      prob (offs V w hw) (fun X => tok o X a = t ∧ tok o X a' = t') ≤ (k₁:ℝ)/w*((k₁:ℝ)/w) := by
    have h1 := one_offset hw v (Q:=fun X => tok o X a = t ∧ tok o X a' = t') (Q':=fun X => tok o X a' = t')
      (k:=k₁) (fun X => ⟨_, h.few o X a v hv t, fun j hj => mem_filter.2 ⟨mem_univ _, hj.1⟩⟩)
      fun X j hj => (h.off o X a' v hv' j).symm.trans hj.2
    exact h1.trans (mul_le_mul_of_nonneg_left (h.one hw o a' t') (by positivity))
  rcases h.cross a a' hne with ⟨v, hv, hv'⟩ | ⟨v, hv, hv'⟩
  · exact key hv hv'
  · exact (prob_le _ fun _ h => h.symm).trans (key (t:=t') (t':=t) hv hv')

omit [Fintype O] [Fintype At] [Nonempty At] [Fintype T] in
theorem Local.coll (h : Local tok sup k₁) (o : O) {a a' : At} (hne : a ≠ a') :
    prob (offs V w hw) (fun X => tok o X a = tok o X a') ≤ (k₁:ℝ)/w := by
  have key {a a' : At} {v : V} (hv : v ∈ sup a) (hv' : v ∉ sup a') :
      prob (offs V w hw) (fun X => tok o X a = tok o X a') ≤ (k₁:ℝ)/w := by
    have h1 := one_offset hw v (Q:=fun X => tok o X a = tok o X a') (Q':=fun _ => True) (k:=k₁)
      (fun X => ⟨_, h.few o X a v hv (tok o X a'), fun j hj => mem_filter.2 ⟨mem_univ _,
        hj.trans (h.off o X a' v hv' j)⟩⟩) fun _ _ _ => trivial
    exact h1.trans (mul_le_of_le_one_right (by positivity) (prob_one_le _ _))
  rcases h.cross a a' hne with ⟨v, hv, hv'⟩ | ⟨v, hv, hv'⟩
  · exact key hv hv'
  · exact (prob_le _ fun _ h => h.symm).trans (key hv hv')

abbrev Pl (tok : O → (V → Fin w) → At → T) := {p : O × (V → Fin w) // Injective (tok p.1 p.2)}

omit [Nonempty At] [Fintype T] in
theorem sum_Pl (n₀ : ℝ) (f : O → (V → Fin w) → ℝ) :
    ∑ e : Pl tok, n₀*(offs V w hw).mass e.1.2 * f e.1.1 e.1.2 =
      ∑ o, n₀*mean (offs V w hw) fun X => if Injective (tok o X) then f o X else 0 := by
  let q : O × (V → Fin w) → ℝ := fun e => n₀*(offs V w hw).mass e.2 * f e.1 e.2
  have h1 : ∑ e : Pl tok, q e.1 = ∑ e ∈ univ.filter (fun e : O × (V → Fin w) => Injective (tok e.1 e.2)), q e :=
    (sum_subtype _ (fun e => by simp) q).symm
  show ∑ e : Pl tok, q e.1 = _
  rw [h1, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  unfold mean
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  dsimp only [q]
  split <;> ring

/-- **Nearly full patterns.** -/
theorem pattern {k : ℕ} (hk : 1 ≤ k) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ (O V At T : Type) [Fintype O] [Fintype V] [DecidableEq V] [Fintype At] [Nonempty At]
      [Fintype T] [DecidableEq T] (w : ℕ) (hw : 0 < w) (tok : O → (V → Fin w) → At → T) (sup : At → Finset V)
      (k₁ : ℕ) (n₀ : ℝ), Local tok sup k₁ → Fintype.card O ≤ k → Fintype.card At ≤ k → N₀ ≤ n₀ →
      (k₁:ℝ)/w ≤ R/n₀ → (∀ t, ∑ o, ∑ a, n₀*prob (offs V w hw) (fun X => tok o X a = t) ≤ 1) →
      ∃ M : Finset (O × (V → Fin w)), (∀ p ∈ M, Injective (tok p.1 p.2)) ∧
        (∀ p ∈ M, ∀ p' ∈ M, p ≠ p' → ∀ a a', tok p.1 p.2 a ≠ tok p'.1 p'.2 a') ∧
        Fintype.card O*n₀ - ε*n₀ ≤ M.card := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := one_pos.trans_le hk'
  obtain ⟨q, γ, hq, hγ, main⟩ := round_many (k:=k) (K:=k) (ε:=ε/2) hk' hk0 (by positivity)
  refine ⟨max (k*(k^2*R^2)/q) (max ((log 3+1)/γ) (2*(k*(k^2*R))/ε)) + 1, by positivity, ?_⟩
  intro O V At T _ _ _ _ _ _ _ w hw tok sup k₁ n₀ hL hO hA hn hp hload
  have e1 := (le_max_left _ _).trans ((le_add_of_nonneg_right zero_le_one).trans hn)
  have e2 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans hn))
  have e3 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans hn))
  have hn0 : 0 < n₀ := lt_of_lt_of_le (by positivity) hn
  have hO' : (Fintype.card O : ℝ) ≤ k := by exact_mod_cast hO
  have hA' : (Fintype.card At : ℝ) ≤ k := by exact_mod_cast hA
  have hpk : (0:ℝ) ≤ (k₁:ℝ)/w := by positivity
  let s : Pl tok → Finset T := fun e => univ.image (tok e.1.1 e.1.2)
  let W : Pl tok → ℝ := fun e => n₀*(offs V w hw).mass e.1.2
  have hW (e) : 0 ≤ W e := mul_nonneg hn0.le ((offs V w hw).pos _)
  have pn (U : (V → Fin w) → Prop) : 0 ≤ prob (offs V w hw) U := prob_nn _ _
  have ld (t : T) : load s W t ≤ 1 := by
    refine le_trans ?_ (hload t)
    refine (sum_Pl (tok:=tok) hw n₀ fun o X => if t ∈ univ.image (tok o X) then (1:ℝ) else 0).trans_le ?_
    refine sum_le_sum fun o _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hn0.le
    refine le_trans ?_ (prob_union (offs V w hw) (fun X => t ∈ univ.image (tok o X)) univ
      (fun a X => tok o X a = t) fun X hX => ?_)
    · rw [prob_eq]
      refine RandomTree.Colour.mono _ fun X => ?_
      split
      · exact le_rfl
      · split <;> norm_num
    · obtain ⟨a, h1, h2⟩ := mem_image.1 hX
      exact ⟨a, h1, h2⟩
  have lk (t t' : T) (hne : t ≠ t') : link s W t t' ≤ q := by
    have h1 : link s W t t' = ∑ e : Pl tok, n₀*(offs V w hw).mass e.1.2 *
        (fun o X => if t ∈ univ.image (tok o X) ∧ t' ∈ univ.image (tok o X) then (1:ℝ) else 0) e.1.1 e.1.2 := by
      unfold link load inc
      refine sum_congr rfl fun e _ => ?_
      show W e * (if t ∈ univ.image _ then (1:ℝ) else 0) * (if t' ∈ univ.image _ then (1:ℝ) else 0) = _
      by_cases h1 : t ∈ univ.image (tok e.1.1 e.1.2) <;> by_cases h2 : t' ∈ univ.image (tok e.1.1 e.1.2) <;>
        simp only [h1, h2, if_true, if_false, and_true, and_false, mul_one, mul_zero, W]
    rw [h1, sum_Pl hw n₀ fun o X => if t ∈ univ.image (tok o X) ∧ t' ∈ univ.image (tok o X) then (1:ℝ) else 0]
    have h2 (o : O) : n₀*mean (offs V w hw) (fun X => if Injective (tok o X) then
        (if t ∈ univ.image (tok o X) ∧ t' ∈ univ.image (tok o X) then (1:ℝ) else 0) else 0) ≤
        n₀*(k^2*((k₁:ℝ)/w*((k₁:ℝ)/w))) := by
      refine mul_le_mul_of_nonneg_left ?_ hn0.le
      refine le_trans ?_ ((prob_union (offs V w hw) (fun X => t ∈ univ.image (tok o X) ∧ t' ∈ univ.image (tok o X))
        (univ.filter fun z : At × At => z.1 ≠ z.2) (fun z X => tok o X z.1 = t ∧ tok o X z.2 = t')
        fun X hX => ?_).trans (sum_le_card_nsmul _ _ _ fun z hz => hL.two hw o (mem_filter.1 hz).2 t t') |>.trans ?_)
      · rw [prob_eq]
        refine RandomTree.Colour.mono _ fun X => ?_
        split
        · exact le_rfl
        · split <;> norm_num
      · obtain ⟨a, _, h3⟩ := mem_image.1 hX.1
        obtain ⟨a', _, h4⟩ := mem_image.1 hX.2
        exact ⟨(a, a'), mem_filter.2 ⟨mem_univ _, fun h5 => hne (h3.symm.trans ((congrArg _ h5).trans h4))⟩, h3, h4⟩
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h3 := card_filter_le (univ : Finset (At × At)) fun z => z.1 ≠ z.2
        rw [card_univ, Fintype.card_prod] at h3
        have h4 : (((univ : Finset (At × At)).filter fun z => z.1 ≠ z.2).card : ℝ) ≤
            (Fintype.card At : ℝ)*Fintype.card At := by exact_mod_cast h3
        refine h4.trans ?_
        rw [sq]
        exact mul_le_mul hA' hA' (Nat.cast_nonneg _) hk0.le
    refine (sum_le_card_nsmul _ _ _ fun o _ => h2 o).trans ?_
    rw [nsmul_eq_mul, card_univ]
    have h3 : (k₁:ℝ)/w*((k₁:ℝ)/w) ≤ R/n₀*(R/n₀) := mul_le_mul hp hp hpk (hpk.trans hp)
    calc _ ≤ (k:ℝ)*(n₀*(k^2*(R/n₀*(R/n₀)))) := mul_le_mul hO' (by gcongr) (by positivity) hk0.le
      _ = k*(k^2*R^2)/n₀ := by field_simp; ring
      _ ≤ q := by rw [div_le_iff₀ hn0]; rw [div_le_iff₀ hq] at e1; linarith only [e1]
  have tot : ∑ e, W e*(1:ℝ) = ∑ o : O, n₀*prob (offs V w hw) fun X => Injective (tok o X) := by
    rw [sum_Pl hw n₀ fun _ _ => (1:ℝ)]
    refine sum_congr rfl fun o _ => ?_
    rw [prob_eq]
  obtain ⟨M, hM, hM'⟩ := main T (Pl tok) Unit s W (fun _ _ => 1) n₀ 1 hn0 one_pos
    (fun e => univ_nonempty.image _) (fun e => (Nat.cast_le.2 (card_image_le.trans (card_univ (α:=At)).le)).trans hA')
    hW ld lk (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ => by
      rw [tot]
      refine (sum_le_card_nsmul _ _ n₀ fun o _ => mul_le_of_le_one_right hn0.le (prob_one_le _ _)).trans ?_
      rw [nsmul_eq_mul, card_univ]
      exact mul_le_mul_of_nonneg_right hO' hn0.le) (by
      rw [div_le_iff₀ hγ] at e2
      simp only [Fintype.card_unit, Nat.cast_one, mul_one, one_mul]
      norm_num
      linarith only [e2])
  have hcard := (abs_le.1 (hM' ())).1
  rw [tot, sum_const, nsmul_eq_mul, mul_one] at hcard
  have hinj (o : O) : 1 - (k:ℝ)^2*(R/n₀) ≤ prob (offs V w hw) fun X => Injective (tok o X) := by
    have h1 : prob (offs V w hw) (fun X => ¬ Injective (tok o X)) ≤ (k:ℝ)^2*(R/n₀) := by
      refine (prob_union (offs V w hw) (fun X => ¬ Injective (tok o X)) (univ.filter fun z : At × At => z.1 ≠ z.2)
        (fun z X => tok o X z.1 = tok o X z.2) fun X hX => ?_).trans
        ((sum_le_card_nsmul _ _ _ fun z hz => hL.coll hw o (mem_filter.1 hz).2).trans ?_)
      · unfold Injective at hX; push_neg at hX
        obtain ⟨a, a', h1, h2⟩ := hX
        exact ⟨(a, a'), mem_filter.2 ⟨mem_univ _, h2⟩, h1⟩
      · rw [nsmul_eq_mul]
        have h3 := card_filter_le (univ : Finset (At × At)) fun z => z.1 ≠ z.2
        rw [card_univ, Fintype.card_prod] at h3
        have h4 : (((univ : Finset (At × At)).filter fun z => z.1 ≠ z.2).card : ℝ) ≤
            (Fintype.card At : ℝ)*Fintype.card At := by exact_mod_cast h3
        refine mul_le_mul (h4.trans ?_) hp hpk (by positivity)
        rw [sq]
        exact mul_le_mul hA' hA' (Nat.cast_nonneg _) hk0.le
    have h2 : 1 ≤ prob (offs V w hw) (fun X => Injective (tok o X)) +
        prob (offs V w hw) fun X => ¬ Injective (tok o X) := by
      rw [prob_eq, prob_eq, ← RandomTree.Colour.add]
      refine (constant (offs V w hw) 1).symm.le.trans (RandomTree.Colour.mono _ fun X => ?_)
      by_cases h3 : Injective (tok o X) <;> simp [h3]
    linarith only [h1, h2]
  refine ⟨M.map ⟨Subtype.val, Subtype.val_injective⟩, fun p hp => ?_, fun p hp p' hp' hne a a' he => ?_, ?_⟩
  · obtain ⟨e, _, rfl⟩ := mem_map.1 hp
    exact e.2
  · obtain ⟨e, he1, rfl⟩ := mem_map.1 hp
    obtain ⟨e', he2, rfl⟩ := mem_map.1 hp'
    refine disjoint_left.1 (hM e he1 e' he2 fun h => hne (congrArg _ h)) (mem_image_of_mem _ (mem_univ a)) ?_
    exact mem_image.2 ⟨a', mem_univ _, he.symm⟩
  · rw [card_map]
    have h1 : (Fintype.card O : ℝ)*(n₀*(1 - (k:ℝ)^2*(R/n₀))) ≤
        ∑ o : O, n₀*prob (offs V w hw) fun X => Injective (tok o X) := by
      have := card_nsmul_le_sum (univ : Finset O) (fun o => n₀*prob (offs V w hw) fun X => Injective (tok o X))
        (n₀*(1 - (k:ℝ)^2*(R/n₀))) fun o _ => mul_le_mul_of_nonneg_left (hinj o) hn0.le
      rwa [nsmul_eq_mul, card_univ] at this
    have h2 : (Fintype.card O : ℝ)*(n₀*(1 - (k:ℝ)^2*(R/n₀))) = Fintype.card O*n₀ - Fintype.card O*(k^2*R) := by
      field_simp; ring
    have h3 : (Fintype.card O : ℝ)*(k^2*R) ≤ k*(k^2*R) := mul_le_mul_of_nonneg_right hO' (by positivity)
    rw [div_le_iff₀ hε] at e3
    rw [h2] at h1
    linarith only [h1, h3, e3, hcard]

end LargeTrees.Start
