import LargeTrees.LongChains.Colouring.RowFamilies

/-!
# Classes 3/4: lists of the repairs, goodness of the pools

In the trial space of a colouring `Pal`: **`rep_lists`**: with high probability every deficit `h` keeps at least `r^2/12 * h` pairs of labels `x`, `H-h+x`, both with the reserved colour `k`. **`pal_good`**: the pools have the
completion property of D.3 with the same probability as in the model of D.3. `pool_ind`: draws of the pool `1` are independent.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

theorem ch_all {ι : Type} (S : Finset ι) (p : ι → Prop) : ch (∀ i ∈ S, p i) = ∏ i ∈ S, ch (p i) := by
  by_cases h : ∀ i ∈ S, p i
  · rw [ch_of h, prod_eq_one fun i hi => ch_of (h i hi)]
  · rw [ch_not h]
    push_neg at h
    obtain ⟨i, hi, h1⟩ := h
    exact (prod_eq_zero hi (ch_not h1)).symm

section
variable {H cut : ℕ} {q : ℝ} {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {a : Fin 4 × Fin H → K → ℝ}

/-- Two far slots have independent colours. -/
theorem pal_two (pal : Pal cut q P base col a) {z z' : Fin 4 × Fin H} (hz : z.1 ≠ 3) (hz' : z'.1 ≠ 3) (h : Disjoint (tzN z) (tzN z')) (k k' : K) :
    mean (product P) (fun ω => ch (col z ω = some k ∧ col z' ω = some k')) = a z k * a z' k' := by
  have h1 := (mean_prod_indep P (univ : Finset Bool) (fun b => tzN (cond b z z')) (fun b ω => ch (col (cond b z z') ω = some (cond b k k'))) (fun b _ => pal.dep3 (by cases b; exacts [hz', hz]) _)
    (fun b _ b' _ hb => by cases b <;> cases b' <;> first | exact absurd rfl hb | exact h | exact h.symm)).1
  simp only [Fintype.prod_bool, cond_true, cond_false, pal.mn] at h1
  rw [← h1]
  refine congrArg _ (funext fun ω => ?_)
  unfold ch; split_ifs <;> simp_all

/-- **Pools.** The completion property has the same probability as in the model of D.3. -/
theorem pal_good (pal : Pal cut q P base col a) (ρ : ℝ) : prob (product P) (fun ω => ¬ CompletionGood ρ (base ω)) = prob (poolProd H q) fun ω => ¬ CompletionGood ρ ω :=
  pal.law fun g => ch (¬ CompletionGood ρ g)

/-- Draws of the pool `1` are independent. -/
theorem pool_ind (hF : Feasible H q) (pal : Pal cut q P base col a) (S : Finset (Completion.Draw H)) :
    mean (product P) (fun ω => ch (∀ i ∈ S, base ω i = 1)) = ∏ i ∈ S, secondMass q i ∧ Depends (S.biUnion fun i => univ.filter fun j : Tr2 H => tpos2 j = tpos2 (.inl (.inl i) : Tr2 H)) fun ω => ch (∀ i ∈ S, base ω i = 1) := by
  have dep (i : Completion.Draw H) : Depends (univ.filter fun j : Tr2 H => tpos2 j = tpos2 (.inl (.inl i) : Tr2 H)) fun ω => ch (base ω i = 1) := fun x y hxy => by
    have h1 := pal.bdep i x y hxy
    have h2 : base x i = base y i := Fin.ext (Nat.cast_injective (R := ℝ) h1)
    show ch (base x i = 1) = ch (base y i = 1); rw [h2]
  have h1 := mean_prod_indep P S (fun i => univ.filter fun j : Tr2 H => tpos2 j = tpos2 (.inl (.inl i) : Tr2 H)) (fun i ω => ch (base ω i = 1)) (fun i _ => dep i) fun i _ i' _ hi => by
    refine disjoint_left.2 fun j hj hj' => hi ?_
    have := (fi_an hj).2.symm.trans (fi_an hj').2
    exact Sum.inl.inj (Sum.inl.inj (tpos2_inj this))
  have e : (fun ω => ch (∀ i ∈ S, base ω i = 1)) = fun ω => ∏ i ∈ S, ch (base ω i = 1) := funext fun ω => ch_all S _
  rw [e]
  refine ⟨h1.1.trans (prod_congr rfl fun i _ => ?_), h1.2⟩
  refine (pal.law fun g => ch (g i = 1)).trans ((mean_coord _ i fun c => ch (c = 1)).trans ((mean_ch _ _).trans (pool_mass hF i).2.1))
end

/-! ### Repair lists -/

/-- Low depths of the pairs of the deficit `h`: odd, at most `h/2` (the forced path uses only even low depths). -/
def RS (h : ℕ) : Finset ℕ := (range (h+1)).filter fun x => (2*h ≤ 5*x ∧ 5*x ≤ 3*h) ∧ (2*x + 4 ≤ h ∧ x % 2 = 1)

theorem RS_card {h : ℕ} (hh : 300 ≤ h) : (1/30 : ℝ)*h ≤ (RS h).card ∧ (RS h).card ≤ h := by
  have h2 : (Icc ((2*h+4)/10) ((h-6)/4)).card ≤ (RS h).card := card_le_card_of_injOn (fun k => 2*k+1) (fun k hk => by
    have := mem_Icc.1 (mem_coe.1 hk)
    exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega⟩)) fun k _ k' _ e => by dsimp only at e; omega
  rw [Nat.card_Icc] at h2
  constructor
  · have h3 : h ≤ 30*(RS h).card := by omega
    have h4 : (h:ℝ) ≤ 30*(RS h).card := by exact_mod_cast h3
    linarith
  · refine (card_le_card (t := Icc 1 h) fun x hx => ?_).trans (by rw [Nat.card_Icc]; omega)
    have := (mem_filter.1 hx).2
    rw [mem_Icc]; omega

/-- Both labels of the pair have the colour `k`. -/
def RepOk {H : ℕ} {K Ω : Type} (col : Fin 4 × Fin H → Ω → Option K) (k : K) (h x : ℕ) (ω : Ω) : Prop := ∃ z z' : Fin H, z.1 = x ∧ z'.1 + h = H + x ∧ col (0, z) ω = some k ∧ col (0, z') ω = some k

/-- Trials of a pair. -/
def repT (H h x : ℕ) : Finset (Tr2 H) := univ.filter fun i => ∃ z : Fin H, (z.1 = x ∨ z.1 + h = H + x) ∧ i ∈ tzN ((0, z) : Fin 4 × Fin H)

theorem repT_card (H h x : ℕ) : (repT H h x).card ≤ 112 := by
  let g : ℕ → Finset (Tr2 H) := fun y => if hy : y < H then tzN ((0, ⟨y, hy⟩) : Fin 4 × Fin H) else ∅
  have g1 (y) : (g y).card ≤ 56 := by dsimp only [g]; split_ifs; exacts [tzN_card _, by simp]
  refine (card_le_card (t := g x ∪ g (H+x-h)) fun i hi => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add (g1 _) (g1 _)))
  obtain ⟨z, h1, h2⟩ := (mem_filter.1 hi).2
  have hz := z.2
  rcases h1 with h1 | h1
  · refine mem_union_left _ ?_
    dsimp only [g]; rw [dif_pos (by omega)]; rwa [show (⟨x, by omega⟩ : Fin H) = z from Fin.ext h1.symm]
  · refine mem_union_right _ ?_
    dsimp only [g]; rw [dif_pos (by omega)]; rwa [show (⟨H+x-h, by omega⟩ : Fin H) = z from Fin.ext (by dsimp only; omega)]

theorem repT_few {H : ℕ} (h : ℕ) (S : Finset ℕ) (i : Tr2 H) : (S.filter fun x => i ∈ repT H h x).card ≤ 112 := by
  let F := univ.filter fun z : Fin 4 × Fin H => i ∈ tzN z
  refine (card_le_card (t := F.image (fun z => z.2.1) ∪ F.image fun z => z.2.1 + h - H) fun x hx => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (tzN_few i)) (card_image_le.trans (tzN_few i))))
  obtain ⟨z, h1, h2⟩ := (mem_filter.1 (mem_filter.1 hx).2).2
  have hF : ((0, z) : Fin 4 × Fin H) ∈ F := mem_filter.2 ⟨mem_univ _, h2⟩
  rcases h1 with h1 | h1
  · exact mem_union_left _ (mem_image.2 ⟨_, hF, h1⟩)
  · exact mem_union_right _ (mem_image.2 ⟨_, hF, by dsimp only; omega⟩)

/-- **Repair lists.** -/
theorem rep_lists {r η : ℝ} (hr : 0 < r) (hη : 0 < η) : ∃ U₀ : ℕ, ∀ U ≥ U₀, ∀ {H cut : ℕ} {q : ℝ} {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option K}
    {a : Fin 4 × Fin H → K → ℝ}, Pal cut q P base col a → ∀ (k : K) (Hs : Finset ℕ), (∀ h ∈ Hs, U ≤ h ∧ 2*h ≤ H) →
    (∀ h ∈ Hs, ∀ z : Fin H, (2*h ≤ 5*z.1 ∧ 5*z.1 ≤ 3*h) ∨ (2*h ≤ 5*(H - z) ∧ 5*(H - z) ≤ 3*h) → r ≤ a (0, z) k) →
    prob (product P) (fun ω => ∃ h ∈ Hs, (((RS h).filter fun x => RepOk col k h x ω).card : ℝ) < r^2/60*h) ≤ η := by
  obtain ⟨U₀, h0⟩ := repair_lists (a := 1/30) (p₂ := r^2) (by norm_num) (by positivity) 112 hη
  refine ⟨max U₀ 300, fun U hU H cut q K A _ P base col a pal k Hs h1 h2 => ?_⟩
  have h3 := h0 U (le_of_max_le_left hU) P Hs RS (fun h x ω => RepOk col k h x ω) (fun h x => repT H h x) (fun h hh => (h1 h hh).1) (fun h hh => RS_card ((le_of_max_le_right hU).trans (h1 h hh).1)) (fun h x ω ω' e => ?_) (fun h x => repT_card H h x) (fun h i => by convert repT_few h (RS h) i) fun h hh x hx => ?_
  · refine le_trans (le_of_eq ?_) h3
    refine congrArg _ (funext fun ω => propext (exists_congr fun h => and_congr_right fun _ => ?_))
    rw [show r^2*(1/30)/2*(h:ℝ) = r^2/60*h by ring]
  · -- the pair depends on its trials only
    have key (z : Fin H) (hz : z.1 = x ∨ z.1 + h = H + x) : col (0, z) ω = some k ↔ col (0, z) ω' = some k :=
      ch_iff (pal.dep3 (z := (0, z)) (show (0 : Fin 4) ≠ 3 by decide) k ω ω' fun i hi => e i (mem_filter.2 ⟨mem_univ _, z, hz, hi⟩))
    refine congrArg ch (propext ⟨fun ⟨z, z', e1, e2, e3, e4⟩ => ⟨z, z', e1, e2, (key z (.inl e1)).1 e3, (key z' (.inr e2)).1 e4⟩, fun ⟨z, z', e1, e2, e3, e4⟩ => ⟨z, z', e1, e2, (key z (.inl e1)).2 e3, (key z' (.inr e2)).2 e4⟩⟩)
  · obtain ⟨u1, u2⟩ := h1 h hh
    obtain ⟨-, ⟨u3, u4⟩, u5⟩ := mem_filter.1 hx
    have u6 := le_of_max_le_right hU
    have zx : x < H := by omega
    have zy : H + x - h < H := by omega
    have dis : Disjoint (tzN ((0, ⟨x, zx⟩) : Fin 4 × Fin H)) (tzN ((0, ⟨H+x-h, zy⟩) : Fin 4 × Fin H)) := disjoint_left.2 fun i hi hi' => by
      have v1 := (mem_filter.1 hi).2; have v2 := (mem_filter.1 hi').2
      unfold ldep at v1 v2; dsimp only at v1 v2
      rw [if_pos (by omega)] at v1; rw [if_neg (by omega)] at v2; omega
    have h4 := pal_two pal (show (0 : Fin 4) ≠ 3 by decide) (show (0 : Fin 4) ≠ 3 by decide) dis k k
    have a1 := h2 h hh ⟨x, zx⟩ (.inl ⟨u3, u4⟩)
    have a2 := h2 h hh ⟨H+x-h, zy⟩ (.inr (by dsimp only; omega))
    refine le_trans (by rw [sq]; exact mul_le_mul a1 a2 hr.le (hr.le.trans a1)) (h4.symm.le.trans (mono _ fun ω => ?_))
    by_cases h5 : col (0, ⟨x, zx⟩) ω = some k ∧ col (0, ⟨H+x-h, zy⟩) ω = some k
    · rw [ch_of h5]; exact (ch_of (show RepOk col k h x ω from ⟨_, _, rfl, by dsimp only; omega, h5.1, h5.2⟩)).ge
    · rw [ch_not h5]; exact ch_nn _
end LargeTrees.LongChains
