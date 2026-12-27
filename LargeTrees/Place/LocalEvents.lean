import LargeTrees.Place.Finish
import LargeTrees.Place.Tokens
import LargeTrees.Rows.Main

/-!
# Counting local events of the colouring

`count_events`: numbers of local events are simultaneously near their expectations.
`supply_likely`: the greedy step finds the objects it needs (`Supply.lists`, `Supply.rows`).
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function RandomTree RandomTree.Colour RandomTree.Prune LargeTrees.Rows LargeTrees.Round
open scoped Classical

theorem count_events {D η ε : ℝ} (hD : 0 < D) (hη : 0 < η) (hε : 0 < ε) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (ι : Type)
      [Fintype ι], (Fintype.card ι : ℝ) ≤ 100*(m:ℝ)^4 → ∀ (A : ι → Finset (Fin (m+1)))
      (Ev : ι → Fin (m+1) → (Fin (m+1) → 𝒜) → Prop) (β : ι → Fin (m+1) → Finset (Fin (m+1))),
      (∀ i a y y', (∀ z ∈ β i a, y z = y' z) → Ev i a y → Ev i a y') →
      (∀ i v, (((A i).filter fun a => v ∈ β i a).card : ℝ) ≤ D) →
      prob (product P) (fun y => ¬ ∀ i, |(((A i).filter fun a => Ev i a y).card : ℝ) -
        ∑ a ∈ A i, prob (product P) (Ev i a)| ≤ η*m) ≤ ε := by
  let κ := η^2/(4*D^2)
  have hκ : 0 < κ := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (24000/(κ^5*ε))
  refine ⟨max m₀ 1, le_max_right _ _, fun m hm 𝒜 _ P ι _ hι A Ev β hdep hdeg => ?_⟩
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (le_max_right m₀ 1).trans hm
  have hm0 : (0:ℝ) < m := one_pos.trans_le hm1
  have hmκ : 24000/(κ^5*ε) ≤ m := hm₀.trans (by exact_mod_cast (le_max_left m₀ 1).trans hm)
  let F : ι → (Fin (m+1) → 𝒜) → ℝ := fun i y => ∑ a ∈ A i, if Ev i a y then 1 else 0
  have hF (i y) : (((A i).filter fun a => Ev i a y).card : ℝ) = F i y := by
    simp only [F]; rw [sum_boole]
  have hmean (i) : mean (product P) (F i) = ∑ a ∈ A i, prob (product P) (Ev i a) := by
    simp only [F, mean, prob, mul_sum]
    rw [sum_comm]
  have hch (i) : Changes (F i) fun _ => D := by
    intro v y b b'
    simp only [F]
    rw [← sum_sub_distrib]
    refine le_trans ?_ (hdeg i v)
    rw [card_eq_sum_ones, sum_filter]
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    by_cases hv : v ∈ β i a
    · rw [if_pos hv]
      split <;> split <;> norm_num
    · have h1 (b b' : 𝒜) (h : Ev i a (update y v b)) : Ev i a (update y v b') :=
        hdep i a _ _ (fun z hz => by
          have : z ≠ v := fun h => hv (h ▸ hz)
          rw [update_of_ne this, update_of_ne this]) h
      rw [if_neg hv, if_congr (Iff.intro (h1 b b') (h1 b' b)) rfl rfl, sub_self, abs_zero]
  have h1 (i : ι) : prob (product P) (fun y => η*m ≤ |F i y - mean (product P) (F i)|) ≤
      2*Real.exp (-(κ*m)) := by
    have h2 := tail P (hch i) (G:=2*m*D^2) (b:=η*m) (by positivity) (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      push_cast; linarith only [hm1]) (by positivity)
    refine h2.trans (le_of_eq ?_)
    congr 3
    simp only [κ]
    field_simp
    ring
  refine (union_bound _ _ (fun i y => η*m ≤ |F i y - mean (product P) (F i)|) fun y hy => ?_).trans
    ((sum_le_sum fun i _ => h1 i).trans ?_)
  · push_neg at hy
    obtain ⟨i, hi⟩ := hy
    rw [hF, ← hmean] at hi
    exact ⟨i, hi.le⟩
  · rw [sum_const, card_univ, nsmul_eq_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    have h3 : (κ*m)^5/120 ≤ Real.exp (κ*m) := by
      have := Real.pow_div_factorial_le_exp (κ*m) (mul_pos hκ hm0).le 5
      norm_num [Nat.factorial] at this
      exact this
    have h4 : 24000 ≤ m*(κ^5*ε) := (div_le_iff₀ (by positivity)).1 hmκ
    have h5 := mul_le_mul_of_nonneg_left h3 hε.le
    have h6 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (m:ℝ)^4)
    have h7 : ε*((κ*m)^5/120) = m*(κ^5*ε)*m^4/120 := by ring
    rw [h7] at h5
    linarith only [h5, h6, hι]

theorem prob_nn {B : Type} [Fintype B] (p : Law B) (U : B → Prop) : 0 ≤ prob p U :=
  sum_nonneg fun x _ => mul_nonneg (p.pos x) (by dsimp only; split <;> norm_num)

theorem prob_eq {B : Type} [Fintype B] (p : Law B) (U : B → Prop) [DecidablePred U] :
    prob p U = mean p fun x => if U x then (1:ℝ) else 0 := by
  unfold prob
  congr 1
  funext x
  congr

/-- Events at different integers are independent. -/
theorem prob_all {I 𝒜 : Type} [Fintype I] [DecidableEq I] [Fintype 𝒜] (P : I → Law 𝒜)
    (R : I → 𝒜 → Prop) (T : Finset I) :
    prob (product P) (fun y => ∀ z ∈ T, R z (y z)) = ∏ z ∈ T, prob (P z) (R z) := by
  induction T using Finset.induction_on with
  | empty => simp only [not_mem_empty, false_implies, implies_true, prob, if_true, prod_empty]; exact constant _ _
  | @insert a T ha ih =>
    rw [prod_insert ha, ← ih]
    have e (y : I → 𝒜) : (if ∀ z ∈ insert a T, R z (y z) then (1:ℝ) else 0) =
        (if R a (y a) then (1:ℝ) else 0) * if ∀ z ∈ T, R z (y z) then (1:ℝ) else 0 := by
      have h3 : (∀ z ∈ insert a T, R z (y z)) ↔ R a (y a) ∧ ∀ z ∈ T, R z (y z) := forall_mem_insert _ _ _
      by_cases h1 : R a (y a)
      · by_cases h2 : ∀ z ∈ T, R z (y z)
        · rw [if_pos (h3.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
        · rw [if_neg (fun h => h2 (h3.1 h).2), if_neg h2, mul_zero]
      · rw [if_neg (fun h => h1 (h3.1 h).1), if_neg h1, zero_mul]
    have hG : Depends T fun y : I → 𝒜 => if ∀ z ∈ T, R z (y z) then (1:ℝ) else 0 := fun y y' hy =>
      if_congr (forall₂_congr fun z hz => by rw [hy z hz]) rfl rfl
    rw [prob_eq, prob_eq (P a), prob_eq (product P)]
    simp only [e]
    rw [mean_mul_indep P (dep_at a fun z => if R a z then (1:ℝ) else 0) hG
      (disjoint_singleton_left.2 ha), mean_at P a fun z => if R a z then (1:ℝ) else 0]
variable {m H : ℕ} {C : Colours m H}

/-- Both a `P₀` label and a `D₀` length with probability at least `q²/2`. -/
theorem Colours.prob_both (C : Colours m H) {x : Fin (m+1)} (hx : x.val ≠ 0) (hp : C.q/2 ≤ C.pd x)
    {R : Col H → Prop} (hR : ∀ z : Col H, z.1 = (1, true) → R z) : C.q^2/2 ≤ prob (C.P x) R := by
  have hq : C.qq x = C.q := if_neg hx
  have hp' : C.pp x = C.pd x := if_neg hx
  have h1 : mean (C.P x) (fun z => if z.1 = (1, true) then (1:ℝ) else 0) ≤ prob (C.P x) R :=
    RandomTree.Colour.mono _ fun z => by
      by_cases h : z.1 = (1, true)
      · rw [if_pos h, if_pos (hR z h)]
      · rw [if_neg h]; split <;> norm_num
  refine le_trans ?_ h1
  rw [C.mean_hue x fun z : Hue => if z = (1, true) then (1:ℝ) else 0, hue_mean, hq, hp']
  have h2 : 0 < 1 - C.q := by linarith only [C.q1]
  have h3 : C.pd x ≤ C.pd x/(1-C.q) := by
    rw [le_div_iff₀ h2]; nlinarith only [C.pd0 x, C.q0]
  simp
  nlinarith only [h3, hp, C.q0]

theorem dist_two (y : Fin (m+1)) (d : ℕ) :
    (univ.filter fun x : Fin (m+1) => distLabel x y = d).card ≤ 2 := by
  have h1 : (univ.filter fun x : Fin (m+1) => distLabel x y = d).card ≤ ({y.val + d, y.val - d} : Finset ℕ).card :=
    card_le_card_of_injOn (fun x => x.val) (fun x hx => by
      have h2 := (mem_filter.1 hx).2
      unfold distLabel at h2
      refine mem_coe.2 (mem_insert.2 ?_)
      rw [mem_singleton]
      show x.val = _ ∨ x.val = _
      omega) fun x _ x' _ h => Fin.ext h
  exact h1.trans card_le_two

/-- Labels of one parity in the middle half. -/
theorem half_card {b : ℕ} (hb : b < 2) : (m:ℝ)/4 - 2 ≤
    ((univ.filter fun x : Fin (m+1) => x.val % 2 = b ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m).card : ℝ) := by
  have h1 : (Ico (m/8+1) (3*m/8)).card ≤ (univ.filter fun x : Fin (m+1) =>
      x.val % 2 = b ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m).card := by
    refine card_le_card_of_injOn (fun j => Fin.ofNat' (m+1) (2*j+b)) (fun j hj => ?_)
      fun j hj j' hj' h => ?_
    · have h2 := mem_Ico.1 (mem_coe.1 hj)
      have h3 : (Fin.ofNat' (m+1) (2*j+b)).val = 2*j+b := Nat.mod_eq_of_lt (by omega)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [h3]; omega
    · have h2 := mem_Ico.1 (mem_coe.1 hj)
      have h2' := mem_Ico.1 (mem_coe.1 hj')
      have h3 : (Fin.ofNat' (m+1) (2*j+b)).val = 2*j+b := Nat.mod_eq_of_lt (by omega)
      have h4 : (Fin.ofNat' (m+1) (2*j'+b)).val = 2*j'+b := Nat.mod_eq_of_lt (by omega)
      have h5 := congrArg Fin.val h
      dsimp only at h5
      rw [h3, h4] at h5
      omega
  rw [Nat.card_Ico] at h1
  have h2 : m ≤ 4*(3*m/8 - (m/8+1)) + 8 := by omega
  have h3 : (m:ℝ) ≤ 4*((3*m/8 - (m/8+1) : ℕ):ℝ) + 8 := by exact_mod_cast h2
  have h4 := (Nat.cast_le (α:=ℝ)).2 h1
  linarith only [h3, h4]

theorem prob_le {B : Type} [Fintype B] (p : Law B) {U V : B → Prop} (h : ∀ x, U x → V x) :
    prob p U ≤ prob p V := RandomTree.Colour.mono _ fun x => by
  by_cases hU : U x
  · rw [if_pos hU, if_pos (h x hU)]
  · rw [if_neg hU]; split <;> norm_num

/-- The counts used by the greedy step (`Supply.lists`, `Supply.rows`). -/
def Served (m : ℕ) (c : ℝ) (G₀ : Finset (Nm m)) : Prop :=
  (∀ b, b < 2 → ∀ C : Finset (Fin (m+1)), C.card ≤ 3 → c*m ≤
    ((univ.filter fun x : Fin (m+1) => x.val % 2 = b ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m ∧
      (ob 1 x.val : Nm m) ∈ G₀ ∧ (∀ y ∈ C, (ob 2 (distLabel x y) : Nm m) ∈ G₀) ∧
        Set.InjOn (distLabel x) ↑C).card : ℝ)) ∧
  ∀ y, 1 ≤ y → y ≤ m → c*m ≤ ((((range (m+1)).filter fun a =>
    1 ≤ gap y a ∧ 10*gap y a ≤ 9*m).filter fun a =>
      ({ob 0 a, ob 2 (gap y a)} : Finset (Nm m)) ⊆ G₀).card : ℝ)

theorem mem_drawn {y : Fin (m+1) → Col H} {o : Nm m} :
    o ∈ drawn (Colours.sel H) y ↔ Colours.sel H (y o.2) o.1 := by
  simp [drawn]

theorem enum_three (S : Finset (Fin (m+1))) (hS : S.card ≤ 3) :
    ∃ t : Fin 3 → Fin (m+1), ∀ y ∈ S, ∃ i, t i = y := by
  refine ⟨fun i => S.toList.getD i 0, fun y hy => ?_⟩
  obtain ⟨n, hn, h⟩ := List.mem_iff_getElem.1 (mem_toList.2 hy)
  have h1 : n < 3 := hn.trans_le (by rwa [length_toList])
  exact ⟨⟨n, h1⟩, by dsimp only; rw [List.getD_eq_getElem _ _ hn]; exact h⟩

/-- Rate of the greedy supplies. -/
def cs (q : ℝ) : ℝ := (q^2/2)^4/10

theorem supply_likely {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
    ∀ (H : ℕ) (C : Colours m H) (J : ℕ), C.q = q → 4*J ≤ m →
    (∀ d, 1 ≤ d → d + J ≤ m → q/2 ≤ C.pd d) →
    prob (product C.P) (fun y => ¬ Served m (cs q) (drawn (Colours.sel H) y)) ≤ ε := by
  obtain ⟨p, hp⟩ : ∃ p, p = (q^2/2)^4 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  obtain ⟨m₀, h1, h⟩ := count_events (D:=7) (η:=p/20) (ε:=ε) (by norm_num) (by positivity) hε
  refine ⟨max m₀ 300, h1.trans (le_max_left _ _), fun m hm H C J hCq hJ hpd => ?_⟩
  have hm3 : 300 ≤ m := (le_max_right _ _).trans hm
  have hm3' : (300:ℝ) ≤ m := by exact_mod_cast hm3
  subst hCq
  have hq1 := C.q1
  have hr1 : C.q^2/2 ≤ 1 := by nlinarith only [hq, hq1]
  have hr0 : 0 ≤ C.q^2/2 := by positivity
  let dd : Fin (m+1) → Fin (m+1) → Fin (m+1) := fun x y => (ob 2 (distLabel x y) : Nm m).2
  have hdd (x y) : (dd x y).val = distLabel x y := ob_val (dist_le x y)
  have hdef (x y : Fin (m+1)) : (x.val ≤ y.val ∧ distLabel x y = y.val - x.val) ∨
      (y.val ≤ x.val ∧ distLabel x y = x.val - y.val) := by unfold distLabel; omega
  let ι := (Fin 2 × (Fin 3 → Fin (m+1))) ⊕ Fin (m+1)
  let A : ι → Finset (Fin (m+1)) := Sum.elim
    (fun k => univ.filter fun x => (x.val % 2 = k.1.val ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m) ∧
      (∀ i, x ≠ k.2 i) ∧ ∀ i j, k.2 i ≠ k.2 j → distLabel x (k.2 i) ≠ distLabel x (k.2 j))
    (fun z => univ.filter fun x => (x.val % 2 = 0 ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m) ∧ x ≠ z ∧ dd x z ≠ x)
  let Ev : ι → Fin (m+1) → (Fin (m+1) → Col H) → Prop := Sum.elim
    (fun k x y => ((1, x) : Nm m) ∈ drawn (Colours.sel H) y ∧
      ∀ i, ((2, dd x (k.2 i)) : Nm m) ∈ drawn (Colours.sel H) y)
    (fun z x y => ((0, x) : Nm m) ∈ drawn (Colours.sel H) y ∧
      ((2, dd x z) : Nm m) ∈ drawn (Colours.sel H) y)
  let β : ι → Fin (m+1) → Finset (Fin (m+1)) := Sum.elim
    (fun k x => insert x (univ.image fun i => dd x (k.2 i))) (fun z x => {x, dd x z})
  have hpos {x y : Fin (m+1)} (hx : m ≤ 4*x.val ∧ 4*x.val ≤ 3*m) (hxy : x ≠ y) :
      (dd x y).val ≠ 0 ∧ C.q/2 ≤ C.pd (dd x y) := by
    have h2 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have h3 := hdef x y
    have h4 := y.isLt
    rw [hdd]
    exact ⟨by omega, hpd _ (by omega) (by omega)⟩
  have hposx {x : Fin (m+1)} (hx : m ≤ 4*x.val ∧ 4*x.val ≤ 3*m) : x.val ≠ 0 ∧ C.q/2 ≤ C.pd x :=
    ⟨by omega, hpd _ (by omega) (by omega)⟩
  have key := h m ((le_max_left _ _).trans hm) (Col H) C.P ι (by
      have e : (Fintype.card ι : ℝ) = 2*((m:ℝ)+1)^3 + (m+1) := by
        simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
        push_cast; ring
      rw [e]
      have h2 : ((m:ℝ)+1)^3 ≤ (2*m)^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hm3']) 3
      have h3 : (m:ℝ)^3 ≤ m^4 := pow_le_pow_right₀ (by linarith only [hm3']) (by norm_num)
      have h4 : (m:ℝ)^1 ≤ m^4 := pow_le_pow_right₀ (by linarith only [hm3']) (by norm_num)
      nlinarith only [h2, h3, h4, hm3']) A Ev β (fun k x y y' hy => by
      rcases k with k | z
      · rintro ⟨h2, h3⟩
        refine ⟨?_, fun i => ?_⟩
        · rw [mem_drawn] at h2 ⊢
          rwa [← hy x (mem_insert_self _ _)]
        · have h4 := h3 i
          rw [mem_drawn] at h4 ⊢
          rwa [← hy (dd x (k.2 i)) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))]
      · rintro ⟨h2, h3⟩
        rw [mem_drawn] at h2 h3
        refine ⟨mem_drawn.2 ?_, mem_drawn.2 ?_⟩
        · rwa [← hy x (mem_insert_self _ _)]
        · rwa [← hy (dd x z) (mem_insert_of_mem (mem_singleton_self _))]) (fun k v => by
      have two (z : Fin (m+1)) : ((univ.filter fun x => dd x z = v).card) ≤ 2 := by
        refine (card_le_card fun x hx => ?_).trans (dist_two z v.val)
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [← hdd, (mem_filter.1 hx).2]
      rcases k with k | z
      · have h2 : ((A (.inl k)).filter fun x => v ∈ β (.inl k) x) ⊆
            {v} ∪ (univ : Finset (Fin 3)).biUnion fun i => univ.filter fun x => dd x (k.2 i) = v := by
          intro x hx
          rcases mem_insert.1 (mem_filter.1 hx).2 with h3 | h3
          · exact mem_union_left _ (mem_singleton.2 h3.symm)
          · obtain ⟨i, _, h4⟩ := mem_image.1 h3
            exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, h4⟩⟩)
        have h3 := (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_left
          (card_biUnion_le_card_mul _ _ 2 fun i _ => two (k.2 i)) _))
        rw [card_singleton, card_univ, Fintype.card_fin] at h3
        exact_mod_cast h3
      · have h2 : ((A (.inr z)).filter fun x => v ∈ β (.inr z) x) ⊆
            {v} ∪ univ.filter fun x => dd x z = v := by
          intro x hx
          rcases mem_insert.1 (mem_filter.1 hx).2 with h3 | h3
          · exact mem_union_left _ (mem_singleton.2 h3.symm)
          · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, (mem_singleton.1 h3).symm⟩)
        have h3 := (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_left (two z) _))
        rw [card_singleton] at h3
        exact_mod_cast h3.trans (by norm_num))
  refine (prob_sub _ fun y hy => ?_).trans key
  -- probabilities
  have hP1 (k) (x) (hx : x ∈ A (.inl k)) : p ≤ prob (product C.P) (Ev (.inl k) x) := by
    obtain ⟨⟨_, h3⟩, h4, _⟩ := (mem_filter.1 hx).2
    have h5 : prob (product C.P) (fun y => ∀ z ∈ β (.inl k) x, (y z).1 = (1, true)) ≤
        prob (product C.P) (Ev (.inl k) x) := prob_le _ fun y hy => by
      refine ⟨mem_drawn.2 ?_, fun i => mem_drawn.2 ?_⟩
      · simp [Colours.sel, hy x (mem_insert_self _ _)]
      · simp [Colours.sel, hy (dd x (k.2 i)) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))]
    refine le_trans ?_ h5
    rw [prob_all C.P fun _ z => z.1 = (1, true), hp]
    have h6 : (β (.inl k) x).card ≤ 4 := (card_insert_le _ _).trans
      (Nat.succ_le_succ (card_image_le.trans (by rw [card_univ, Fintype.card_fin])))
    refine (pow_le_pow_of_le_one hr0 hr1 h6).trans ?_
    rw [← prod_const]
    refine prod_le_prod (fun _ _ => hr0) fun z hz => ?_
    have h7 : z.val ≠ 0 ∧ C.q/2 ≤ C.pd z := by
      rcases mem_insert.1 hz with rfl | hz
      · exact hposx h3
      · obtain ⟨i, _, rfl⟩ := mem_image.1 hz
        exact hpos h3 (h4 i)
    exact C.prob_both h7.1 h7.2 fun _ h => h
  have hP2 (z) (x) (hx : x ∈ A (.inr z)) : p ≤ prob (product C.P) (Ev (.inr z) x) := by
    obtain ⟨⟨_, h3⟩, h4, h5⟩ := (mem_filter.1 hx).2
    have h6 : prob (product C.P) (fun y => ∀ v ∈ ({x, dd x z} : Finset (Fin (m+1))),
        if v = x then (y v).1.1 = 0 else (y v).1 = (1, true)) ≤
        prob (product C.P) (Ev (.inr z) x) := prob_le _ fun y hy => by
      have h7 := hy x (mem_insert_self _ _)
      have h8 := hy (dd x z) (mem_insert_of_mem (mem_singleton_self _))
      rw [if_pos rfl] at h7
      rw [if_neg h5] at h8
      refine ⟨mem_drawn.2 ?_, mem_drawn.2 ?_⟩
      · simp [Colours.sel, h7]
      · simp [Colours.sel, h8]
    refine le_trans ?_ h6
    rw [prob_all C.P fun v c => if v = x then c.1.1 = 0 else c.1 = (1, true), prod_pair (Ne.symm h5)]
    have h7 : C.q^2/2 ≤ prob (C.P x) fun c => if x = x then c.1.1 = 0 else c.1 = (1, true) := by
      simp only [if_true]
      rw [prob_eq, C.mean_hue x fun c : Hue => if c.1 = 0 then (1:ℝ) else 0, Colours.hue_mean,
        show C.qq x = C.q from if_neg (hposx h3).1]
      simp
      nlinarith only [hq, hq1]
    have h8 : C.q^2/2 ≤ prob (C.P (dd x z)) fun c =>
        if dd x z = x then c.1.1 = 0 else c.1 = (1, true) := by
      simp only [h5, if_false]
      exact C.prob_both (hpos h3 h4).1 (hpos h3 h4).2 fun _ h => h
    have h9 := mul_le_mul h7 h8 hr0 (hr0.trans h7)
    refine le_trans ?_ h9
    rw [hp, ← sq]
    exact pow_le_pow_of_le_one hr0 hr1 (by norm_num)
  -- sizes
  have hA1 (k : Fin 2 × (Fin 3 → Fin (m+1))) : (m:ℝ)/4 - 14 ≤ (A (.inl k)).card := by
    have h2 := half_card (m:=m) k.1.isLt
    have h3 : (univ.filter fun x : Fin (m+1) => x.val % 2 = k.1.val ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m) ⊆
        A (.inl k) ∪ (univ.image k.2 ∪ (univ : Finset (Fin 3 × Fin 3)).image fun u =>
          Fin.ofNat' (m+1) (((k.2 u.1).val + (k.2 u.2).val)/2)) := by
      intro x hx
      by_cases h4 : ∀ i, x ≠ k.2 i
      · by_cases h5 : ∀ i j, k.2 i ≠ k.2 j → distLabel x (k.2 i) ≠ distLabel x (k.2 j)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2, h4, h5⟩)
        · push_neg at h5
          obtain ⟨i, j, h6, h7⟩ := h5
          refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(i, j), mem_univ _, Fin.ext ?_⟩))
          have h8 := hdef x (k.2 i)
          have h9 := hdef x (k.2 j)
          have h10 : (k.2 i).val ≠ (k.2 j).val := fun h => h6 (Fin.ext h)
          have h11 := x.isLt
          show (((k.2 i).val + (k.2 j).val)/2) % (m+1) = x.val
          rw [show ((k.2 i).val + (k.2 j).val)/2 = x.val by omega]
          exact Nat.mod_eq_of_lt h11
      · push_neg at h4
        obtain ⟨i, rfl⟩ := h4
        exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    have h4 : (univ.image k.2).card ≤ 3 := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    have h5 : ((univ : Finset (Fin 3 × Fin 3)).image fun u =>
        Fin.ofNat' (m+1) (((k.2 u.1).val + (k.2 u.2).val)/2)).card ≤ 9 := card_image_le.trans (by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin])
    have h6 := (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add h4 h5)) _))
    have h7 := (Nat.cast_le (α:=ℝ)).2 h6
    push_cast at h7
    linarith only [h2, h7]
  have hA2 (z : Fin (m+1)) (hz : 1 ≤ z.val) : (m:ℝ)/4 - 14 ≤ (A (.inr z)).card := by
    have h2 := half_card (m:=m) (b:=0) (by norm_num)
    have h3 : (univ.filter fun x : Fin (m+1) => x.val % 2 = 0 ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m) ⊆
        A (.inr z) ∪ {z, Fin.ofNat' (m+1) (z.val/2)} := by
      intro x hx
      by_cases h4 : x = z
      · exact mem_union_right _ (mem_insert.2 (Or.inl h4))
      · by_cases h5 : dd x z = x
        · refine mem_union_right _ (mem_insert_of_mem (mem_singleton.2 (Fin.ext ?_)))
          have h6 := hdd x z
          rw [h5] at h6
          have h7 := hdef x z
          have h8 := x.isLt
          show x.val = (z.val/2) % (m+1)
          rw [show z.val/2 = x.val by omega]
          exact (Nat.mod_eq_of_lt h8).symm
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2, h4, h5⟩)
    have h6 := (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_le_two _))
    have h7 := (Nat.cast_le (α:=ℝ)).2 h6
    push_cast at h7
    linarith only [h2, h7]
  have low (k : ι) (h2 : ∀ x ∈ A k, p ≤ prob (product C.P) (Ev k x)) (h3 : (m:ℝ)/4 - 14 ≤ (A k).card) :
      p/10*m ≤ ((A k).filter fun x => Ev k x y).card := by
    have h4 := card_nsmul_le_sum (A k) _ p h2
    rw [nsmul_eq_mul] at h4
    have h5 := (abs_le.1 (hy k)).1
    have h6 := mul_le_mul_of_nonneg_right h3 hp0.le
    nlinarith only [h4, h5, h6, hp0, hm3']
  have hcs : cs C.q = p/10 := by rw [hp]; rfl
  rw [hcs]
  refine ⟨fun b hb S hS => ?_, fun y0 h2 h3 => ?_⟩
  · obtain ⟨t, ht⟩ := enum_three S hS
    refine (low (.inl (⟨b, hb⟩, t)) (hP1 _) (hA1 _)).trans (Nat.cast_le.2 (card_le_card fun x hx => ?_))
    obtain ⟨h4, h5, h6⟩ := mem_filter.1 hx
    obtain ⟨⟨h7, h8, h9⟩, _, h11⟩ := (mem_filter.1 h4).2
    refine mem_filter.2 ⟨mem_univ _, h7, h8, h9, ?_, fun v hv => ?_, fun v hv v' hv' he => ?_⟩
    · rw [ob_fin]; exact h5
    · obtain ⟨i, rfl⟩ := ht v hv
      exact h6 i
    · obtain ⟨i, rfl⟩ := ht v (mem_coe.1 hv)
      obtain ⟨j, rfl⟩ := ht v' (mem_coe.1 hv')
      exact Classical.byContradiction fun h12 => h11 i j h12 he
  · let z : Fin (m+1) := ⟨y0, Nat.lt_succ_of_le h3⟩
    refine (low (.inr z) (hP2 _) (hA2 z h2)).trans (Nat.cast_le.2 (card_le_card_of_injOn
      (fun x => x.val) (fun x hx => ?_) fun x _ x' _ h => Fin.ext h))
    obtain ⟨h4, h5, h6⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨⟨_, h8, h9⟩, h10, _⟩ := (mem_filter.1 h4).2
    have h12 : gap y0 x.val = distLabel x z := by
      have := hdef x z
      have hz : z.val = y0 := rfl
      unfold gap; omega
    have h13 := hdef x z
    have h14 : x.val ≠ z.val := fun h => h10 (Fin.ext h)
    have hz : z.val = y0 := rfl
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 x.isLt, ?_, ?_⟩, ?_⟩)
    · show 1 ≤ gap y0 x.val; rw [h12]; omega
    · show 10*gap y0 x.val ≤ 9*m; rw [h12]; omega
    · show ({ob 0 x.val, ob 2 (gap y0 x.val)} : Finset (Nm m)) ⊆ _
      rw [h12, insert_subset_iff, singleton_subset_iff, ob_fin]
      exact ⟨h5, h6⟩

end LargeTrees.Place
