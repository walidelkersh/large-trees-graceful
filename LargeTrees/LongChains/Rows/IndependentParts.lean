import LargeTrees.LongChains.Deficits.FillerString
import LargeTrees.LongChains.Rows.LabelVectors
import LargeTrees.LongChains.Rows.MainCluster

/-!
# Classes 3/4: rows made of independent parts

A row is a main cluster with attached strings, that is a product of independent laws on parts of its variables. `push`: law of a function of the outcome;
`glue`, `glues`: product of two parts, of a family of parts. Loads inside a part are those of the part, and gluing keeps `Spread`.
-/

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

section push
variable {A B : Type} [Fintype A] [Fintype B]

/-- Law of `g a`. -/
noncomputable def push (g : A → B) (p : Law A) : Law B where
  mass b := ∑ a, p.mass a * ch (g a = b)
  pos b := sum_nonneg fun a _ => mul_nonneg (p.pos a) (ch_nn _)
  total := by
    rw [sum_comm, ← p.total]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single (g a) (fun b _ hb => by rw [ch_not (Ne.symm hb), mul_zero]) fun h => absurd (mem_univ _) h, ch_of rfl, mul_one]

theorem mean_push (g : A → B) (p : Law A) (F : B → ℝ) : mean (push g p) F = mean p fun a => F (g a) := by
  show ∑ b, (∑ a, p.mass a * ch (g a = b)) * F b = ∑ a, p.mass a * F (g a)
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (g a) (fun b _ hb => by rw [ch_not (Ne.symm hb), mul_zero, zero_mul]) fun h => absurd (mem_univ _) h, ch_of rfl, mul_one]

theorem pr_push (g : A → B) (p : Law A) (Q : B → Prop) : pr (push g p) Q = pr p fun a => Q (g a) := mean_push g p _

/-- Mass of an outcome as a probability. -/
theorem mass_eq (p : Law A) (a : A) : p.mass a = pr p fun a' => a' = a := by
  show _ = ∑ a', p.mass a' * ch (a' = a)
  rw [sum_eq_single a (fun b _ hb => by rw [ch_not hb, mul_zero]) fun h => absurd (mem_univ _) h, ch_of rfl, mul_one]

end push

section product
variable {J : Type} [Fintype J] [DecidableEq J] {A B : Type} [Fintype A] [Fintype B]

/-- A coordinatewise function of independent variables. -/
theorem push_product (P : J → Law A) (g : J → A → B) (ω : J → B) : (push (fun a j => g j (a j)) (product P)).mass ω = (product fun j => push (g j) (P j)).mass ω := by
  show ∑ a : J → A, (∏ j, (P j).mass (a j)) * ch ((fun j => g j (a j)) = ω) = ∏ j, ∑ a, (P j).mass a * ch (g j a = ω j)
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : (fun j => g j (a j)) = ω
  · rw [ch_of h, mul_one]; exact prod_congr rfl fun j _ => by rw [ch_of (congrFun h j), mul_one]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [ch_not h, mul_zero]; exact (prod_eq_zero (mem_univ j) (by rw [ch_not hj, mul_zero])).symm
end product

section glue
variable {J J' S : Type} [Fintype J] [Fintype J'] [Fintype S] [DecidableEq J] [DecidableEq J'] [DecidableEq S] {X : Type} [Fintype X]

/-- Two independent parts. -/
noncomputable def glue (p : Law (J → X)) (q : Law (J' → X)) : Law (J ⊕ J' → X) := push (fun z => Sum.elim z.1 z.2) (Place.both p q)

theorem mean_glue (p : Law (J → X)) (q : Law (J' → X)) (F : (J ⊕ J' → X) → ℝ) : mean (glue p q) F = mean (Place.both p q) fun z => F (Sum.elim z.1 z.2) := mean_push _ _ _
theorem pr_glue_left (p : Law (J → X)) (q : Law (J' → X)) (Q : (J → X) → Prop) : pr (glue p q) (fun ω => Q fun j => ω (.inl j)) = pr p Q := by
  unfold pr; rw [mean_glue]; exact Place.both_fst p q fun ω => ch (Q ω)
theorem pr_glue_right (p : Law (J → X)) (q : Law (J' → X)) (Q : (J' → X) → Prop) : pr (glue p q) (fun ω => Q fun j => ω (.inr j)) = pr q Q := by
  unfold pr; rw [mean_glue]; exact Place.both_snd p q fun ω => ch (Q ω)

theorem glue_mass (p : Law (J → X)) (q : Law (J' → X)) (ω : J ⊕ J' → X) : (glue p q).mass ω = p.mass (fun j => ω (.inl j)) * q.mass fun j => ω (.inr j) := by
  show ∑ z : (J → X) × (J' → X), p.mass z.1 * q.mass z.2 * ch (Sum.elim z.1 z.2 = ω) = p.mass (fun j => ω (.inl j)) * q.mass fun j => ω (.inr j)
  rw [sum_eq_single (fun j => ω (.inl j), fun j => ω (.inr j)) (fun z _ hz => ?_) fun h => absurd (mem_univ _) h]
  · rw [ch_of (funext fun j => by cases j <;> rfl), mul_one]
  · rw [ch_not fun h => hz (by subst h; rfl), mul_zero]

/-- A family of independent parts. -/
noncomputable def glues (p : S → Law (J → X)) : Law (S × J → X) := push (fun z x => z x.1 x.2) (product p)

theorem mean_glues (p : S → Law (J → X)) (F : (S × J → X) → ℝ) : mean (glues p) F = mean (product p) fun z => F fun x => z x.1 x.2 := mean_push _ _ _
theorem pr_glues (p : S → Law (J → X)) (s : S) (Q : (J → X) → Prop) : pr (glues p) (fun ω => Q fun j => ω (s, j)) = pr (p s) Q := by
  unfold pr; rw [mean_glues]; exact mean_coord p s fun ω => ch (Q ω)

theorem glues_mass (p : S → Law (J → X)) (ω : S × J → X) : (glues p).mass ω = ∏ s, (p s).mass fun j => ω (s, j) := by
  show ∑ z : S → J → X, (∏ s, (p s).mass (z s)) * ch ((fun x : S × J => z x.1 x.2) = ω) = ∏ s, (p s).mass fun j => ω (s, j)
  rw [sum_eq_single (fun s j => ω (s, j)) (fun z _ hz => ?_) fun h => absurd (mem_univ _) h]
  · rw [ch_of rfl, mul_one]
  · rw [ch_not fun h => hz (by subst h; rfl), mul_zero]
end glue

section spread
variable {J J' S : Type} [Fintype J] [Fintype J'] [Fintype S] [DecidableEq J] [DecidableEq J'] [DecidableEq S] {H : ℕ} {c c' s : ℝ}

theorem Spread.product {P : J → Law (Fin H)} (hP : ∀ i x, (P i).mass x ≤ s) : Spread 1 s (product P) :=
  ⟨zero_le_one, Unit, inferInstance, Place.unif 1 one_pos |> push fun _ => (), fun _ => P, fun _ => hP, fun ω => by
    rw [one_mul, mean_push]; exact (constant _ _).symm.le⟩

/-- A density at most `c'` costs a factor `c'`. -/
theorem Spread.dens {p p' : Law (J → Fin H)} (h : Spread c s p) (c0 : 0 ≤ c') (hd : ∀ ω, p'.mass ω ≤ c' * p.mass ω) : Spread (c'*c) s p' := by
  obtain ⟨h0, A, _, w, P, hP, hm⟩ := h
  exact ⟨mul_nonneg c0 h0, A, inferInstance, w, P, hP, fun ω => (hd ω).trans ((mul_le_mul_of_nonneg_left (hm ω) c0).trans_eq (mul_assoc _ _ _).symm)⟩

theorem Spread.mix {A : Type} [Fintype A] {w : Law A} {P : A → J → Law (Fin H)} (hP : ∀ a i x, (P a i).mass x ≤ s) : Spread 1 s (mixP w P) :=
  ⟨zero_le_one, A, inferInstance, w, P, hP, fun ω => by rw [one_mul]; exact le_rfl⟩

set_option maxHeartbeats 1000000 in
theorem Spread.glue {p : Law (J → Fin H)} {q : Law (J' → Fin H)} (hp : Spread c s p) (hq : Spread c' s q) : Spread (c*c') s (glue p q) := by
  obtain ⟨h0, A, fA, w, P, hP, hm⟩ := hp; obtain ⟨h0', A', fA', w', P', hP', hm'⟩ := hq
  let R : A × A' → J ⊕ J' → Law (Fin H) := fun a => Sum.elim (P a.1) (P' a.2)
  have hR : ∀ a i x, (R a i).mass x ≤ s := fun a i x => by rcases i with i | i; exacts [hP _ _ _, hP' _ _ _]
  refine ⟨mul_nonneg h0 h0', A × A', instFintypeProd A A', Place.both w w', R, hR, fun ω => ?_⟩
  have e : (mean (Place.both w w') fun a => (RandomTree.Colour.product (Sum.elim (P a.1) (P' a.2))).mass ω) =
      (mean w fun a => (RandomTree.Colour.product (P a)).mass fun j => ω (.inl j)) * mean w' fun a => (RandomTree.Colour.product (P' a)).mass fun j => ω (.inr j) := by
    rw [← Place.both_mul]
    refine congrArg _ (funext fun a => ?_)
    show ∏ j, (Sum.elim (P a.1) (P' a.2) j).mass (ω j) = (∏ j, (P a.1 j).mass (ω (.inl j))) * ∏ j, (P' a.2 j).mass (ω (.inr j))
    rw [Fintype.prod_sum_type]; rfl
  rw [glue_mass, e]
  have m1 := hm fun j => ω (.inl j)
  have m2 := hm' fun j => ω (.inr j)
  have m3 := p.pos fun j => ω (.inl j)
  have m4 := q.pos fun j => ω (.inr j)
  generalize (mean w fun a => (RandomTree.Colour.product (P a)).mass fun j => ω (.inl j)) = x at m1 ⊢
  generalize (mean w' fun a => (RandomTree.Colour.product (P' a)).mass fun j => ω (.inr j)) = y at m2 ⊢
  calc _ ≤ (c*x)*(c'*y) := mul_le_mul m1 m2 m4 (m3.trans m1)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem Spread.glues {p : S → Law (J → Fin H)} (hp : ∀ i, Spread c s (p i)) (hc : 0 ≤ c) : Spread (c^Fintype.card S) s (glues p) := by
  choose h0 A fA w P hP hm using hp
  let W : Law (∀ i, A i) :=
    { mass := fun a => ∏ i, (w i).mass (a i), pos := fun a => prod_nonneg fun i _ => (w i).pos _
      total := by rw [← Fintype.piFinset_univ, ← prod_univ_sum]; exact prod_eq_one fun i _ => (w i).total }
  let R : (∀ i, A i) → S × J → Law (Fin H) := fun a x => P x.1 (a x.1) x.2
  have hR : ∀ a i x, (R a i).mass x ≤ s := fun a x y => hP x.1 (a x.1) x.2 y
  refine ⟨pow_nonneg hc _, ∀ i, A i, Pi.instFintype, W, R, hR, fun ω => ?_⟩
  have e : (mean W fun a => (RandomTree.Colour.product fun x : S × J => P x.1 (a x.1) x.2).mass ω) = ∏ i, mean (w i) fun a => (RandomTree.Colour.product (P i a)).mass fun j => ω (i, j) := by
    show ∑ a : ∀ i, A i, (∏ i, (w i).mass (a i)) * (∏ x : S × J, (P x.1 (a x.1) x.2).mass (ω x)) = ∏ i, ∑ a, (w i).mass a * ∏ j, (P i a j).mass (ω (i, j))
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun a _ => ?_
    rw [prod_mul_distrib, Fintype.prod_prod_type]
  rw [glues_mass, e]
  refine (prod_le_prod (fun i _ => (p i).pos _) fun i _ => hm i _).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ]

/-- Shifted labels. -/
theorem Spread.push {M : ℕ} {p : Law (J → Fin M)} (hp : Spread c s p) (hs : 0 ≤ s) {g : Fin M → Fin H} (hg : Function.Injective g) : Spread c s (push (fun a j => g (a j)) p) := by
  obtain ⟨h0, A, fA, w, P, hP, hm⟩ := hp
  refine ⟨h0, A, fA, w, fun a j => LongChains.push g (P a j), fun a j x => ?_, fun ω => ?_⟩
  · show ∑ y, (P a j).mass y * ch (g y = x) ≤ s
    by_cases h : ∃ y, g y = x
    · obtain ⟨y, rfl⟩ := h
      rw [sum_eq_single y (fun z _ hz => by rw [ch_not fun e => hz (hg e), mul_zero]) fun h => absurd (mem_univ _) h, ch_of rfl, mul_one]
      exact hP a j y
    · rw [sum_eq_zero fun y _ => by rw [ch_not fun e => h ⟨y, e⟩, mul_zero]]; exact hs
  · rw [show (mean w fun a => (RandomTree.Colour.product fun j => LongChains.push g (P a j)).mass ω) = mean w fun a => (LongChains.push (fun a j => g (a j)) (RandomTree.Colour.product (P a))).mass ω from
      congrArg _ (funext fun a => (push_product (P a) (fun _ => g) ω).symm)]
    show ∑ z, p.mass z * ch ((fun j => g (z j)) = ω) ≤ c * ∑ a, w.mass a * ∑ z, (RandomTree.Colour.product (P a)).mass z * ch ((fun j => g (z j)) = ω)
    refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hm z) (ch_nn _)).trans_eq ?_
    unfold mean
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun z _ => by ring

/-- Main clusters. -/
theorem clus_spread {N b T m : ℕ} {θ : ℝ} {w : ℕ → ℝ} (hb : 0 < b) (hN : 0 < N) (hH : N*b + 2*T = H) (hw : BaseW N w) (B : J → Bool) (h κ : J → ℕ) :
    Spread 1 (1/b) (clus hb hN hH hw m θ B h κ) := Spread.mix fun _ _ _ => ublk_atom hb hN hH _ _

/-- Mixtures over a finite set of numbers. -/
theorem Spread.mixS {S : Finset ℕ} {w : ℕ → ℝ} {P : ℕ → J → Law (Fin H)} {h0 : ∀ k ∈ S, 0 ≤ w k} {h1 : ∑ k ∈ S, w k = 1} (hP : ∀ k i x, (P k i).mass x ≤ s) :
    Spread 1 s (LongChains.mix S w (fun k => RandomTree.Colour.product (P k)) h0 h1) := by
  refine ⟨zero_le_one, S, inferInstance, ⟨fun k => w k.1, fun k => h0 _ k.2, by rw [sum_coe_sort S w]; exact h1⟩, fun k => P k.1, fun k => hP k.1, fun ω => ?_⟩
  rw [one_mul]
  exact (sum_coe_sort S fun k => w k * (RandomTree.Colour.product (P k)).mass ω).symm.le

section string
variable {u b : ℕ} (hu : 0 < u) (hb : 0 < b) (q : ℕ) {P₀ P₁ : Law (Fin (20*(u*b)))}

theorem bl_atom (i : ℕ) (x : Fin (20*(u*b))) : (bl hu hb i).mass x ≤ 1/b := by
  show (if _ then _ else _) ≤ _
  split_ifs
  · exact le_rfl
  · positivity

theorem un_atom (x : Fin (20*(u*b))) : (un hu hb).mass x ≤ 1/b := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  refine one_div_le_one_div_of_le b0 (Nat.cast_le.2 ?_)
  calc b = 1*b := (one_mul b).symm
    _ ≤ 20*u*b := Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_assoc _ _ _

/-- Segments of strings. -/
theorem seg_spread (h0 : ∀ x, P₀.mass x ≤ 1/b) (h1 : ∀ x, P₁.mass x ≤ 1/b) {Z : Law (Fin (q+13+1) → Fin (20*(u*b)))} (hZ : ∀ ω, Z.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) : Spread 2 (1/b) Z := by
  have h : Spread 1 (1/b) (zref hu hb q P₀ P₁) := Spread.mixS (P := fun k => zlaw hu hb q P₀ P₁ k) fun k i x => by
    show (zlaw hu hb q P₀ P₁ k i).mass x ≤ _
    unfold zlaw; split_ifs; exacts [h0 x, h1 x, bl_atom hu hb _ x, bl_atom hu hb _ x]
  simpa only [mul_one] using h.dens zero_le_two hZ

/-- Windows of strings. -/
theorem win_spread {F : Law (Fin (0+13+1) → Fin (20*(u*b)))} (hF : ∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω) : Spread 2 (1/b) F := by
  have h : Spread 1 (1/b) (win14 hu hb) := Spread.product (P := fun _ => un hu hb) fun _ => un_atom hu hb
  simpa only [mul_one] using h.dens zero_le_two hF
end string

end spread
end LargeTrees.LongChains
