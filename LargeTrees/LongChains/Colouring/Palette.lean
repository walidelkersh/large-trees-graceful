import LargeTrees.Completion.Pools
import LargeTrees.LongChains.Deficits.ZigzagFillers
import LargeTrees.LongChains.Gadgets.Gadget
import LargeTrees.LongChains.Gadgets.Routing
import LargeTrees.LongChains.Rows.PartialLabelling

/-!
# Classes 3/4: the colouring of all slots

Slots `(0,x)`: label of an ordinary packet, `(1,x)`: centre of a gadget, `(2,x)`: end of a hole, `(3,d)`: length (above `cut` free whatever its colour). **`palette`**: starting from the pools of D.3 (`poolProd`), gadget centres are drawn with
probabilities `t`, and the free slots are divided among the families `K` with prescribed probabilities `a`. Slots given away never block a common label; every slot depends on at most 56 trials, every trial serves at most 56 slots.
-/

namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- Labels that can be the centre of a gadget. -/
def Val (H x : ℕ) : Prop := 1 ≤ x ∧ x < H ∧ 2*x ≠ H ∧ 2*x + 1 ≠ H

theorem rk_ltH {H p : ℕ} (h : p < H) : rk H p < H := by unfold rk; split_ifs <;> omega
theorem ldep_rkH {H p : ℕ} (h : p < H) : ldep H (rk H p) = p := by unfold ldep rk; split_ifs <;> omega

theorem cell_cov {H : ℕ} {x : Fin H} (hx : Val H x) {y : ℕ} (hy : y < H) : y ∈ cell H (1, x) ↔ Cov (ldep H y) (ldep H x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have e : y ∈ cell H (1, x) ↔ y = x.1 ∨ y = H - x.1 ∨ y = H - 1 - x.1 := by unfold cell; simp
  rw [e]
  unfold Cov ldep
  split_ifs <;> omega

section anyInst
variable {α β : Type} {i : DecidableEq α} {s s' : Finset α} {a a' : α}
theorem un_or (h : a ∈ @Union.union _ (@Finset.instUnion α i) s s') : a ∈ s ∨ a ∈ s' := mem_union.1 h
theorem im_ex {f : β → α} {r : Finset β} (h : a ∈ @Finset.image β α i f r) : ∃ x ∈ r, f x = a := mem_image.1 h
theorem bi_ex {f : β → Finset α} {r : Finset β} (h : a ∈ @Finset.biUnion β α i r f) : ∃ x ∈ r, a ∈ f x := mem_biUnion.1 h
theorem fi_an {p : α → Prop} {d : DecidablePred p} (h : a ∈ @Finset.filter α p d s) : a ∈ s ∧ p a := mem_filter.1 h
theorem in_or (h : a ∈ @Insert.insert _ _ (@Finset.instInsert α i) a' s) : a = a' ∨ a ∈ s := mem_insert.1 h
end anyInst

theorem riv_near {H : ℕ} {x y : Fin H × Unit} (h : y ∈ rivals x) : y.1.1 ≤ x.1.1+2 ∧ x.1.1 ≤ y.1.1+2 := by unfold rivals at h; simp only [mem_filter] at h; exact h.2.2

theorem mean_ch {A : Type} [Fintype A] (p : Law A) (a : A) : mean p (fun c => ch (c = a)) = p.mass a :=
  (sum_eq_single a (fun c _ h => by show p.mass c * ch (c = a) = 0; rw [ch_not h, mul_zero]) fun h => absurd (mem_univ _) h).trans (by show p.mass a * ch (a = a) = _; rw [ch_of rfl, mul_one])

theorem pool_mass {H : ℕ} {q : ℝ} (hF : Feasible H q) (i : Completion.Draw H) : (poolLaw q i).mass 0 = firstMass q i ∧ (poolLaw q i).mass 1 = secondMass q i ∧ (poolLaw q i).mass 2 = 1 - (firstMass q i + secondMass q i) := by
  unfold poolLaw
  rw [dif_pos (hF.fit i)]
  exact ⟨rfl, rfl, rfl⟩

/-- At most `7 c` elements near a position, if every position has at most `c`. -/
theorem near_le {T κ : Type} [Fintype T] [Fintype κ] (ps : T → ℕ) (kd : T → κ) (h : Function.Injective fun t => (ps t, kd t)) (p : ℕ) : (univ.filter fun t => ps t ≤ p+3 ∧ p ≤ ps t + 3).card ≤ 7 * Fintype.card κ := by
  refine (card_le_card_of_injOn (t := Icc (p-3) (p+3) ×ˢ (univ : Finset κ)) (fun t => (ps t, kd t)) (fun t ht => ?_) fun t _ t' _ e => h e).trans ?_
  · have := (mem_filter.1 (mem_coe.1 ht)).2
    exact mem_coe.2 (mem_product.2 ⟨mem_Icc.2 ⟨by show p - 3 ≤ ps t; omega, this.1⟩, mem_univ _⟩)
  · rw [card_product, Nat.card_Icc, card_univ]; exact Nat.mul_le_mul_right _ (by omega)

variable {H : ℕ}

abbrev Tr1 (H : ℕ) := Completion.Draw H ⊕ ((Fin H × Unit) ⊕ (Fin H × Unit))
abbrev Tr2 (H : ℕ) := Tr1 H ⊕ (Fin 4 × Fin H)

/-- Position and kind of a trial. -/
def tpos2 : Tr2 H → ℕ × (Bool ⊕ (Bool ⊕ Fin 4))
  | .inl (.inl (σ, x)) => (ldep H x, .inl σ)
  | .inl (.inr (.inl x)) => (x.1, .inr (.inl false))
  | .inl (.inr (.inr x)) => (x.1, .inr (.inl true))
  | .inr (c, x) => (ldep H x, .inr (.inr c))

theorem ldep_inj {x y : Fin H} (h : ldep H x = ldep H y) : x = y := Fin.ext (by rw [← rk_dep x.2, h, rk_dep y.2])

theorem tpos2_inj : Function.Injective (tpos2 (H := H)) := by
  rintro (((⟨σ, x⟩) | (⟨x, _⟩ | ⟨x, _⟩)) | ⟨c, x⟩) (((⟨τ, y⟩) | (⟨y, _⟩ | ⟨y, _⟩)) | ⟨c', y⟩) h <;>
    simp only [tpos2, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, and_true] at h
  · rw [ldep_inj h.1, h.2]
  · rw [Fin.ext h]
  · rw [Fin.ext h]
  · rw [ldep_inj h.1, h.2]
/-- Trials near the position of a slot. -/
noncomputable def tzN (z : Fin 4 × Fin H) : Finset (Tr2 H) := univ.filter fun i => (tpos2 i).1 ≤ ldep H z.2 + 3 ∧ ldep H z.2 ≤ (tpos2 i).1 + 3

theorem tzN_card (z : Fin 4 × Fin H) : (tzN z).card ≤ 56 := by
  have := near_le (fun i : Tr2 H => (tpos2 i).1) (fun i => (tpos2 i).2) tpos2_inj (ldep H z.2)
  rwa [show Fintype.card (Bool ⊕ (Bool ⊕ Fin 4)) = 8 from rfl] at this

theorem tzN_few (i : Tr2 H) : (univ.filter fun z : Fin 4 × Fin H => i ∈ tzN z).card ≤ 56 := by
  have h := near_le (fun z : Fin 4 × Fin H => ldep H z.2) (fun z => z.1) (fun z z' e => Prod.ext (congrArg Prod.snd e) (ldep_inj (congrArg Prod.fst e))) (tpos2 i).1
  refine (card_le_card fun z hz => ?_).trans (h.trans (by rw [Fintype.card_fin]; norm_num))
  have := (mem_filter.1 (mem_filter.1 hz).2).2
  exact mem_filter.2 ⟨mem_univ _, by omega, by omega⟩

theorem Depends.sub {I A : Type} {s s' : Finset I} {F : (I → A) → ℝ} (h : Depends s F) (hs : s ⊆ s') : Depends s' F := fun x y hxy => h x y fun i hi => hxy i (hs hi)

theorem ch_iff {p q : Prop} (h : ch p = ch q) : p ↔ q := by unfold ch at h; split_ifs at h <;> simp_all

/-- Gadgets that cover a label. -/
theorem cov_sum (t : ℕ → ℝ) (t0 : ∀ x, 0 ≤ t x) (tv : ∀ x, ¬ Val H x → t x = 0) (y : Fin H) :
    ∑ p ∈ univ.filter (fun p : Fin H × Unit => Cov (ldep H y) p.1), t (rk H p.1) ≤ t y + t (H - y) + t (H - 1 - y) := by
  have one (c : ℕ) : ∑ p : Fin H × Unit, ch (rk H p.1 = c) * t c ≤ t c := by
    rw [← sum_mul]
    refine mul_le_of_le_one_left (t0 c) ?_
    have : (univ.filter fun p : Fin H × Unit => rk H p.1 = c).card ≤ 1 := card_le_one.2 fun p hp p' hp' => by
      refine Prod.ext (Fin.ext ?_) rfl
      rw [← ldep_rkH p.1.2, ← ldep_rkH p'.1.2, (mem_filter.1 hp).2, (mem_filter.1 hp').2]
    refine le_trans (le_of_eq ?_) (Nat.cast_le (α := ℝ).2 this |>.trans_eq Nat.cast_one)
    rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun p _ => by unfold ch; split_ifs <;> simp
  refine le_trans ?_ (add_le_add (add_le_add (one y) (one (H-y))) (one (H-1-y)))
  rw [← sum_add_distrib, ← sum_add_distrib, sum_filter]
  refine sum_le_sum fun p _ => ?_
  have n (c : ℕ) : 0 ≤ ch (rk H p.1 = c) * t c := mul_nonneg (ch_nn _) (t0 c)
  split_ifs with h
  · by_cases hv : Val H (rk H p.1)
    · have h1 := (cell_cov (x := ⟨rk H p.1, rk_ltH p.1.2⟩) hv y.2).2 (by dsimp only; rwa [ldep_rkH p.1.2])
      have h2 : rk H p.1 = y ∨ rk H p.1 = H - y ∨ rk H p.1 = H - 1 - y := by
        obtain ⟨v1, v2, v3, v4⟩ := hv
        unfold cell at h1; simp only [Set.mem_setOf_eq, true_and] at h1; omega
      rcases h2 with h2 | h2 | h2
      · have : ch (rk H p.1 = y) * t y = t (rk H p.1) := by rw [ch_of h2, one_mul, h2]
        linarith [n (H-y), n (H-1-y)]
      · have : ch (rk H p.1 = H - y) * t (H-y) = t (rk H p.1) := by rw [ch_of h2, one_mul, h2]
        linarith [n y, n (H-1-y)]
      · have : ch (rk H p.1 = H - 1 - y) * t (H-1-y) = t (rk H p.1) := by rw [ch_of h2, one_mul, h2]
        linarith [n y, n (H-y)]
    · rw [tv _ hv]; linarith [n y, n (H-y), n (H-1-y)]
  · linarith [n y, n (H-y), n (H-1-y)]

/-- Colours of the pools in the extended trials. -/
def bsc (ω : Tr1 H → Hue × Bool) : Completion.Draw H → Hue := fun i => (ω (.inl i)).1

/-- Position of a label as a gadget centre. -/
def psc (x : Fin H) : Fin H × Unit := (⟨ldep H x, dep_lt x.2⟩, ())

/-- A slot is free. -/
def Ev (cut : ℕ) (sel : Fin H × Unit → (Tr1 H → Hue × Bool) → Prop) (z : Fin 4 × Fin H) (ω : Tr1 H → Hue × Bool) : Prop :=
  (z.1 = 0 → bsc ω (false, z.2) = 2 ∧ ∀ p : Fin H × Unit, Cov (ldep H z.2) p.1 → ¬ sel p ω) ∧ (z.1 = 1 → Val H z.2 ∧ sel (psc z.2) ω) ∧ (z.1 = 2 → bsc ω (false, z.2) = 0) ∧ (z.1 = 3 → z.2.1 ≤ cut → bsc ω (true, z.2) ≠ 1)

section ev
variable {cut : ℕ} {sel : Fin H × Unit → (Tr1 H → Hue × Bool) → Prop} {x : Fin H} {ω : Tr1 H → Hue × Bool}
theorem ev0 : Ev cut sel (0, x) ω ↔ bsc ω (false, x) = 2 ∧ ∀ p : Fin H × Unit, Cov (ldep H x) p.1 → ¬ sel p ω := ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun h => (by simp at h), fun h => (by simp at h), fun h => (by simp at h)⟩⟩
theorem ev1 : Ev cut sel (1, x) ω ↔ Val H x ∧ sel (psc x) ω := ⟨fun h => h.2.1 rfl, fun h => ⟨fun h => (by simp at h), fun _ => h, fun h => (by simp at h), fun h => (by simp at h)⟩⟩
theorem ev2 : Ev cut sel (2, x) ω ↔ bsc ω (false, x) = 0 := ⟨fun h => h.2.2.1 rfl, fun h => ⟨fun h => (by simp at h), fun h => (by simp at h), fun _ => h, fun h => (by simp at h)⟩⟩
theorem ev3 : Ev cut sel (3, x) ω ↔ (x.1 ≤ cut → bsc ω (true, x) ≠ 1) := ⟨fun h => h.2.2.2 rfl, fun h => ⟨fun h => (by simp at h), fun h => (by simp at h), fun h => (by simp at h), fun _ => h⟩⟩

/-- Trials of the first stage near a slot. -/
noncomputable def tz1 (z : Fin 4 × Fin H) : Finset (Tr1 H) := univ.filter fun i => (.inl i : Tr2 H) ∈ tzN z

theorem mem_tz1 {z : Fin 4 × Fin H} {i : Tr1 H} (h1 : (tpos2 (.inl i : Tr2 H)).1 ≤ ldep H z.2 + 3) (h2 : ldep H z.2 ≤ (tpos2 (.inl i : Tr2 H)).1 + 3) : i ∈ tz1 z :=
  mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩

theorem bsc_congr {z : Fin 4 × Fin H} {ω ω' : Tr1 H → Hue × Bool} (h : ∀ i ∈ tz1 z, ω i = ω' i) (σ : Bool) : bsc ω (σ, z.2) = bsc ω' (σ, z.2) :=
  congrArg Prod.fst (h _ (mem_tz1 (by simp only [tpos2]; omega) (by simp only [tpos2]; omega)))

/-- Freeness depends on the trials near the slot. -/
theorem ev_dep (hsel : ∀ (z : Fin 4 × Fin H) (ω ω' : Tr1 H → Hue × Bool), (∀ i ∈ tz1 z, ω i = ω' i) → ∀ p : Fin H × Unit, Cov (ldep H z.2) p.1 → (sel p ω ↔ sel p ω')) (z : Fin 4 × Fin H) :
    Depends (tz1 z) fun ω => ch (Ev cut sel z ω) := fun ω ω' h => by
  have e : Ev cut sel z ω ↔ Ev cut sel z ω' := by
    unfold Ev
    rw [bsc_congr h false, bsc_congr h true]
    exact and_congr (imp_congr_right fun _ => and_congr_right fun _ => forall_congr' fun p => imp_congr_right fun hp => not_congr (hsel z ω ω' h p hp))
      (and_congr (imp_congr_right fun _ => and_congr_right fun _ => hsel z ω ω' h _ (by unfold Cov psc; dsimp only; omega)) Iff.rfl)
  show ch _ = ch _
  rw [e]
end ev

/-- Probability that a slot is free. -/
noncomputable def freeP (cut : ℕ) (q : ℝ) (t : ℕ → ℝ) (z : Fin 4 × Fin H) : ℝ :=
  if z.1 = 0 then 1 - (uProb q z.2 + pProb q z.2) - (t z.2 + t (H - z.2) + t (H - 1 - z.2)) else if z.1 = 1 then t z.2 else if z.1 = 2 then uProb q z.2 else if z.2.1 ≤ cut then 1 - dProb q z.2 else 1

set_option maxHeartbeats 400000 in
/-- **The colouring.** -/
theorem palette (cut : ℕ) {q : ℝ} (hF : Feasible H q) (small : ∀ x : Fin H, uProb q x + pProb q x ≤ 0.1) {K : Type} [Fintype K] (t : ℕ → ℝ) (t0 : ∀ x, 0 ≤ t x) (t1 : ∀ x, t x ≤ 0.001)
    (tv : ∀ x, ¬ Val H x → t x = 0) (a : Fin 4 × Fin H → K → ℝ) (a0 : ∀ z k, 0 ≤ a z k) (ha : ∀ z, ∑ k, a z k ≤ freeP cut q t z) :
    ∃ (A : Type) (_ : Fintype A) (P : Tr2 H → Law A) (base : (Tr2 H → A) → Completion.Draw H → Hue) (col : Fin 4 × Fin H → (Tr2 H → A) → Option K),
      (∀ F : (Completion.Draw H → Hue) → ℝ, mean (product P) (fun ω => F (base ω)) = mean (poolProd H q) F) ∧
      (∀ z k, Depends (tzN z) fun ω => ch (col z ω = some k)) ∧ (∀ z k, mean (product P) (fun ω => ch (col z ω = some k)) = a z k) ∧
      (∀ i, Depends (univ.filter fun j : Tr2 H => tpos2 j = tpos2 (.inl (.inl i) : Tr2 H)) fun ω => ((base ω i).1 : ℝ)) ∧
      (∀ x k ω, col (0, x) ω = some k → base ω (false, x) = 2) ∧ (∀ x k ω, col (1, x) ω = some k → Val H x ∧ ∀ y : Fin H, y.1 ∈ cell H (1, x) → base ω (false, y) = 2) ∧
      (∀ x k ω, col (2, x) ω = some k → base ω (false, x) = 0) ∧ (∀ d k ω, col (3, d) ω = some k → d.1 ≤ cut → base ω (true, d) ≠ 1) ∧
      (∀ z z' k k' ω, z.1 ≠ 3 → z'.1 ≠ 3 → z ≠ z' → col z ω = some k → col z' ω = some k' → Disjoint (cell H z) (cell H z')) ∧
      (∀ d k, cut < d.1 → Depends {(.inr (3, d) : Tr2 H)} fun ω => ch (col (3, d) ω = some k)) ∧ ∀ x k, Depends ((tzN (0, x)).filter fun i => ∀ d, i ≠ .inr (3, d)) fun ω => ch (col (0, x) ω = some k) := by
  have mb (i : Completion.Draw H) (c : Hue) : mean (poolProd H q) (fun ω => ch (ω i = c)) = (poolLaw q i).mass c := (mean_coord _ i fun a => ch (a = c)).trans (mean_ch _ _)
  let main : ℕ → (Completion.Draw H → Hue) → Prop := fun i ω => ∀ h : i < H, ω (false, ⟨rk H i, rk_ltH h⟩) = 2
  let β : ℕ → Finset (Completion.Draw H) := fun i => if h : i < H then {(false, ⟨rk H i, rk_ltH h⟩)} else ∅
  let m : ℕ → ℝ := fun i => if h : i < H then 1 - (uProb q (⟨rk H i, rk_ltH h⟩ : Fin H) + pProb q (⟨rk H i, rk_ltH h⟩ : Fin H)) else 1
  have hβ (i) : (β i).card ≤ 1 := by dsimp only [β]; split_ifs <;> simp
  have hdep (i) : Depends (β i) fun ω => ch (main i ω) := fun ω ω' h => by
    dsimp only [main]
    by_cases hi : i < H
    · have := h (false, ⟨rk H i, rk_ltH hi⟩) (by dsimp only [β]; rw [dif_pos hi]; exact mem_singleton_self _)
      simp only [this]
    · simp only [hi, IsEmpty.forall_iff]
  have hm (i) : mean (product (poolLaw q)) (fun ω => ch (main i ω)) = m i := by
    dsimp only [main, m]
    by_cases hi : i < H
    · rw [dif_pos hi]; simp only [hi, forall_true_left]
      exact (mb _ 2).trans (pool_mass hF _).2.2
    · rw [dif_neg hi]; simp only [hi, IsEmpty.forall_iff]
      rw [show (fun _ : Completion.Draw H → Hue => ch True) = fun _ => 1 from funext fun _ => ch_of trivial]; exact constant _ _
  have m9 (i) : 0.9 ≤ m i := by
    dsimp only [m]; split_ifs with hi
    · linarith [small ⟨rk H i, rk_ltH hi⟩]
    · norm_num
  obtain ⟨P₁, sel, g1, g2, g3, g4, g5, g6⟩ := exists_gadgets (τ := Unit) (H := H) (poolLaw q) β main m hdep hm m9 (fun p => t (rk H p.1)) (fun _ => t0 _) (fun _ => by linarith [t1 (rk H ‹Fin H × Unit›.1)]) fun x => by
    have hc : (rivals x).card ≤ 5 := by
      refine (card_le_card_of_injOn (t := Icc (x.1.1-2) (x.1.1+2)) (fun y => y.1.1) (fun y hy => ?_) fun y _ y' _ e => Prod.ext (Fin.ext e) rfl).trans (by rw [Nat.card_Icc]; omega)
      have := riv_near (mem_coe.1 hy); exact mem_coe.2 (mem_Icc.2 (by show x.1.1 - 2 ≤ y.1.1 ∧ y.1.1 ≤ x.1.1 + 2; omega))
    refine (sum_le_card_nsmul _ _ _ fun y _ => t1 _).trans ?_
    rw [nsmul_eq_mul]
    have : ((rivals x).card : ℝ) ≤ 5 := by exact_mod_cast hc
    linarith
  have mrk (x : Fin H) (ω : Completion.Draw H → Hue) : main (ldep H x) ω ↔ ω (false, x) = 2 := by
    dsimp only [main]
    have e : (⟨rk H (ldep H x), rk_ltH (dep_lt x.2)⟩ : Fin H) = x := Fin.ext (rk_dep x.2)
    constructor
    · intro h; have := h (dep_lt x.2); rwa [e] at this
    · intro h _; rwa [e]
  have hsel (z : Fin 4 × Fin H) (ω ω' : Tr1 H → Hue × Bool) (h : ∀ i ∈ tz1 z, ω i = ω' i) (p : Fin H × Unit) (hp : Cov (ldep H z.2) p.1) : sel p ω ↔ sel p ω' := by
    refine ch_iff (g4 p ω ω' fun i hi => h i ?_)
    rcases un_or hi with hi | hi
    · obtain ⟨d, hd, rfl⟩ := im_ex hi
      obtain ⟨k, hk, hd⟩ := bi_ex hd
      replace hk := fi_an hk
      have hk' := hk.2
      dsimp only [β] at hd
      split_ifs at hd with hk2
      · rw [mem_singleton.1 hd]
        unfold Cov at hp hk'
        refine mem_tz1 ?_ ?_ <;> simp only [tpos2, ldep_rkH hk2] <;> omega
      · simp at hd
    · unfold Cov at hp
      rcases un_or hi with hi | hi
      · obtain ⟨y, hy, rfl⟩ := im_ex hi
        replace hy := in_or hy
        have : y.1.1 ≤ p.1.1 + 2 ∧ p.1.1 ≤ y.1.1 + 2 := by
          rcases hy with rfl | hy
          · omega
          · exact riv_near hy
        refine mem_tz1 ?_ ?_ <;> simp only [Function.comp, tpos2] <;> omega
      · rw [mem_singleton.1 hi]
        refine mem_tz1 ?_ ?_ <;> simp only [tpos2] <;> omega
  have pool (i : Completion.Draw H) (c : Hue) : mean (product P₁) (fun ω => ch (bsc ω i = c)) = (poolLaw q i).mass c := by
    rw [← mb i c]
    exact g1 fun ω => ch (ω i = c)
  have hmean (z) : ∑ k, a z k ≤ mean (product P₁) fun ω => ch (Ev cut sel z ω) := by
    refine (ha z).trans ?_
    obtain ⟨c, x⟩ := z
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · have e1 : (fun ω => ch (Ev cut sel (0, x) ω)) = fun ω => ch ((main (ldep H x) fun i => (ω (Sum.inl i)).1) ∧ ∀ p : Fin H × Unit, Cov (ldep H x) p.1 → ¬ sel p ω) :=
        funext fun ω => congrArg ch (propext (ev0.trans (and_congr_left fun _ => (mrk x (bsc ω)).symm)))
      rw [e1, g6]
      have e2 : m (ldep H x) = 1 - (uProb q x + pProb q x) := by
        dsimp only [m]; rw [dif_pos (dep_lt x.2)]
        rw [show (⟨rk H (ldep H x), rk_ltH (dep_lt x.2)⟩ : Fin H) = x from Fin.ext (rk_dep x.2)]
      have e3 := cov_sum t t0 tv x
      show 1 - (uProb q x + pProb q x) - (t x + t (H - x) + t (H - 1 - x)) ≤ _
      rw [e2]; linarith
    · show t x ≤ _
      by_cases hv : Val H x
      · have e1 : (fun ω => ch (Ev cut sel (1, x) ω)) = fun ω => ch (sel (psc x) ω) := funext fun ω => by rw [ev1, and_iff_right hv]
        rw [e1, g5]; dsimp only [psc]; rw [rk_dep x.2]
      · rw [tv _ hv]; exact mean_nn _ fun _ => ch_nn _
    · show uProb q x ≤ _
      have e1 : (fun ω => ch (Ev cut sel (2, x) ω)) = fun ω => ch (bsc ω (false, x) = 0) := funext fun ω => by rw [ev2]
      rw [e1, pool, (pool_mass hF _).1]; exact le_rfl
    · show (if x.1 ≤ cut then 1 - dProb q x else 1) ≤ _
      by_cases hx : x.1 ≤ cut
      swap
      · rw [if_neg hx, show (fun ω => ch (Ev cut sel (3, x) ω)) = fun _ => 1 from funext fun ω => ch_of (ev3.2 fun h => absurd h hx), constant]
      rw [if_pos hx]
      have e1 : (fun ω => ch (Ev cut sel (3, x) ω)) = fun ω => 1 - ch (bsc ω (true, x) = 1) := funext fun ω => by
        rw [ev3, forall_prop_of_true hx]
        by_cases h : bsc ω (true, x) = 1
        · rw [ch_not (not_not.2 h), ch_of h, sub_self]
        · rw [ch_of h, ch_not h, sub_zero]
      rw [e1, RandomTree.Colour.sub, constant, pool, (pool_mass hF _).2.1]; exact le_rfl
  obtain ⟨P₂, col, h1, h2, h3, h4⟩ := exists_alloc P₁ (Ev cut sel) (fun z => if z.1 = 3 ∧ cut < z.2.1 then ∅ else tz1 z) (fun z => by
    dsimp only
    split_ifs with h
    · obtain ⟨c, d⟩ := z; obtain ⟨rfl, h⟩ := h
      have e : ∀ ω, Ev cut sel (3, d) ω := fun ω => ev3.2 fun h' => absurd h' (not_le.2 h)
      exact fun ω ω' _ => (ch_of (e ω)).trans (ch_of (e ω')).symm
    · exact ev_dep hsel z) a a0 hmean
  have cen {x : Fin H} {ω} (h : Ev cut sel (1, x) ω) {y : Fin H} (hy : y.1 ∈ cell H (1, x)) : bsc ω (false, y) = 2 :=
    (mrk y _).1 (g2 _ ω (ev1.1 h).2 _ ((cell_cov (ev1.1 h).1 y.2).1 hy))
  have cl {x : Fin H} {c : Fin 4} (hc : c ≠ 1) {y : ℕ} (h : y ∈ cell H (c, x)) : y = x := h.elim id fun h => absurd h.1 hc
  have hdis {z z' : Fin 4 × Fin H} {ω} (n : z.1 ≠ 3) (n' : z'.1 ≠ 3) (hz : Ev cut sel z ω) (hz' : Ev cut sel z' ω) {y : ℕ} (hy : y ∈ cell H z) (hy' : y ∈ cell H z') : z = z' := by
    have key0 {x x' : Fin H} (h : Ev cut sel (0, x) ω) (h' : Ev cut sel (1, x') ω) (hx : x.1 ∈ cell H (1, x')) : False := (ev0.1 h).2 _ ((cell_cov (ev1.1 h').1 x.2).1 hx) (ev1.1 h').2
    have key2 {x x' : Fin H} (h : Ev cut sel (2, x) ω) (h' : Ev cut sel (1, x') ω) (hx : x.1 ∈ cell H (1, x')) : False := by have := cen h' hx; rw [ev2.1 h] at this; exact absurd this (by decide)
    have key02 {x : Fin H} (h : Ev cut sel (0, x) ω) (h' : Ev cut sel (2, x) ω) : False := by have := (ev0.1 h).1; rw [ev2.1 h'] at this; exact absurd this (by decide)
    obtain ⟨c, x⟩ := z; obtain ⟨c', x'⟩ := z'
    dsimp only at n n'
    have c3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    have c3' : c' = 0 ∨ c' = 1 ∨ c' = 2 := by omega
    rcases c3 with rfl | rfl | rfl <;> rcases c3' with rfl | rfl | rfl
    · rw [Fin.ext ((cl (by decide) hy).symm.trans (cl (by decide) hy'))]
    · rw [cl (by decide) hy] at hy'; exact (key0 hz hz' hy').elim
    · obtain rfl : x = x' := Fin.ext ((cl (by decide) hy).symm.trans (cl (by decide) hy')); exact (key02 hz hz').elim
    · rw [cl (by decide) hy'] at hy; exact (key0 hz' hz hy).elim
    · have yH : y < H := by
        have := (ev1.1 hz).1.1; have := x.2
        rcases hy with h | ⟨-, h | h⟩ <;> dsimp only at h <;> omega
      have := g3 _ _ ω _ (ev1.1 hz).2 (ev1.1 hz').2 ((cell_cov (ev1.1 hz).1 yH).1 hy) ((cell_cov (ev1.1 hz').1 yH).1 hy')
      rw [ldep_inj (congrArg (fun p : Fin H × Unit => p.1.1) this)]
    · rw [cl (by decide) hy'] at hy; exact (key2 hz' hz hy).elim
    · obtain rfl : x = x' := Fin.ext ((cl (by decide) hy).symm.trans (cl (by decide) hy')); exact (key02 hz' hz).elim
    · rw [cl (by decide) hy] at hy'; exact (key2 hz hz' hy').elim
    · rw [Fin.ext ((cl (by decide) hy).symm.trans (cl (by decide) hy'))]
  refine ⟨(Hue × Bool) × Option K, inferInstance, P₂, fun ω => bsc fun i => (ω (.inl i)).1, col, fun F => ?_, fun z k => ?_, h4, fun i ω ω' h => ?_, fun x k ω h => ?_, fun x k ω h => ?_, fun x k ω h => ?_, fun d k ω h => ?_, fun z z' k k' ω n n' hne h h' => ?_, fun d k hd => ?_, fun x k => ?_⟩
  · exact (h1 fun ω => F (bsc ω)).trans (g1 F)
  · refine Depends.sub (h3 z k) fun i hi => ?_
    rcases mem_union.1 hi with hi | hi
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
      split_ifs at hj
      exacts [absurd hj (not_mem_empty _), (mem_filter.1 hj).2]
    · rw [mem_singleton.1 hi]; exact mem_filter.2 ⟨mem_univ _, by simp only [tpos2]; omega, by simp only [tpos2]; omega⟩
  · have := h (.inl (.inl i)) (mem_filter.2 ⟨mem_univ _, rfl⟩)
    show (((ω (.inl (.inl i))).1.1.1 : ℕ) : ℝ) = (((ω' (.inl (.inl i))).1.1.1 : ℕ) : ℝ)
    rw [this]
  · exact (ev0.1 (h2 _ _ _ h)).1
  · exact ⟨(ev1.1 (h2 _ _ _ h)).1, fun y hy => cen (h2 _ _ _ h) hy⟩
  · exact ev2.1 (h2 _ _ _ h)
  · exact ev3.1 (h2 _ _ _ h)
  · exact Set.disjoint_left.2 fun y hy hy' => hne (hdis n n' (h2 _ _ _ h) (h2 _ _ _ h') hy hy')
  · refine Depends.sub (h3 (3, d) k) fun i hi => ?_
    rwa [if_pos ⟨rfl, hd⟩, image_empty, empty_union] at hi
  · refine Depends.sub (h3 (0, x) k) fun i hi => ?_
    rw [if_neg fun h => absurd (show (0 : Fin 4) = 3 from h.1) (by decide)] at hi
    rcases mem_union.1 hi with hi | hi
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi; exact mem_filter.2 ⟨(mem_filter.1 hj).2, fun d h => by simp at h⟩
    · rw [mem_singleton.1 hi]
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, by simp only [tpos2]; omega, by simp only [tpos2]; omega⟩, fun d h => absurd (show (0 : Fin 4) = 3 from congrArg Prod.fst (Sum.inr.inj h)) (by decide)⟩

end LargeTrees.LongChains
