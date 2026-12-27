import Mathlib
import Graceful.Greedy
import LargeTrees.Rows.Charge

/-!
# Greedy extension with small charges

`greedy_steer`: Dumas's greedy extension, with the parity of every new label prescribed, and with choices such that each of many weighted
counts of the new labels and new lengths stays near its average.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Colour LargeTrees.Rows Function
open scoped Classical

/-- Uniform law on a nonempty set. -/
def unifOn {α : Type} [Fintype α] (Q : Finset α) (h : Q.Nonempty) : Law α where
  mass a := if a ∈ Q then (Q.card : ℝ)⁻¹ else 0
  pos a := by split <;> positivity
  total := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast (card_pos.2 h).ne'

theorem unifOn_mem {α : Type} [Fintype α] {Q : Finset α} {h : Q.Nonempty} {a : α} (ha : (unifOn Q h).mass a ≠ 0) : a ∈ Q :=
  Classical.byContradiction fun h1 => ha (if_neg h1)

/-- Averages over a large set are small. -/
theorem unifOn_mean {α : Type} [Fintype α] {Q : Finset α} {h : Q.Nonempty} {F : α → ℝ} (hF : ∀ a, 0 ≤ F a) {c Ω : ℝ} (hc : 0 < c)
    (hQ : c ≤ Q.card) (hΩ : ∑ a, F a ≤ Ω) : mean (unifOn Q h) F ≤ Ω/c := by
  have h1 : mean (unifOn Q h) F = (Q.card : ℝ)⁻¹ * ∑ a ∈ Q, F a := by
    show ∑ a, (if a ∈ Q then (Q.card : ℝ)⁻¹ else 0) * F a = _
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
  have h2 : ∑ a ∈ Q, F a ≤ Ω := (sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun a _ _ => hF a).trans hΩ
  have h3 : 0 ≤ ∑ a ∈ Q, F a := sum_nonneg fun a _ => hF a
  rw [h1, div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ hc hQ) h2 h3 (by positivity)

variable {N K : ℕ} {H : SimpleGraph (Fin N)} {A B W P : Finset (Fin N)} {D : Finset ℕ} {f k : Fin N → Fin N} {v : Fin N}

/-- An order in which every vertex has few earlier neighbours. -/
theorem order_seq (hw : A ⊆ W) (ho : Orderable H A W K) : ∃ B : ℕ → Finset (Fin N), B 0 = A ∧ B (W \ A).card = W ∧
    ∀ i < (W \ A).card, ∃ v ∈ W, v ∉ B i ∧ v ∉ A ∧ B (i+1) = insert v (B i) ∧ A ⊆ B i ∧ B i ⊆ W ∧ (previous H (B i) v).card ≤ K := by
  suffices ∀ C : Finset (Fin N), C ⊆ W → A ⊆ C → ∃ B : ℕ → Finset (Fin N), B 0 = A ∧ B (C \ A).card = C ∧
      ∀ i < (C \ A).card, ∃ v ∈ W, v ∉ B i ∧ v ∉ A ∧ B (i+1) = insert v (B i) ∧ A ⊆ B i ∧ B i ⊆ W ∧ (previous H (B i) v).card ≤ K from
    this W Subset.rfl hw
  intro C
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    intro hC hA
    by_cases h : C = A
    · subst h
      exact ⟨fun _ => C, rfl, rfl, fun i hi => absurd hi (by simp)⟩
    obtain ⟨u, hu, hu'⟩ := not_subset.1 (show ¬ C ⊆ A from fun hh => h (Subset.antisymm hh hA))
    obtain ⟨v, hv, hk⟩ := ho C hC hA ⟨u, mem_sdiff.2 ⟨hu, hu'⟩⟩
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    have hA' : A ⊆ C.erase v := fun i hi => mem_erase.2 ⟨fun h' => hv2 (h' ▸ hi), hA hi⟩
    obtain ⟨B, h0, h1, h2⟩ := ih _ (erase_ssubset hv1) ((erase_subset v C).trans hC) hA'
    have hc : (C \ A).card = (C.erase v \ A).card + 1 := by
      rw [erase_sdiff_comm, card_erase_of_mem hv]
      have := card_pos.2 ⟨v, hv⟩
      omega
    let T := (C.erase v \ A).card
    refine ⟨fun i => if i ≤ T then B i else C, ?_, ?_, fun i hi => ?_⟩
    · show (if 0 ≤ T then B 0 else C) = A
      rw [if_pos (Nat.zero_le _), h0]
    · show (if (C \ A).card ≤ T then _ else C) = C
      rw [if_neg (by omega)]
    · show ∃ v ∈ W, v ∉ (if i ≤ T then B i else C) ∧ v ∉ A ∧ (if i+1 ≤ T then B (i+1) else C) = insert v (if i ≤ T then B i else C) ∧
        A ⊆ (if i ≤ T then B i else C) ∧ (if i ≤ T then B i else C) ⊆ W ∧ (previous H (if i ≤ T then B i else C) v).card ≤ K
      have hiT : i ≤ T := by omega
      rw [if_pos hiT]
      by_cases hi' : i + 1 ≤ T
      · rw [if_pos hi']; exact h2 i hi'
      · have e : i = T := by omega
        rw [if_neg hi', e, h1]
        exact ⟨v, hC hv1, not_mem_erase v C, hv2, (insert_erase hv1).symm, hA', (erase_subset v C).trans hC, hk⟩

/-- Every candidate outside a small set extends the labelling. -/
theorem fresh_all (hk : Extension H A B f k P D) (hv : v ∉ B) (hb : insert v B ⊆ W) (hc : (previous H B v).card ≤ K)
    (hp : Disjoint P (A.image f)) (hd : Disjoint D (lengths H A f)) : ∃ U : Finset (Fin N), U.card ≤ expense H A W K ∧
      ((previous H B v).image k).card ≤ K ∧
      ∀ x ∈ candidates P D ((previous H B v).image k), x ∉ U → Extension H A (insert v B) f (update k v x) P D := by
  have hs := (subset_insert v B).trans hb
  let C := (previous H B v).image k
  have hC : C.card ≤ K := card_image_le.trans hc
  let M := (internal H B \ internal H A).image (partialLength k)
  refine ⟨(B \ A).image k ∪ blocked C M, ?_, hC, fun x hx hn => ?_⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans
      (card_le_card (sdiff_subset_sdiff hs Subset.rfl))) ((blocked_count _ _).trans ?_))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hC) (card_image_le.trans
      (card_le_card (sdiff_subset_sdiff (internal_mono H hs) Subset.rfl)))
  obtain ⟨ha, hb', hinj⟩ := mem_filter.1 hx
  have h1 : x ∉ B.image k := by
    intro hh
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hh
    by_cases hm : i ∈ A
    · exact disjoint_left.1 hp ha (mem_image.2 ⟨i, hm, (hk.agree hm).symm⟩)
    · exact hn (mem_union_left _ (mem_image_of_mem _ (mem_sdiff.2 ⟨hi, hm⟩)))
  have h2 : ∀ i ∈ previous H B v, distLabel x (k i) ∉ lengths H B k := by
    intro i hi' hh
    have hi := mem_image_of_mem k hi'
    obtain ⟨e, he, he'⟩ := mem_image.1 hh
    by_cases hm : e ∈ internal H A
    · exact disjoint_left.1 hd (hb' _ hi) (mem_image.2 ⟨e, hm, (same_length H hk.agree hm).symm.trans he'⟩)
    · exact hn (mem_union_right _ (mem_biUnion.2 ⟨_, hi, mem_biUnion.2
        ⟨_, mem_image_of_mem _ (mem_sdiff.2 ⟨he, hm⟩), mem_filter.2 ⟨mem_univ _, he'.symm⟩⟩⟩))
  exact hk.chain (hk.ok.step hv h1 hx h2)

/-- Weight of the new labels and the new lengths. -/
def charge (H : SimpleGraph (Fin N)) (A : Finset (Fin N)) (ω : Fin N → ℝ) (ω' : ℕ → ℝ) (B : Finset (Fin N)) (g : Fin N → Fin N) : ℝ :=
  ∑ v ∈ B \ A, ω (g v) + ∑ e ∈ internal H B \ internal H A, ω' (partialLength g e)

theorem internal_insert : internal H (insert v B) = internal H B ∪ (previous H B v).image fun i => s(v, i) := by
  ext e
  constructor
  · intro he
    rcases old_or_new he with h | ⟨i, hi, rfl⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image_of_mem _ hi)
  · intro he
    rcases mem_union.1 he with h | h
    · exact internal_mono H (subset_insert v B) h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      obtain ⟨h1, h2⟩ := mem_inter.1 hi
      exact mem_inter.2 ⟨mem_edgeFinset.2 ((H.mem_neighborFinset _ _).1 h2), mk_mem_sym2_iff.2 ⟨mem_insert_self _ _, mem_insert_of_mem h1⟩⟩

/-- Charge of one more vertex. -/
theorem charge_step {ω : Fin N → ℝ} {ω' : ℕ → ℝ} {x : Fin N} (hv : v ∉ B) (hvA : v ∉ A) :
    charge H A ω ω' (insert v B) (update k v x) = charge H A ω ω' B k + (ω x + ∑ i ∈ previous H B v, ω' (distLabel x (k i))) := by
  have hne {i} (hi : i ∈ B) : i ≠ v := fun h => hv (h ▸ hi)
  have hk : Set.EqOn (update k v x) k ↑B := fun i hi => update_of_ne (hne hi) _ _
  have h1 : insert v B \ A = insert v (B \ A) := insert_sdiff_of_not_mem _ hvA
  have h2 : internal H (insert v B) \ internal H A = (internal H B \ internal H A) ∪ (previous H B v).image fun i => s(v, i) := by
    rw [internal_insert, union_sdiff_distrib]
    congr 1
    refine sdiff_eq_self_of_disjoint (disjoint_left.2 fun e he h => ?_)
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    exact hvA (mk_mem_sym2_iff.1 (mem_inter.1 h).2).1
  have h3 : Disjoint (internal H B \ internal H A) ((previous H B v).image fun i => s(v, i)) := by
    refine disjoint_left.2 fun e he h => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    exact hv (mk_mem_sym2_iff.1 (mem_inter.1 (mem_sdiff.1 he).1).2).1
  have h4 : ∑ e ∈ internal H B \ internal H A, ω' (partialLength (update k v x) e) = ∑ e ∈ internal H B \ internal H A, ω' (partialLength k e) :=
    sum_congr rfl fun e he => by rw [same_length H hk (mem_coe.2 (mem_sdiff.1 he).1)]
  have h5 : ∑ w ∈ B \ A, ω (update k v x w) = ∑ w ∈ B \ A, ω (k w) :=
    sum_congr rfl fun w hw => by rw [hk (mem_coe.2 (mem_sdiff.1 hw).1)]
  have h6 : ∑ e ∈ (previous H B v).image (fun i => s(v, i)), ω' (partialLength (update k v x) e) = ∑ i ∈ previous H B v, ω' (distLabel x (k i)) := by
    rw [sum_image fun i _ j _ h => Sym2.congr_right.1 h]
    refine sum_congr rfl fun i hi => ?_
    show ω' (distLabel (update k v x v) (update k v x i)) = _
    rw [update_self, hk (mem_coe.2 (mem_inter.1 hi).1)]
  unfold charge
  rw [h1, sum_insert fun h => hv (mem_sdiff.1 h).1, update_self, h2, sum_union h3, h4, h5, h6]
  ring

/-- **Greedy extension with small charges.** -/
theorem greedy_steer (hf : Valid H A f) (hw : A ⊆ W) (ho : Orderable H A W K) (hp : Disjoint P (A.image f)) (hd : Disjoint D (lengths H A f))
    {π : Fin N → ℕ} (hπ : ∀ v, π v < 2) {c : ℝ} (hc : 0 < c)
    (he : ∀ b, b < 2 → ∀ C : Finset (Fin N), C.card ≤ K → (expense H A W K : ℝ) + c ≤ (candidates (P.filter fun x => x.val % 2 = b) D C).card)
    {X : Type} [Fintype X] {ω : X → Fin N → ℝ} {ω' : X → ℕ → ℝ} (h0 : ∀ x y, 0 ≤ ω x y) (h0' : ∀ x d, 0 ≤ ω' x d) {β Ω : ℝ} (hβ : 0 < β)
    (h1 : ∀ x y, ω x y ≤ β) (h1' : ∀ x d, ω' x d ≤ β) (h2 : ∀ x, ∑ y, ω x y ≤ Ω) (h2' : ∀ x (z : Fin N), ∑ y, ω' x (distLabel y z) ≤ Ω) :
    ∃ g, Extension H A W f g P D ∧ (∀ v ∈ W \ A, (g v).val % 2 = π v) ∧
      ∀ x, charge H A (ω x) (ω' x) W g ≤ (K+1)*β * Real.log (Fintype.card X) + 2 * ((W \ A).card * ((K+1)*Ω/c)) := by
  obtain ⟨B, hB0, hB1, hB⟩ := order_seq hw ho
  let inv : ℕ → (Fin N → Fin N) → Prop := fun i g => Extension H A (B i) f g P D ∧ ∀ v ∈ B i \ A, (g v).val % 2 = π v
  -- the state is the labelling together with the step
  let St := ℕ × (Fin N → Fin N)
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have key := steer (X:=X) (St:=St) (β:=(K+1)*β) (by positivity) (fun _ _ => (K+1)*Ω/c) (fun (s : St) (x : X) => charge H A (ω x) (ω' x) (B s.1) s.2)
    (fun i (s : St) => s.1 = i ∧ inv i s.2) (s₀:=(0, f)) ⟨rfl, ?_, ?_⟩ (fun x => ?_) (T:=(W \ A).card) (fun i hi s hs _ => ?_)
  · obtain ⟨⟨i, g⟩, ⟨h3, h4, h5⟩, h6⟩ := key
    dsimp only at h3
    subst h3
    dsimp only at h4 h5 h6
    rw [hB1] at h4 h5 h6
    refine ⟨g, h4, h5, fun x => (h6 x).trans (le_of_eq ?_)⟩
    rw [sum_const, card_range, nsmul_eq_mul]
  · show Extension H A (B 0) f f P D
    rw [hB0]
    exact ⟨Subset.rfl, hf, fun _ _ => rfl, fun _ hi hn => (hn hi).elim, fun _ hi hn => (hn hi).elim⟩
  · show ∀ v ∈ B 0 \ A, (f v).val % 2 = π v
    rw [hB0, sdiff_self]
    exact fun v hv => absurd hv (not_mem_empty v)
  · show charge H A (ω x) (ω' x) (B 0) f = 0
    simp [charge, hB0]
  · obtain ⟨j, g⟩ := s
    obtain ⟨h3, h4, h5⟩ := hs
    dsimp only at h3 h4 h5
    subst h3
    obtain ⟨v, hvW, hvB, hvA, hB', hAB, hBW, hk⟩ := hB j hi
    obtain ⟨U, hU, hC, hx⟩ := fresh_all h4 hvB (insert_subset hvW hBW) hk hp hd
    set C := (previous H (B j) v).image g with hCd
    let Q := candidates (P.filter fun x => x.val % 2 = π v) D C \ U
    have hQ : c ≤ (Q.card : ℝ) := by
      have a1 := he (π v) (hπ v) C hC
      have a2 : (candidates (P.filter fun x => x.val % 2 = π v) D C).card ≤ Q.card + U.card := by
        have := le_card_sdiff U (candidates (P.filter fun x => x.val % 2 = π v) D C)
        show _ ≤ (candidates (P.filter fun x => x.val % 2 = π v) D C \ U).card + U.card
        omega
      have a3 : ((candidates (P.filter fun x => x.val % 2 = π v) D C).card : ℝ) ≤ Q.card + U.card := by exact_mod_cast a2
      have a4 : (U.card : ℝ) ≤ expense H A W K := by exact_mod_cast hU
      linarith only [a1, a3, a4]
    have hQ0 : Q.Nonempty := card_pos.1 (by exact_mod_cast hc.trans_le hQ)
    have hstep (a : Fin N) (x : X) : charge H A (ω x) (ω' x) (B (j+1)) (update g v a) - charge H A (ω x) (ω' x) (B j) g =
        ω x a + ∑ i ∈ previous H (B j) v, ω' x (distLabel a (g i)) := by
      rw [hB', charge_step hvB hvA]; ring
    refine ⟨Fin N, inferInstance, unifOn Q hQ0, fun a => (j+1, update g v a), fun a ha => ⟨⟨rfl, ?_, ?_⟩, fun x => ?_⟩, fun x => ?_⟩
    · obtain ⟨b1, b2⟩ := mem_sdiff.1 (unifOn_mem ha)
      obtain ⟨b3, b4⟩ := mem_filter.1 b1
      show Extension H A (B (j+1)) f (update g v a) P D
      rw [hB']
      exact hx a (mem_filter.2 ⟨(mem_filter.1 b3).1, b4⟩) b2
    · obtain ⟨b1, b2⟩ := mem_sdiff.1 (unifOn_mem ha)
      show ∀ w ∈ B (j+1) \ A, (update g v a w).val % 2 = π w
      rw [hB']
      intro w hw'
      obtain ⟨b5, b6⟩ := mem_sdiff.1 hw'
      by_cases hwv : w = v
      · subst hwv
        rw [update_self]
        exact (mem_filter.1 (mem_filter.1 b1).1).2
      · rw [update_of_ne hwv]
        exact h5 w (mem_sdiff.2 ⟨(mem_insert.1 b5).resolve_left hwv, b6⟩)
    · have b1 := hstep a x
      have b2 : 0 ≤ ∑ i ∈ previous H (B j) v, ω' x (distLabel a (g i)) := sum_nonneg fun i _ => h0' _ _
      have b3 : ∑ i ∈ previous H (B j) v, ω' x (distLabel a (g i)) ≤ K * β := by
        refine (sum_le_card_nsmul _ _ β fun i _ => h1' _ _).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hβ.le
      have b4 := h0 x a
      have b5 := h1 x a
      show charge H A (ω x) (ω' x) (B j) g ≤ charge H A (ω x) (ω' x) (B (j+1)) (update g v a) ∧
        charge H A (ω x) (ω' x) (B (j+1)) (update g v a) ≤ charge H A (ω x) (ω' x) (B j) g + (K+1)*β
      constructor <;> nlinarith only [b1, b2, b3, b4, b5]
    · show mean (unifOn Q hQ0) (fun a => charge H A (ω x) (ω' x) (B (j+1)) (update g v a) - charge H A (ω x) (ω' x) (B j) g) ≤ (K+1)*Ω/c
      simp only [hstep]
      refine unifOn_mean (fun a => add_nonneg (h0 _ _) (sum_nonneg fun i _ => h0' _ _)) hc hQ ?_
      rw [sum_add_distrib, sum_comm]
      have b1 : ∑ i ∈ previous H (B j) v, ∑ a, ω' x (distLabel a (g i)) ≤ K * Ω := by
        refine (sum_le_card_nsmul _ _ Ω fun i _ => h2' _ _).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ((sum_nonneg fun y _ => h0 x y).trans (h2 x))
      linarith only [b1, h2 x]

end LargeTrees.Place
