import LargeTrees.Completion.Bounds
import LargeTrees.LongChains.Constants.UniformCounts
import LargeTrees.LongChains.Labelling.RepairLists

/-!
# Classes 3/4: lists from the pools for the greedy step

`Pl`, `Dl`: labels and lengths (up to the cut) of the pool `1`. **`pool_lists`**: polynomially many families of choices, each needing a bounded number of draws, all keep a positive share.
**`one_lists`**: one packet with labelled neighbours, for all values of the neighbours.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

/-- Labels of the pool `1`. -/
def Pl {H : ℕ} (g : Completion.Draw H → Hue) : Finset ℕ := (range H).filter fun x => ∃ h : x < H, g (false, ⟨x, h⟩) = 1
/-- Lengths of the pool `1`, up to the cut. -/
def Dl {H : ℕ} (cut : ℕ) (g : Completion.Draw H → Hue) : Finset ℕ := (range H).filter fun d => (0 < d ∧ 5*d ≤ 4*H ∧ d ≤ cut) ∧ ∃ h : d < H, g (true, ⟨d, h⟩) = 1

theorem an_fi {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} (h : a ∈ s ∧ p a) : a ∈ @Finset.filter α p d s := mem_filter.2 h

/-- **Lists from the pools.** -/
theorem pool_lists {a q η : ℝ} (ha : 0 < a) (hq : 0 < q) (hq1 : q ≤ 1) (R s : ℕ) (hη : 0 < η) : ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ {cut : ℕ} {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue}
    {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {al : Fin 4 × Fin H → K → ℝ}, Feasible H q → Pal cut q P base col al → ∀ {J : Type} [Fintype J] (S : J → Finset ℕ) (dr : J → ℕ → Finset (Completion.Draw H)),
    Fintype.card J ≤ R*H^s → (∀ j, a*H ≤ (S j).card ∧ (S j).card ≤ H) → (∀ j x, (dr j x).card ≤ R) → (∀ j i, ((S j).filter fun x => i ∈ dr j x).card ≤ R) → (∀ j, ∀ x ∈ S j, ∀ i ∈ dr j x, q/20^5 ≤ secondMass q i) →
    prob (product P) (fun ω => ∃ j, (((S j).filter fun x => ∀ i ∈ dr j x, base ω i = 1).card : ℝ) < (q/20^5)^R*a/2*H) ≤ η := by
  have p0 : 0 < q/20^5 := by positivity
  have p1 : q/20^5 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hq1.trans (by norm_num)
  generalize q/20^5 = p at p0 p1 ⊢
  obtain ⟨H₀, h0⟩ := lists_many (p₂ := p^R) ha (by positivity) R s hη
  refine ⟨H₀, fun H hH cut K A _ P base col al hF pal J _ S dr c1 c2 c3 c4 c5 => ?_⟩
  let β : J → ℕ → Finset (Tr2 H) := fun j x => (dr j x).biUnion fun i => univ.filter fun t : Tr2 H => tpos2 t = tpos2 (.inl (.inl i) : Tr2 H)
  have uni (i : Completion.Draw H) {t : Tr2 H} (h : t ∈ univ.filter fun t : Tr2 H => tpos2 t = tpos2 (.inl (.inl i) : Tr2 H)) : t = .inl (.inl i) := tpos2_inj (fi_an h).2
  have b1 (j x) : (β j x).card ≤ R := by
    refine (card_biUnion_le.trans (sum_le_card_nsmul _ _ 1 fun i _ => card_le_one.2 fun t ht t' ht' => (uni i ht).trans (uni i ht').symm)).trans ?_
    rw [smul_eq_mul, mul_one]; exact c3 j x
  have b2 (j) (t : Tr2 H) : ((S j).filter fun x => t ∈ β j x).card ≤ R := by
    by_cases h : ∃ i : Completion.Draw H, t = .inl (.inl i)
    · obtain ⟨i, rfl⟩ := h
      refine (card_le_card fun x hx => ?_).trans (c4 j i)
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      obtain ⟨i', h3, h4⟩ := bi_ex h2
      have := Sum.inl.inj (Sum.inl.inj (uni i' h4))
      exact mem_filter.2 ⟨h1, this ▸ h3⟩
    · rw [filter_eq_empty_iff.2 fun x _ h2 => ?_, card_empty]
      · exact Nat.zero_le _
      · obtain ⟨i', _, h4⟩ := bi_ex h2
        exact h ⟨i', uni i' h4⟩
  have d1 : ∀ j x, Depends (β j x) fun ω => ch (∀ i ∈ dr j x, base ω i = 1) := fun j x => (pool_ind hF pal (dr j x)).2
  have m1 : ∀ j, ∀ x ∈ S j, p^R ≤ mean (product P) fun ω => ch (∀ i ∈ dr j x, base ω i = 1) := fun j x hx => by
    rw [(pool_ind hF pal (dr j x)).1]
    calc p^R ≤ p^(dr j x).card := pow_le_pow_of_le_one p0.le p1 (c3 j x)
      _ = ∏ _i ∈ dr j x, p := by rw [prod_const]
      _ ≤ _ := prod_le_prod (fun _ _ => p0.le) fun i hi => c5 j x hx i hi
  clear_value β
  have h1 := h0 H hH P S (fun j x ω => ∀ i ∈ dr j x, base ω i = 1) β c1 c2 d1 b1
  have h2 := h1 (fun j t => (card_le_card fun x hx => an_fi (fi_an hx)).trans (b2 j t)) m1
  exact (pr_mono fun ω ⟨j, hj⟩ => ⟨j, lt_of_le_of_lt (Nat.cast_le.2 (card_le_card fun x hx => an_fi (fi_an hx))) hj⟩).trans h2
/-- Numbers with two equal distances. -/
theorem eq_dist_card (C : Finset ℤ) (M : Finset ℕ) : (M.filter fun x : ℕ => ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ (c - x).natAbs = (c' - x).natAbs).card ≤ C.card * C.card := by
  refine (card_le_card (t := (C ×ˢ C).image fun p => ((p.1 + p.2)/2).toNat) fun x hx => ?_).trans (card_image_le.trans (card_product _ _).le)
  obtain ⟨c, hc, c', hc', h1, h2⟩ := (mem_filter.1 hx).2
  exact mem_image.2 ⟨(c, c'), mem_product.2 ⟨hc, hc'⟩, by dsimp only; omega⟩

/-- Few numbers have a given distance to one of the values. -/
theorem dist_card (C : Finset ℤ) (M : Finset ℕ) (d : ℕ) : (M.filter fun x : ℕ => ∃ c ∈ C, (c - x).natAbs = d).card ≤ 2*C.card := by
  refine (card_le_card (t := C.image (fun c : ℤ => (c - d).toNat) ∪ C.image fun c : ℤ => (c + d).toNat) fun x hx => ?_).trans ((card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (two_mul _).ge))
  obtain ⟨c, hc, h1⟩ := (mem_filter.1 hx).2
  by_cases h : (x:ℤ) ≤ c
  · exact mem_union_left _ (mem_image.2 ⟨c, hc, by omega⟩)
  · exact mem_union_right _ (mem_image.2 ⟨c, hc, by omega⟩)

/-- **One packet**, for all values `C` of its neighbours. -/
theorem one_lists {q η : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (R : ℕ) (hR : 1 ≤ R) (hη : 0 < η) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ {cut N : ℕ} {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue}
    {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {al : Fin 4 × Fin H → K → ℝ}, Feasible H q → Pal cut q P base col al → 3*H ≤ 4*cut → 20*N ≤ H →
    prob (product P) (fun ω => ∃ C : Finset ℤ, C.card ≤ R ∧ (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) ∧
      (((range H).filter fun x => x ∈ Pl (base ω) ∧ (∀ c ∈ C, (c - x).natAbs ∈ Dl cut (base ω)) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card : ℝ) < c₁*H) ≤ η := by
  let R₁ := 2*R + 2 + 2^R
  obtain ⟨H₀, h0⟩ := pool_lists (a := 1/5) (q := q) (by norm_num) hq hq1 R₁ R hη
  refine ⟨(q/20^5)^R₁*(1/5)/2, by positivity, max H₀ (10*(R*R + 2*R + 10)), fun H hH cut N K A _ P base col al hF pal hcut hN => ?_⟩
  have hHR := le_of_max_le_right hH
  let v : (Fin R → Fin (H+2*N+1)) → Finset ℤ := fun f => univ.image fun i => ((f i : ℕ) : ℤ) - N
  have v1 (f) : (v f).card ≤ R := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  have v2 (f) : ∀ c ∈ v f, -(N:ℤ) ≤ c ∧ c ≤ H + N := fun c hc => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hc
    have := (f i).2; omega
  let S : (Fin R → Fin (H+2*N+1)) → Finset ℕ := fun f => ((Icc ((3*H+9)/10) (7*H/10)).filter fun x : ℕ => ¬ ∃ c ∈ v f, (c - x).natAbs = 0).filter fun x : ℕ => ¬ ∃ c ∈ v f, ∃ c' ∈ v f, c ≠ c' ∧ (c - x).natAbs = (c' - x).natAbs
  let dr : (Fin R → Fin (H+2*N+1)) → ℕ → Finset (Completion.Draw H) := fun f x => univ.filter fun i : Completion.Draw H => (i.1 = false ∧ i.2.1 = x) ∨ (i.1 = true ∧ ∃ c ∈ v f, (c - x).natAbs = i.2.1)
  have rng (f) {x : ℕ} (hx : x ∈ S f) : (3*H ≤ 10*x ∧ 10*x ≤ 7*H) ∧ ∀ c ∈ v f, 0 < (c - x).natAbs ∧ 5*(c - x).natAbs ≤ 4*H ∧ (c - x).natAbs ≤ cut ∧ (c - x).natAbs < H := by
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hx3, hx4⟩ := mem_filter.1 hx1
    rw [mem_Icc] at hx3
    refine ⟨by omega, fun c hc => ?_⟩
    have h1 := v2 f c hc
    have h2 : (c - x).natAbs ≠ 0 := fun h => hx4 ⟨c, hc, h⟩
    omega
  have h1 := h0 H (le_of_max_le_left hH) hF pal S dr ?_ (fun f => ⟨?_, ?_⟩) (fun f x => ?_) (fun f i => ?_) fun f x hx i hi => ?_
  · refine le_trans (pr_mono fun ω hb => ?_) h1
    obtain ⟨C, k1, k2, k3⟩ := hb
    -- a tuple that lists `C`
    obtain ⟨f, hf⟩ : ∃ f : Fin R → Fin (H+2*N+1), C ⊆ v f := by
      let e := C.equivFin.symm
      refine ⟨fun i => if h : i.1 < C.card then ⟨((e ⟨i.1, h⟩ : ℤ) + N).toNat, by have := k2 _ (e ⟨i.1, h⟩).2; omega⟩ else ⟨0, by omega⟩, fun c hc => ?_⟩
      have hi := (C.equivFin ⟨c, hc⟩).2
      refine mem_image.2 ⟨⟨(C.equivFin ⟨c, hc⟩).1, hi.trans_le k1⟩, mem_univ _, ?_⟩
      dsimp only
      rw [dif_pos hi]
      have h2 : (e ⟨(C.equivFin ⟨c, hc⟩).1, hi⟩ : ℤ) = c := by simp [e]
      have h3 := k2 c hc
      simp only [h2]; omega
    refine ⟨f, lt_of_le_of_lt (Nat.cast_le.2 (card_le_card fun x hx => ?_)) k3⟩
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨r1, r2⟩ := rng f hx1
    have hxH : x < H := by omega
    refine mem_filter.2 ⟨mem_range.2 hxH, mem_filter.2 ⟨mem_range.2 hxH, hxH, hx2 _ (mem_filter.2 ⟨mem_univ _, .inl ⟨rfl, rfl⟩⟩)⟩, fun c hc => ?_, fun c hc c' hc' e => ?_⟩
    · obtain ⟨r3, r4, r5, r6⟩ := r2 c (hf hc)
      exact mem_filter.2 ⟨mem_range.2 r6, ⟨r3, r4, r5⟩, r6, hx2 _ (mem_filter.2 ⟨mem_univ _, .inr ⟨rfl, c, hf hc, rfl⟩⟩)⟩
    · exact Classical.byContradiction fun hne => (mem_filter.1 hx1).2 ⟨c, hf hc, c', hf hc', hne, e⟩
  · -- number of families
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc (H+2*N+1)^R ≤ (2*H)^R := Nat.pow_le_pow_left (by omega) _
      _ = 2^R*H^R := mul_pow _ _ _
      _ ≤ R₁*H^R := Nat.mul_le_mul_right _ (by omega)
  · have h2 : (S f).card + 2*R + R*R + 1 ≥ (Icc ((3*H+9)/10) (7*H/10)).card := by
      have e1 := filter_card_add_filter_neg_card_eq_card (s := Icc ((3*H+9)/10) (7*H/10)) fun x : ℕ => ∃ c ∈ v f, (c - x).natAbs = 0
      have e2 := filter_card_add_filter_neg_card_eq_card (s := (Icc ((3*H+9)/10) (7*H/10)).filter fun x : ℕ => ¬ ∃ c ∈ v f, (c - x).natAbs = 0) fun x : ℕ => ∃ c ∈ v f, ∃ c' ∈ v f, c ≠ c' ∧ (c - x).natAbs = (c' - x).natAbs
      have e3 := (dist_card (v f) (Icc ((3*H+9)/10) (7*H/10)) 0).trans (Nat.mul_le_mul_left 2 (v1 f))
      have e4 := (eq_dist_card (v f) ((Icc ((3*H+9)/10) (7*H/10)).filter fun x : ℕ => ¬ ∃ c ∈ v f, (c - x).natAbs = 0)).trans (Nat.mul_le_mul (v1 f) (v1 f))
      show (filter _ (filter _ _)).card + 2*R + R*R + 1 ≥ _
      omega
    rw [Nat.card_Icc] at h2
    have h3 : H ≤ 5*(S f).card := by omega
    have h4 : (H:ℝ) ≤ 5*(S f).card := by exact_mod_cast h3
    linarith
  · refine (card_le_card (t := range H) fun x hx => mem_range.2 ?_).trans (card_range H).le
    have := (rng f hx).1; omega
  · -- number of draws
    refine (card_le_card_of_injOn (t := insert (false, x) ((v f).image fun c : ℤ => (true, (c - x).natAbs))) (fun i : Completion.Draw H => (i.1, i.2.1)) (fun i hi => ?_) fun i _ i' _ e => ?_).trans ((card_insert_le _ _).trans ((Nat.succ_le_succ (card_image_le.trans (v1 f))).trans (show R + 1 ≤ 2*R + 2 + 2^R from Nat.le_add_right_of_le (by omega))))
    · rcases (mem_filter.1 (mem_coe.1 hi)).2 with ⟨h1, h2⟩ | ⟨h1, c, hc, h2⟩
      · exact mem_coe.2 (mem_insert.2 (.inl (by dsimp only; rw [h1, h2])))
      · exact mem_coe.2 (mem_insert_of_mem (mem_image.2 ⟨c, hc, by dsimp only; rw [h1, h2]⟩))
    · exact Prod.ext (Prod.mk.inj e).1 (Fin.ext (Prod.mk.inj e).2)
  · -- every draw is used rarely
    refine (card_le_card (t := {i.2.1} ∪ (S f).filter fun x : ℕ => ∃ c ∈ v f, (c - x).natAbs = i.2.1) fun x hx => ?_).trans ((card_union_le _ _).trans ?_)
    · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      rcases (mem_filter.1 hx2).2 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact mem_union_left _ (mem_singleton.2 h2.symm)
      · exact mem_union_right _ (mem_filter.2 ⟨hx1, h2⟩)
    · have h1 := (dist_card (v f) (S f) i.2.1).trans (Nat.mul_le_mul_left 2 (v1 f))
      refine (Nat.add_le_add (card_singleton _).le (le_trans (le_of_eq (by congr)) h1)).trans (show 1 + 2*R ≤ 2*R + 2 + 2^R from Nat.le_add_right_of_le (by omega))
  · have hn : 20 ≤ H := by omega
    obtain ⟨i1, i2⟩ := i
    rcases (mem_filter.1 hi).2 with ⟨h1, h2⟩ | ⟨h1, c, hc, h2⟩
    · dsimp only at h1; subst h1; exact (pProb_bounds hn hq i2).1
    · dsimp only at h1 h2; subst h1
      have := (rng f hx).2 c hc
      rw [h2] at this
      exact (dProb_bounds hn hq (mem_filter.2 ⟨mem_univ _, this.1, this.2.1⟩)).1

end LargeTrees.LongChains
