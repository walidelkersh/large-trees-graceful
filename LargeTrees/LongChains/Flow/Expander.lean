import Mathlib
import Graceful.Expansion

/-!
# Expanding permutations

Some 24 permutations of `Fin v` send at least `|S|` pairs out of every set `S` with `2|S| ≤ v` (union bound over `S`
and over a set `E` of `|S|` pairs containing all exits). Binomials: Dumas's `choose_scaled`.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Permutations that map `A` into `S`. -/
noncomputable def into {v : ℕ} (S A : Finset (Fin v)) : Finset (Equiv.Perm (Fin v)) := univ.filter fun σ => ∀ x ∈ A, σ x ∈ S

theorem mem_into {v : ℕ} {S A : Finset (Fin v)} {σ : Equiv.Perm (Fin v)} : σ ∈ into S A ↔ ∀ x ∈ A, σ x ∈ S := by simp [into]

theorem into_step {v : ℕ} (S A : Finset (Fin v)) {x : Fin v} (hx : x ∉ A) :
    (v - A.card) * (into S (insert x A)).card = (into S A).card * (S.card - A.card) := by
  have h1 (y) (hy : y ∈ Aᶜ) : (into S (insert y A)).card = (into S (insert x A)).card := by
    have hy := mem_compl.1 hy
    have key {a b : Fin v} (ha : a ∉ A) (hb : b ∉ A) {σ : Equiv.Perm (Fin v)} (h : σ ∈ into S (insert a A)) : σ * Equiv.swap a b ∈ into S (insert b A) := by
      refine mem_into.2 fun z hz => ?_
      rcases mem_insert.1 hz with rfl | hz
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]; exact mem_into.1 h _ (mem_insert_self _ _)
      · have za : z ≠ a := fun h => ha (h ▸ hz)
        have zb : z ≠ b := fun h => hb (h ▸ hz)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne za zb]
        exact mem_into.1 h _ (mem_insert_of_mem hz)
    refine card_bij' (fun σ _ => σ * Equiv.swap y x) (fun σ _ => σ * Equiv.swap x y) (fun σ h => key hy hx h) (fun σ h => key hx hy h) ?_ ?_
    · intro σ _; dsimp only; rw [Equiv.swap_comm x y, mul_assoc, Equiv.swap_mul_self, mul_one]
    · intro σ _; dsimp only; rw [Equiv.swap_comm x y, mul_assoc, Equiv.swap_mul_self, mul_one]
  have h2 (σ) (hσ : σ ∈ into S A) : (Aᶜ.filter fun y => σ y ∈ S).card = S.card - A.card := by
    have h3 : (Aᶜ.filter fun y => σ y ∈ S) = S.map σ.symm.toEmbedding \ A := by
      ext y
      simp only [mem_filter, mem_compl, mem_sdiff, mem_map_equiv, Equiv.symm_symm]
      tauto
    rw [h3, card_sdiff fun y hy => mem_map_equiv.2 (by simpa using mem_into.1 hσ y hy), card_map]
  calc (v - A.card) * (into S (insert x A)).card = ∑ y ∈ Aᶜ, (into S (insert y A)).card := by
        rw [sum_congr rfl h1, sum_const, card_compl, Fintype.card_fin, smul_eq_mul]
    _ = ∑ y ∈ Aᶜ, ∑ σ ∈ into S A, if σ y ∈ S then 1 else 0 := sum_congr rfl fun y _ => by
        rw [← card_filter]
        congr 1
        ext σ
        rw [mem_filter, mem_into, mem_into, forall_mem_insert, and_comm]
    _ = ∑ σ ∈ into S A, (Aᶜ.filter fun y => σ y ∈ S).card := by
        rw [sum_comm]; exact sum_congr rfl fun σ _ => (card_filter _ _).symm
    _ = _ := by rw [sum_congr rfl h2, sum_const, smul_eq_mul]

theorem into_le {v : ℕ} (S A : Finset (Fin v)) : (into S A).card * v^A.card ≤ S.card^A.card * v.factorial := by
  have hS : S.card ≤ v := (card_le_univ S).trans_eq (Fintype.card_fin v)
  induction A using Finset.induction with
  | empty => simpa using (card_le_univ (into S ∅)).trans_eq (by rw [Fintype.card_perm, Fintype.card_fin])
  | insert x A hx ih =>
    have hA : A.card < v := by
      have := card_le_univ (insert x A)
      rw [card_insert_of_not_mem hx, Fintype.card_fin] at this; omega
    have h1 : (into S (insert x A)).card * v ≤ (into S A).card * S.card := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.sub_pos_of_lt hA)
      have h2 : (S.card - A.card) * v ≤ S.card * (v - A.card) := by
        rw [Nat.sub_mul, Nat.mul_sub]
        exact Nat.sub_le_sub_left (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hS) _
      calc (v - A.card) * ((into S (insert x A)).card * v) = (into S A).card * ((S.card - A.card) * v) := by
            rw [← mul_assoc, into_step S A hx, mul_assoc]
        _ ≤ (into S A).card * (S.card * (v - A.card)) := Nat.mul_le_mul_left _ h2
        _ = _ := by ring
    rw [card_insert_of_not_mem hx]
    calc (into S (insert x A)).card * v^(A.card+1) = (into S (insert x A)).card * v * v^A.card := by ring
      _ ≤ (into S A).card * S.card * v^A.card := Nat.mul_le_mul_right _ h1
      _ = (into S A).card * v^A.card * S.card := by ring
      _ ≤ S.card^A.card * v.factorial * S.card := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

abbrev Perms (v : ℕ) := Fin 24 → Equiv.Perm (Fin v)

/-- All pairs over `S` outside `E` stay in `S`. -/
noncomputable def stay {v : ℕ} (S : Finset (Fin v)) (E : Finset (Fin 24 × Fin v)) : Finset (Perms v) :=
  Fintype.piFinset fun i => into S (S.filter fun x => (i, x) ∉ E)

theorem stay_le {v : ℕ} {S : Finset (Fin v)} {E : Finset (Fin 24 × Fin v)} (hE : E ⊆ univ ×ˢ S) (hc : E.card = S.card) :
    (stay S E).card * v^(23 * S.card) ≤ S.card^(23 * S.card) * v.factorial^24 := by
  have h1 : ∑ i : Fin 24, (S.filter fun x => (i, x) ∉ E).card = 23 * S.card := by
    have h2 : ∑ i : Fin 24, (S.filter fun x => (i, x) ∉ E).card = ((univ ×ˢ S) \ E).card := by
      rw [sdiff_eq_filter, card_filter, sum_product]
      exact sum_congr rfl fun i _ => card_filter _ _
    rw [h2, card_sdiff hE, card_product, card_univ, Fintype.card_fin, hc]; omega
  rw [stay, Fintype.card_piFinset, ← h1, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine (prod_le_prod' fun i _ => into_le S _).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

noncomputable def badSet (v s : ℕ) : Finset (Perms v) :=
  ((univ : Finset (Fin v)).powersetCard s).biUnion fun S => ((univ ×ˢ S : Finset (Fin 24 × Fin v)).powersetCard s).biUnion fun E => stay S E

theorem badSet_nat (v s : ℕ) : (badSet v s).card * v^(23*s) ≤ v.choose s * ((24*s).choose s * (s^(23*s) * v.factorial^24)) := by
  have h1 (S) (hS : S ∈ (univ : Finset (Fin v)).powersetCard s) :
      (((univ ×ˢ S : Finset (Fin 24 × Fin v)).powersetCard s).biUnion fun E => stay S E).card * v^(23*s) ≤ (24*s).choose s * (s^(23*s) * v.factorial^24) := by
    have hS := (mem_powersetCard.1 hS).2
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    refine (sum_le_card_nsmul _ _ (s^(23*s) * v.factorial^24) fun E hE => ?_).trans_eq ?_
    · obtain ⟨h2, h3⟩ := mem_powersetCard.1 hE
      have := stay_le h2 (h3.trans hS.symm)
      rwa [hS] at this
    · rw [card_powersetCard, card_product, card_univ, Fintype.card_fin, hS, smul_eq_mul]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ _ h1).trans_eq ?_
  rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

theorem badSet_le {v s : ℕ} (hs : 1 ≤ s) (hv : 2*s ≤ v) : ((badSet v s).card : ℝ) ≤ (1/4 : ℝ)^s * (v.factorial : ℝ)^24 := by
  have v0 : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have h1 : ((badSet v s).card : ℝ) * (v:ℝ)^(23*s) ≤ v.choose s * ((24*s).choose s * ((s:ℝ)^(23*s) * (v.factorial : ℝ)^24)) := by exact_mod_cast badSet_nat v s
  have h2 := RandomTree.Reserve.choose_scaled (m:=v) (r:=v) (k:=s) (by omega) (by omega)
  have h3 : ((24*s).choose s : ℝ) ≤ 192^s := by
    have h := RandomTree.Reserve.choose_scaled (m:=24*s) (r:=12*s) (k:=s) (by omega) (by omega)
    rw [show (s:ℝ)/((12*s : ℕ) : ℝ) = 1/12 by push_cast; field_simp; ring] at h
    calc ((24*s).choose s : ℝ) = (24*s).choose s * (1/12)^s * 12^s := by rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 16^s * 12^s := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 192^s := by rw [← mul_pow]; norm_num
  have h4 : (s:ℝ)/v ≤ 1/2 := by
    rw [div_le_div_iff₀ v0 two_pos]; exact_mod_cast (show s*2 ≤ 1*v by omega)
  have h5 : (16:ℝ) * 192 * ((s:ℝ)/v)^22 ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 22) (by norm_num)).trans (by norm_num)
  calc ((badSet v s).card : ℝ) ≤ v.choose s * ((24*s).choose s * ((s:ℝ)^(23*s) * (v.factorial : ℝ)^24)) / (v:ℝ)^(23*s) := (le_div_iff₀ (by positivity)).2 h1
    _ = (v.choose s * ((s:ℝ)/v)^s) * (24*s).choose s * (((s:ℝ)/v)^22)^s * (v.factorial : ℝ)^24 := by
        rw [← pow_mul, show 23*s = s + 22*s by ring, pow_add, pow_add, div_pow, div_pow]
        field_simp; ring
    _ ≤ 16^s * 192^s * (((s:ℝ)/v)^22)^s * (v.factorial : ℝ)^24 := by gcongr
    _ = (16 * 192 * ((s:ℝ)/v)^22)^s * (v.factorial : ℝ)^24 := by rw [mul_pow, mul_pow]
    _ ≤ _ := by gcongr

/-- **EXPAND.** -/
theorem exists_expander (v : ℕ) : ∃ σ : Fin 24 → Equiv.Perm (Fin v), ∀ S : Finset (Fin v), 2 * S.card ≤ v →
    S.card ≤ (univ.filter fun p : Fin 24 × Fin v => p.2 ∈ S ∧ σ p.1 p.2 ∉ S).card := by
  obtain ⟨B, hB⟩ : ∃ B, B = (Ico 1 (v/2+1)).biUnion (badSet v) := ⟨_, rfl⟩
  have T0 : (0:ℝ) < (v.factorial : ℝ)^24 := by positivity
  have hc : (B.card : ℝ) < (v.factorial : ℝ)^24 := by
    have he : ∑ k ∈ Ico 1 (v/2+1), ((1:ℝ)/4)^k < 1 := by
      rw [sum_Ico_eq_sub _ (by omega)]
      simp only [sum_range_one, pow_zero]
      have hg := geom_sum_mul ((1:ℝ)/4) (v/2+1)
      linarith [show 0 ≤ ((1:ℝ)/4)^(v/2+1) by positivity]
    have h1 : (B.card : ℝ) ≤ ∑ s ∈ Ico 1 (v/2+1), ((badSet v s).card : ℝ) := by rw [hB]; exact_mod_cast card_biUnion_le
    refine h1.trans_lt (lt_of_le_of_lt (sum_le_sum fun s hs => ?_) ((sum_mul _ _ _).symm.trans_lt (mul_lt_of_lt_one_left T0 he)))
    have := mem_Ico.1 hs
    exact badSet_le this.1 (by omega)
  obtain ⟨σ, hσ⟩ : ∃ σ : Perms v, σ ∉ B := by
    refine Classical.byContradiction fun hn => ?_
    push_neg at hn
    have h1 := card_le_card (fun σ _ => hn σ : univ ⊆ B)
    rw [card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin] at h1
    exact absurd hc (not_lt.2 (by exact_mod_cast h1))
  refine ⟨σ, fun S hS => Classical.byContradiction fun hlt => hσ ?_⟩
  have hlt := not_le.1 hlt
  obtain ⟨E, h1, h2, h3⟩ := exists_subsuperset_card_eq (n:=S.card)
    (show (univ.filter fun p : Fin 24 × Fin v => p.2 ∈ S ∧ σ p.1 p.2 ∉ S) ⊆ univ ×ˢ S from fun p hp => mem_product.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩)
    hlt.le (by rw [card_product, card_univ, Fintype.card_fin]; omega)
  rw [hB]
  refine mem_biUnion.2 ⟨S.card, mem_Ico.2 ⟨by omega, by omega⟩, mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, rfl⟩,
    mem_biUnion.2 ⟨E, mem_powersetCard.2 ⟨h2, h3⟩, Fintype.mem_piFinset.2 fun i => mem_into.2 fun x hx => ?_⟩⟩⟩
  obtain ⟨h4, h5⟩ := mem_filter.1 hx
  exact Classical.byContradiction fun h6 => h5 (h1 (mem_filter.2 ⟨mem_univ _, h4, h6⟩))

end LargeTrees.LongChains
