import LargeTrees.ManyLeaves.AffineLabels
import LargeTrees.ManyLeaves.ColourCollisions

/-!
# Class 2, large sites: values of the site labels

**`Fam.exists_vals`**: small values `x i ≡ r i mod M` of the variables for which all labels of the family (sites, sites below sites,
steps of walks) are nonzero, different up to sign, and different from finitely many given numbers.
-/

open Finset

namespace LargeTrees.ManyLeaves

variable {V : Type*} [DecidableEq V] {N S K Tg : Finset V} {z : V} {p o₁ o₂ : V → V} {κ : V → ℕ} {x₀ : V} {vec : V → V → ℤ} {γ : V → ℤ}
    {c : V → ℕ → ℤ} {kd : V → ℕ → ℕ} {Kn : V → ℕ} {D : ℤ} {w : V → ℤ}

/-- The variables. -/
def vars (N S : Finset V) (x₀ : V) : Finset V := insert x₀ (N ∪ S)

/-- Value of an affine label. -/
def fval (N S : Finset V) (vec : V → V → ℤ) (p o₁ o₂ : V → V) (x₀ : V) (γ : V → ℤ) (c : V → ℕ → ℤ) (kd : V → ℕ → ℕ) (x : V → ℤ)
    (j : LIdx V) : ℤ := ∑ i ∈ vars N S x₀, fv vec p o₁ o₂ x₀ kd j i * x i + fc p γ c j

namespace Fam

variable (H : Fam N S K Tg z p o₁ o₂ κ x₀ vec γ c kd Kn D w)
include H

theorem vec_supp {m : V} (hm : m ∈ N ∪ S ∪ K ∪ Tg) {i : V} (hi : i ∉ vars N S x₀) : vec m i = 0 := by
  unfold vars at hi
  rw [mem_insert, mem_union, not_or, not_or] at hi
  rcases cls4 hm with h | h | h | h
  · rw [H.vN m h, Pi.single_eq_of_ne fun e => hi.2.1 (by rw [e]; exact h)]
  · exact H.vS m h i hi.2.2
  · rw [H.vK m h, Pi.single_eq_of_ne hi.1]
  · rw [H.vT m h]; rfl

theorem off_mem {m : V} (hm : m ∈ N ∪ S ∪ K ∪ Tg) : o₁ m ∈ N ∪ S ∪ K ∧ o₂ m ∈ N ∪ S ∪ K := by
  rcases cls4 hm with h | h | h | h
  · rw [(H.oN m (mem_union_left _ h)).1, (H.oN m (mem_union_left _ h)).2]; simp [h]
  · rw [(H.oN m (mem_union_right _ h)).1, (H.oN m (mem_union_right _ h)).2]; simp [h]
  · rw [(H.oK m h).2]; have := (H.oK m h).1; simp [this]
  · have := H.oT m h; simp [this.1, this.2.1]

theorem fv_supp {j : LIdx V} (hj : j ∈ fam (N ∪ S ∪ K) (N ∪ S ∪ K ∪ Tg) z p Kn) {i : V} (hi : i ∉ vars N S x₀) :
    fv vec p o₁ o₂ x₀ kd j i = 0 := by
  have hs := fun {m} (hm : m ∈ N ∪ S ∪ K ∪ Tg) => H.vec_supp hm hi
  have hl := fun {m} (hm : m ∈ N ∪ S ∪ K) => hs (mem_union_left Tg hm)
  rcases mem_fam hj with ⟨m, hm, rfl⟩ | ⟨m, hm, hp, rfl⟩ | ⟨m, hm, hp, hpz, k, hk, rfl⟩
  · exact hs hm
  · simp only [fv, Pi.sub_apply]; rw [hs hm, hl hp, sub_zero]
  · obtain ⟨h1, h2⟩ := H.off_mem hm
    have h3 : vec x₀ i = 0 := hl (by simp [H.x0])
    simp only [fv, cv, Pi.add_apply]
    split_ifs <;> simp [hs hm, hl h1, hl h2, h3]

/-- Constant labels: the tag and the first step of its walk. -/
theorem fv_zero {j : LIdx V} (hj : j ∈ fam (N ∪ S ∪ K) (N ∪ S ∪ K ∪ Tg) z p Kn) (h : fv vec p o₁ o₂ x₀ kd j = 0) :
    ∃ m ∈ Tg, j = .inl m ∨ (p m ∉ N ∪ S ∪ K ∧ p m ≠ z ∧ j = .inr (.inr ⟨m, 0⟩)) := by
  have key : ∀ {m q}, m ∈ N ∪ S ∪ K ∪ Tg → q ≤ 3 → cv vec o₁ o₂ x₀ m q = 0 → m ∈ Tg ∧ q = 0 := fun {m q} hm hq e => by
    have h0 := congrArg (tr N S x₀ w) e
    rw [tr_zero] at h0
    rcases H.tr_cv hm hq with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] at h0 <;>
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0 <;> obtain ⟨h1, h2, h3⟩ := h0
    · exfalso; split_ifs at h1 <;> omega
    · exfalso; have := H.r0 m h; split_ifs at h3 <;> omega
    · exfalso; split_ifs at h2 <;> omega
    · exact ⟨h, by split_ifs at h1 h2 <;> omega⟩
  rcases mem_fam hj with ⟨m, hm, rfl⟩ | ⟨m, hm, hp, rfl⟩ | ⟨m, hm, hp, hpz, k, hk, rfl⟩
  · rw [fv_inl] at h
    exact ⟨m, (key hm (by norm_num) h).1, Or.inl rfl⟩
  · exfalso
    simp only [fv] at h
    have h0 := H.tr_diff hm hp
    rw [h, tr_zero] at h0
    simp only [Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or] at h0
    have := H.injNS (mem_union_left _ h0.1) (mem_union_left _ h0.2) (sub_eq_zero.1 h)
    exact H.ne_par hm hp this
  · simp only [fv] at h
    obtain ⟨h1, h2⟩ := key hm (H.k3 m k) h
    rw [H.k0 _ _ h2]
    exact ⟨m, h1, Or.inr ⟨hp, hpz, rfl⟩⟩

theorem exists_vals (r : V → ℤ) {M : ℤ} (hM : 0 < M) (E : Finset ℤ) (hE : ∀ m ∈ Tg, ∀ e ∈ E, |γ m| ≠ |e| ∧
      (p m ∉ N ∪ S ∪ K → p m ≠ z → |c m 0 + γ m| ≠ |e|)) :
    ∃ x : V → ℤ, (∀ i ∈ vars N S x₀, ∃ k : ℕ, k ≤ 2 * ((fam (N ∪ S ∪ K) (N ∪ S ∪ K ∪ Tg) z p Kn).card + E.card) ^ 2 ∧
        x i = r i + M * k) ∧
      ∀ j ∈ fam (N ∪ S ∪ K) (N ∪ S ∪ K ∪ Tg) z p Kn, fval N S vec p o₁ o₂ x₀ γ c kd x j ≠ 0 ∧
        (∀ j' ∈ fam (N ∪ S ∪ K) (N ∪ S ∪ K ∪ Tg) z p Kn,
          |fval N S vec p o₁ o₂ x₀ γ c kd x j| = |fval N S vec p o₁ o₂ x₀ γ c kd x j'| → j = j') ∧
        ∀ e ∈ E, |fval N S vec p o₁ o₂ x₀ γ c kd x j| ≠ |e| := by
  classical
  obtain ⟨F, hF⟩ : ∃ F, F = fam (N ∪ S ∪ K) (N ∪ S ∪ K ∪ Tg) z p Kn := ⟨_, rfl⟩
  have fs := fun {j} (hj : j ∈ F) {i} => H.fv_supp (j := j) (i := i) (hF ▸ hj)
  obtain ⟨x, x1, x2⟩ := general_labels (vars N S x₀) (F.disjSum E) (Sum.elim (fv vec p o₁ o₂ x₀ kd) fun _ => 0)
    (Sum.elim (fc p γ c) id) r hM
  rw [card_disjSum] at x1
  have vl : ∀ j, ∑ i ∈ vars N S x₀, Sum.elim (fv vec p o₁ o₂ x₀ kd) (fun _ => 0) (Sum.inl j : LIdx V ⊕ ℤ) i * x i +
      Sum.elim (fc p γ c) id (Sum.inl j : LIdx V ⊕ ℤ) = fval N S vec p o₁ o₂ x₀ γ c kd x j := fun _ => rfl
  have vr : ∀ e : ℤ, ∑ i ∈ vars N S x₀, Sum.elim (fv vec p o₁ o₂ x₀ kd) (fun _ => 0) (Sum.inr e : LIdx V ⊕ ℤ) i * x i +
      Sum.elim (fc p γ c) id (Sum.inr e : LIdx V ⊕ ℤ) = e := fun _ => by simp
  have ex : ∀ {f g : V → ℤ}, (∀ i, i ∉ vars N S x₀ → f i = g i) → f ≠ g → ∃ i ∈ vars N S x₀, f i ≠ g i := fun {f g} h hne => by
    by_contra h'
    push_neg at h'
    exact hne (funext fun i => if hi : i ∈ vars N S x₀ then h' i hi else h i hi)
  -- equal values
  have eq1 : ∀ j ∈ F, ∀ j' ∈ F, fval N S vec p o₁ o₂ x₀ γ c kd x j = fval N S vec p o₁ o₂ x₀ γ c kd x j' → j = j' := fun j hj j' hj' e => by
    by_cases h : fv vec p o₁ o₂ x₀ kd j = fv vec p o₁ o₂ x₀ kd j'
    · refine H.forms_eq (hF ▸ hj) (hF ▸ hj') h ?_
      simp only [fval, h] at e; linarith
    · have := (x2 _ (inl_mem_disjSum.2 hj) _ (inl_mem_disjSum.2 hj')).1 (ex (fun i hi => by simp only [Sum.elim_inl]; rw [fs hj hi, fs hj' hi]) h)
      rw [vl, vl] at this; exact absurd e this
  have eq2 : ∀ j ∈ F, ∀ j' ∈ F, fval N S vec p o₁ o₂ x₀ γ c kd x j = -fval N S vec p o₁ o₂ x₀ γ c kd x j' → False := fun j hj j' hj' e => by
    by_cases h : fv vec p o₁ o₂ x₀ kd j = -fv vec p o₁ o₂ x₀ kd j'
    · refine H.forms_neg (hF ▸ hj) (hF ▸ hj') h ?_
      simp only [fval, h, Pi.neg_apply, neg_mul, sum_neg_distrib] at e; linarith
    · have := (x2 _ (inl_mem_disjSum.2 hj) _ (inl_mem_disjSum.2 hj')).2 (ex (g := fun i => -fv vec p o₁ o₂ x₀ kd j' i)
        (fun i hi => by simp only [Sum.elim_inl]; rw [fs hj hi, fs hj' hi, neg_zero]) h)
      rw [vl, vl] at this; exact this e
  rw [← hF]
  refine ⟨x, x1, fun j hj => ⟨fun e => eq2 j hj j hj (by rw [e, neg_zero]), fun j' hj' e => ?_, fun e he h => ?_⟩⟩
  · rcases abs_eq_abs.1 e with e | e
    · exact eq1 j hj j' hj' e
    · exact (eq2 j hj j' hj' e).elim
  · by_cases h0 : fv vec p o₁ o₂ x₀ kd j = 0
    · have h1 : fval N S vec p o₁ o₂ x₀ γ c kd x j = fc p γ c j := by simp [fval, h0]
      rw [h1] at h
      obtain ⟨m, hm, rfl | ⟨h2, h3, rfl⟩⟩ := H.fv_zero (hF ▸ hj) h0
      · exact (hE m hm e he).1 h
      · exact (hE m hm e he).2 h2 h3 h
    · have h2 := x2 _ (inl_mem_disjSum.2 hj) _ (inr_mem_disjSum.2 he)
      rw [vl, vr] at h2
      rcases abs_eq_abs.1 h with h | h
      · exact h2.1 (ex (g := fun _ => 0) (fun i hi => fs hj hi) h0) h
      · exact h2.2 (ex (g := fun _ => -0) (fun i hi => by simp only [Sum.elim_inl]; rw [fs hj hi, neg_zero]) (by rw [neg_zero]; exact h0)) h

end Fam

end LargeTrees.ManyLeaves
