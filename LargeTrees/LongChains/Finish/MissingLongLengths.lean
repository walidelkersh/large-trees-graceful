import LargeTrees.LongChains.Labelling.RowsAndRepairs

/-!
# Classes 3/4: number of missing long lengths

**`miss_abs`**: few deficits between `lo` and `hi` are missing, if the families have almost the full load there and pay it in every window. `none`: main rows, windows of `sb`; `some j`: rows of the scale `2^j U`, windows of `s j`. **`rows_used`**: the rows placed by `rows_state` pay in this sense.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {V 𝓛 Kc A : Type} [Fintype V] [Fintype A] {H n r : ℕ} {c p₀ : ℝ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Completion.Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option Kc}

/-- Load of a family at the deficit `x`. -/
def dld {B : ℝ} (D : Fam P H n r c p₀ B) (x : ℕ) : ℝ := if h : 0 < x ∧ x ≤ H then D.load (3, ⟨H - x, by omega⟩) else 0

/-- One family: used deficits in a window. -/
theorem dld_use {B : ℝ} (D : Fam P H n r c p₀ B) {i : Fin n} {s : ℕ} {err : ℝ} (h0 : ∀ z, 0 ≤ D.load z) (Q : Fin 4 × Fin H → Prop) (hi : ∀ z, D.W i z ↔ z.1 = 3 ∧ i.1*s ≤ H - z.2.1 ∧ H - z.2.1 < (i.1+1)*s)
    (use : ∑ z ∈ univ.filter (D.W i), D.load z - err ≤ (univ.filter fun z => D.W i z ∧ Q z).card) :
    ∑ x ∈ Ico (i.1*s) ((i.1+1)*s), dld D x - err ≤ (((range (H+1)).filter fun x => ∃ h : 0 < x ∧ x ≤ H, Q (3, ⟨H - x, by omega⟩)).filter fun x => i.1*s ≤ x ∧ x < (i.1+1)*s).card := by
  have h1 : ∑ x ∈ Ico (i.1*s) ((i.1+1)*s), dld D x ≤ ∑ z ∈ univ.filter (D.W i), D.load z := by
    rw [← sum_filter_add_sum_filter_not (Ico (i.1*s) ((i.1+1)*s)) (fun x => 0 < x ∧ x ≤ H), sum_eq_zero (s := (Ico (i.1*s) ((i.1+1)*s)).filter fun x => ¬ (0 < x ∧ x ≤ H)) fun x hx => dif_neg (mem_filter.1 hx).2, add_zero]
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (s := ((Ico (i.1*s) ((i.1+1)*s)).filter fun x => 0 < x ∧ x ≤ H).attach.image fun x => ((3, ⟨H - x.1, by have := (mem_filter.1 x.2).2; omega⟩) : Fin 4 × Fin H)) (fun z hz => ?_) fun z _ _ => h0 z)
    · rw [sum_image fun x _ x' _ e => ?_, ← sum_attach]
      · exact sum_congr rfl fun x _ => dif_pos (mem_filter.1 x.2).2
      · have h2 := congrArg Fin.val (Prod.mk.inj e).2; have := (mem_filter.1 x.2).2; have := (mem_filter.1 x'.2).2
        dsimp only at h2; exact Subtype.ext (by omega)
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hz
      obtain ⟨h2, h3⟩ := mem_filter.1 x.2; rw [mem_Ico] at h2
      exact mem_filter.2 ⟨mem_univ _, (hi _).2 ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩⟩
  refine (sub_le_sub_right h1 _).trans (use.trans (Nat.cast_le.2 ?_))
  refine card_le_card_of_injOn (fun z => H - z.2.1) (fun z hz => ?_) fun z hz z' hz' e => ?_
  · obtain ⟨-, h2, h3⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨h4, h5, h6⟩ := (hi z).1 h2
    have := z.2.2
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 (by dsimp only; omega), by dsimp only; omega, ?_⟩, h5, h6⟩)
    have : z = (3, ⟨H - (H - z.2.1), by omega⟩) := Prod.ext h4 (Fin.ext (by dsimp only; omega))
    rw [← this]; exact h3
  · obtain ⟨-, h2, -⟩ := mem_filter.1 (mem_coe.1 hz); obtain ⟨-, h2', -⟩ := mem_filter.1 (mem_coe.1 hz')
    have := z.2.2; have := z'.2.2; dsimp only at e
    exact Prod.ext (((hi z).1 h2).1.trans ((hi z').1 h2').1.symm) (Fin.ext (by omega))

variable {mm : ℕ} {Bf : Option (Fin mm) → ℝ} {ι : Option (Fin mm) → Kc} {D : ∀ k, Fam P H n r c p₀ (Bf k)} {pv : ∀ ρ : (k : Option (Fin mm)) × (D k).R, (D ρ.1).J → Option Bool → V}
  {y : Tr2 H → A} {e : Option (Fin mm) → ℝ} {S₀ : Finset V} {q₀ q : V → ℕ} {M : Finset ((k : Option (Fin mm)) × (D k).R)} {g : ∀ ρ : (k : Option (Fin mm)) × (D k).R, (D ρ.1).J → Fin H}

/-- **Few missing deficits, abstract form.** `l`: loads of the deficits, `Us`: deficits that are really paid, `none`: main rows, `some j`: rows of the scale `j`. -/
theorem miss_abs {mm : ℕ} {l : Option (Fin mm) → ℕ → ℝ} {Us : Option (Fin mm) → Finset ℕ} {er : Option (Fin mm) → ℝ} (l0 : ∀ k x, 0 ≤ l k x) (l1 : ∀ j x, l (some j) x ≤ 1) (r0 : ∀ k, 0 ≤ er k) {U j₁ lo hi bb sb Nb : ℕ} {s Nw : ℕ → ℕ} {δ η κ E₀ : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (hs : ∀ j, 0 < s (j₁+j) ∧ (s (j₁+j) : ℝ) ≤ δ*(2^(j₁+j)*U : ℕ)) (hsb : 0 < sb ∧ (sb : ℝ) ≤ δ*bb)
    (use : ∀ j : Fin mm, ∀ i < Nw j, ∑ x ∈ Ico (i*s j) ((i+1)*s j), l (some j) x - er (some j) ≤ ((Us (some j)).filter fun x => i*s j ≤ x ∧ x < (i+1)*s j).card)
    (useb : ∀ i < Nb, ∑ x ∈ Ico (i*sb) ((i+1)*sb), l none x - er none ≤ ((Us none).filter fun x => i*sb ≤ x ∧ x < (i+1)*sb).card)
    (sup : ∀ j : Fin mm, ∀ x, l (some j) x ≠ 0 → x < Nw j*s j ∧ 2^j.1*U ≤ x) (supb : ∀ x, l none x ≠ 0 → x < Nb*sb ∧ bb ≤ x)
    (err : ∀ j : Fin mm, j₁ ≤ j.1 → Nw j * er (some j) ≤ η*(2^j.1*U : ℕ)) (errb : Nb * er none ≤ η*bb)
    (zero : ∀ j : Fin mm, j.1 < j₁ → ∀ x, lo < x → x < hi → l (some j) x = 0) (dU : ∀ k k', k ≠ k' → Disjoint (Us k) (Us k')) {X : Finset ℕ} (dX : ∀ k, Disjoint X (Us k))
    (full : (Ioo lo hi).card - κ*hi - E₀ ≤ ∑ x ∈ Ioo lo hi, (∑ j, l (some j) x + min (l none x) 1)) :
    ((X.filter fun x => lo < x ∧ x < hi).card : ℝ) ≤ κ*hi + E₀ + 3*(2*δ + η)*hi := by
  obtain ⟨ld, hld⟩ : ∃ ld : ℕ → ℕ → ℝ, ld = fun j x => if h : j₁ + j < mm then l (some ⟨j₁+j, h⟩) x else 0 := ⟨_, rfl⟩
  have pw (j : ℕ) : 2^(j₁+j)*U = 2^j*(2^j₁*U) := by rw [pow_add]; ring
  obtain ⟨εr, hεr⟩ : ∃ εr : ℕ → ℝ, εr = fun j => if h : j₁ + j < mm then er (some ⟨j₁+j, h⟩) else 0 := ⟨_, rfl⟩
  refine miss_count (U := 2^j₁*U) (m := mm - j₁) (n := fun j => Nw (j₁+j)) (nb := Nb) (ε := εr) (B := bb) (sb := sb) hδ hη (fun j hj => ?_) ⟨r0 none, errb⟩ hκ (fun j => s (j₁+j)) (fun j => by rw [← pw]; exact hs j) hsb (ld := ld) (lb := fun x => min (l none x) 1) (fun j x => ?_) (fun j x => ?_) (fun j x h => ?_) (fun x => le_min (l0 none x) zero_le_one) (fun x => min_le_right _ _) (fun x h => supb x fun h1 => h (by dsimp only; rw [h1]; exact min_eq_left zero_le_one))
    (fun j => if h : j₁ + j < mm then Us (some ⟨j₁+j, h⟩) else ∅) (Us none) X (fun j hj i hi => ?_) (fun i hi => ?_) (fun i hi j hj hne => ?_) (fun j hj => ?_) (fun j hj => ?_) (dX none) ?_
  · have h2 : j₁ + j < mm := by omega
    rw [hεr, ← pw]; dsimp only; rw [dif_pos h2]; exact ⟨r0 _, err ⟨j₁+j, h2⟩ (Nat.le_add_right _ _)⟩
  · rw [hld]; dsimp only; split_ifs; exacts [l0 _ _, le_rfl]
  · rw [hld]; dsimp only; split_ifs; exacts [l1 _ _, zero_le_one]
  · rw [hld] at h; dsimp only at h
    split_ifs at h with h2
    · rw [← pw]; exact sup ⟨j₁+j, h2⟩ x h
    · exact absurd rfl h
  · have h2 : j₁ + j < mm := by omega
    rw [hεr, hld]; dsimp only; rw [dif_pos h2, dif_pos h2, sum_congr rfl fun x _ => dif_pos h2]
    exact use ⟨j₁+j, h2⟩ i hi
  · exact (sub_le_sub_right (sum_le_sum fun x _ => min_le_left _ _) _).trans (useb i hi)
  · have h2 : j₁ + i < mm := by omega
    have h3 : j₁ + j < mm := by omega
    dsimp only; rw [dif_pos h2, dif_pos h3]
    exact dU _ _ fun h => hne (by have := congrArg Fin.val (Option.some.inj h); dsimp only at this; omega)
  · have h2 : j₁ + j < mm := by omega
    dsimp only; rw [dif_pos h2]; exact dU _ _ (by simp)
  · have h2 : j₁ + j < mm := by omega
    dsimp only; rw [dif_pos h2]; exact dX _
  · refine full.trans (sum_le_sum fun x hx => add_le_add_right ?_ _)
    have hx := mem_Ioo.1 hx
    have h2 : ∑ j ∈ range (mm - j₁), ld j x = ∑ j ∈ (univ : Finset (Fin mm)).filter (fun j => j₁ ≤ j.1), l (some j) x := by
      rw [hld]
      refine sum_bij' (fun j hj => ⟨j₁+j, by have := mem_range.1 hj; omega⟩) (fun j _ => j.1 - j₁) (fun j hj => mem_filter.2 ⟨mem_univ _, Nat.le_add_right _ _⟩) (fun j hj => mem_range.2 (by have h3 : j₁ ≤ j.1 := (mem_filter.1 hj).2; have := j.2; show j.1 - j₁ < mm - j₁; omega)) (fun j hj => by dsimp only; omega)
        (fun j hj => Fin.ext (by have := (mem_filter.1 hj).2; dsimp only; omega)) fun j hj => dif_pos _
    rw [h2, ← sum_filter_add_sum_filter_not univ (fun j : Fin mm => j₁ ≤ j.1) fun j => l (some j) x, sum_eq_zero (s := univ.filter fun j : Fin mm => ¬ j₁ ≤ j.1) fun j hj => zero j (not_le.1 (mem_filter.1 hj).2) x hx.1 hx.2, add_zero]

/-- **Deficits paid by the placed rows.** -/
theorem rows_used (st : RowsUp a b base col ι D pv y e S₀ q₀ M g q) (hι : Function.Injective ι) (h0 : ∀ k z, 0 ≤ (D k).load z) (e0 : ∀ k, 0 ≤ e k) {sb Nb : ℕ} {s Nw : ℕ → ℕ} (hNw : ∀ j : Fin mm, Nw j ≤ n) (hNb : Nb ≤ n)
    (win : ∀ j : Fin mm, ∀ i, i.1 < Nw j → ∀ z, (D (some j)).W i z ↔ z.1 = 3 ∧ i.1*s j ≤ H - z.2.1 ∧ H - z.2.1 < (i.1+1)*s j)
    (winb : ∀ i, i.1 < Nb → ∀ z, (D none).W i z ↔ z.1 = 3 ∧ i.1*sb ≤ H - z.2.1 ∧ H - z.2.1 < (i.1+1)*sb) :
    ∃ Us : Option (Fin mm) → Finset ℕ, (∀ k k', k ≠ k' → Disjoint (Us k) (Us k')) ∧ (∀ k, ∀ x ∈ Us k, (∃ d : Fin H, d.1 + x = H ∧ col (3, d) y = some (ι k)) ∧ ∃ l, Ins a b (S₀ ∪ rowS (famF D) pv M) l ∧ llen a b q l + x = H) ∧
      (∀ j : Fin mm, ∀ i < Nw j, ∑ x ∈ Ico (i*s j) ((i+1)*s j), dld (D (some j)) x - (e (some j) + (Fintype.card (D (some j)).Req)*(hitF (D (some j)) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤ ((Us (some j)).filter fun x => i*s j ≤ x ∧ x < (i+1)*s j).card) ∧
      ∀ i < Nb, ∑ x ∈ Ico (i*sb) ((i+1)*sb), dld (D none) x - (e none + (Fintype.card (D none).Req)*(hitF (D none) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤ ((Us none).filter fun x => i*sb ≤ x ∧ x < (i+1)*sb).card := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Option (Fin mm) → Fin 4 × Fin H → Prop, Q = fun k z => ∃ ρ : (D k).R, (⟨k, ρ⟩ : (k : Option (Fin mm)) × (D k).R) ∈ M ∧ ∃ s, ((D k).f ρ s).slot (g ⟨k, ρ⟩) = some z := ⟨_, rfl⟩
  have use : ∀ k i, ∑ z ∈ univ.filter ((D k).W i), (D k).load z - (e k + (Fintype.card (D k).Req)*(hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤ (univ.filter fun z => (D k).W i z ∧ Q k z).card := fun k i => by
    subst hQ; refine (st.use k i).trans (le_of_eq ?_); congr
  have Qc : ∀ {k z}, Q k z → col z y = some (ι k) := fun {k z} h => by rw [hQ] at h; obtain ⟨ρ, h1, s, h2⟩ := h; exact st.slt _ h1 s z h2
  have hit0 : ∀ k, (0:ℝ) ≤ e k + (Fintype.card (D k).Req)*(hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card := fun k => add_nonneg (e0 k) (by positivity)
  obtain ⟨Us, hUs⟩ : ∃ Us : Option (Fin mm) → Finset ℕ, Us = fun k => (range (H+1)).filter fun x => ∃ h : 0 < x ∧ x ≤ H, Q k (3, ⟨H - x, by omega⟩) := ⟨_, rfl⟩
  refine ⟨Us, fun k k' hne => disjoint_left.2 fun x hx hx' => hne ?_, fun k x hx => ?_, fun j i hi => ?_, fun i hi => ?_⟩
  · rw [hUs] at hx hx'
    obtain ⟨-, _, h1⟩ := mem_filter.1 hx; obtain ⟨-, _, h2⟩ := mem_filter.1 hx'
    exact hι (Option.some.inj ((Qc h1).symm.trans (Qc h2)))
  · rw [hUs] at hx
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    refine ⟨⟨_, by dsimp only; omega, Qc h2⟩, ?_⟩
    rw [hQ] at h2; obtain ⟨ρ, h3, s, h4⟩ := h2
    obtain ⟨l, h5, h6⟩ := st.lenE _ h3 s _ h4
    exact ⟨l, h5, by rw [h6]; dsimp only; omega⟩
  · rw [hUs]; exact dld_use (D (some j)) (i := ⟨i, hi.trans_le (hNw j)⟩) (s := s j) (h0 _) (Q _) (win j _ hi) (use _ _)
  · rw [hUs]; exact dld_use (D none) (i := ⟨i, hi.trans_le hNb⟩) (s := sb) (h0 _) (Q _) (winb _ hi) (use _ _)

end LargeTrees.LongChains
