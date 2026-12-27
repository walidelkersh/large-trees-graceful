import LargeTrees.LongChains.Lengths.Sums
import LargeTrees.LongChains.Rows.MainFamily

/-!
# Classes 3/4: long lengths of the main rows, from below

`bk_len` bounds the load of a length from above. All probabilities of an edge add up to almost `1` (`edge_mass`), so on every set of lengths the load is also at least the bound, up to a constant (**`bk_len_ge`**).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding
open scoped Classical

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]
variable {H u b T m q L : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) w)
variable {P₀ P₁ : Law (Fin (20*(u*b)))} {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

omit [Fintype R] [Fintype E₀] [Fintype St] [DecidableEq St] in
/-- An edge has a length between `1` and `20 u b`, except with probability `4/b`. -/
theorem edge_mass (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (ρ : R) {i j : J₀} (hij : i ≠ j) (σ τ : Option Bool) :
    1 - 4/b ≤ ∑ d ∈ Icc 1 (20*(u*b)), pr (Z.C hu hb hH hw m θ ρ) fun ω => ln i j σ τ ω = d := by
  have s0 : (0:ℝ) ≤ 1/b := by positivity
  have z : pr (Z.C hu hb hH hw m θ ρ) (fun ω => ln i j σ τ ω = 0) ≤ 4/b := by
    have sp := clus_spread (m := m) (θ := θ) hb (by omega) hH hw (Z.β ρ) (Z.h ρ) (Z.κ ρ)
    have hf : Rq.Indep (fun _ : Unit => (Rq.len i j σ τ : Rq J₀)) := ⟨fun _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ h => by cases h; exact hij, fun q q' _ _ _ _ _ _ _ _ h => absurd (Subsingleton.elim q q') h, fun _ _ _ _ _ _ _ h => (nomatch h)⟩
    refine le_trans ?_ ((sp.bad s0 hf () fun _ _ _ h => by cases h).trans_eq (by ring))
    exact pr_mono fun ω h => Or.inl h
  have out (i : J₀) : pr (Z.C hu hb hH hw m θ ρ) (fun ω => ¬ (T ≤ (ω i).1 ∧ (ω i).1 < T + 20*(u*b))) ≤ 0 := by
    have h : pr (Z.C hu hb hH hw m θ ρ) (fun ω => ¬ (T ≤ (ω i).1 ∧ (ω i).1 < T + 20*(u*b))) ≤ pr (Z.C hu hb hH hw m θ ρ) (fun ω => ∃ x : {x : Fin H // ¬ (T ≤ x.1 ∧ x.1 < T + 20*(u*b))}, ω i = x.1) := pr_mono fun ω h => ⟨⟨ω i, h⟩, rfl⟩
    exact h.trans ((pr_exists _ _).trans (le_of_eq (sum_eq_zero fun x _ => bk_out hu hb hH hw ok h0 h1 hs ρ i x.1 x.2)))
  have p : (1:ℝ) ≤ pr (Z.C hu hb hH hw m θ ρ) (fun ω => ln i j σ τ ω = 0) + pr (Z.C hu hb hH hw m θ ρ) (fun ω => ¬ (T ≤ (ω i).1 ∧ (ω i).1 < T + 20*(u*b))) +
      pr (Z.C hu hb hH hw m θ ρ) (fun ω => ¬ (T ≤ (ω j).1 ∧ (ω j).1 < T + 20*(u*b))) + ∑ d ∈ Icc 1 (20*(u*b)), pr (Z.C hu hb hH hw m θ ρ) fun ω => ln i j σ τ ω = d := by
    unfold pr
    rw [← mean_sum, ← add, ← add, ← add]
    refine le_trans (le_of_eq (constant (Z.C hu hb hH hw m θ ρ) 1).symm) (mono _ fun ω => ?_)
    have n1 := ch_nn (ln i j σ τ ω = 0); have n2 := ch_nn (¬ (T ≤ (ω i).1 ∧ (ω i).1 < T + 20*(u*b))); have n3 := ch_nn (¬ (T ≤ (ω j).1 ∧ (ω j).1 < T + 20*(u*b)))
    have n4 : 0 ≤ ∑ d ∈ Icc 1 (20*(u*b)), ch (ln i j σ τ ω = d) := sum_nonneg fun _ _ => ch_nn _
    by_cases c1 : ln i j σ τ ω = 0
    · rw [ch_of c1]; linarith
    by_cases c2 : T ≤ (ω i).1 ∧ (ω i).1 < T + 20*(u*b)
    swap
    · rw [ch_of (p := ¬ (T ≤ (ω i).1 ∧ (ω i).1 < T + 20*(u*b))) c2]; linarith
    by_cases c3 : T ≤ (ω j).1 ∧ (ω j).1 < T + 20*(u*b)
    swap
    · rw [ch_of (p := ¬ (T ≤ (ω j).1 ∧ (ω j).1 < T + 20*(u*b))) c3]; linarith
    have hH' : 20*(u*b) + 2*T = H := by rw [← mul_assoc]; exact hH
    have c4 : ln i j σ τ ω ∈ Icc 1 (20*(u*b)) := by
      refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 c1, ?_⟩
      unfold ln vl
      rcases σ with _ | _ | _ <;> rcases τ with _ | _ | _ <;> dsimp only <;> omega
    have := single_le_sum (f := fun d : ℕ => ch (ln i j σ τ ω = d)) (fun d _ => ch_nn _) c4
    beta_reduce at this; rw [ch_of rfl] at this; linarith
  linarith [out i, out j]

/-- **Long lengths of the main rows, from below.** -/
theorem bk_len_ge (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hL : 0 < L) (hT : 0 < T) (z1 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a)
    (z2 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) (z3 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) {S : Finset ℕ} (hS : S ⊆ Icc 1 (20*(u*b))) :
    ∑ d ∈ S, (itp b (Z.mnod m θ w u b) d + itp b (Z.anod m θ w u b) d +
        Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2)))) - (40*u+4)*Fintype.card Z.Ed/b ≤
      ∑ d ∈ S, if h : d < H then Z.load hu hb hH hw hL m θ Zs F (3, ⟨d, h⟩) else 0 := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have hH' : 20*(u*b) + 2*T = H := by rw [← mul_assoc]; exact hH
  have hM := Nat.mul_pos hu hb
  obtain ⟨M, hMd⟩ : ∃ M : ℕ → ℝ, M = fun d => ∑ ρ, ∑ e, ((Z.D ρ).ed e).elim 0 (fun p => pr (Z.C hu hb hH hw m θ ρ) fun ω => ln p.1.1 p.2.1 p.1.2 p.2.2 ω = d) := ⟨_, rfl⟩
  have up : ∀ d ∈ Icc 1 (20*(u*b)), M d ≤ itp b (Z.mnod m θ w u b) d + 2*Fintype.card Z.Ed/b^2 := fun d hd => by
    obtain ⟨g1, g2⟩ := mem_Icc.1 hd
    rw [hMd]; exact bk_main hu hb hH hw ok h0 h1 hs (d := ⟨d, by omega⟩) g1
  -- total mass
  have tot : Fintype.card Z.Ed * (1 - 4/b) ≤ ∑ d ∈ Icc 1 (20*(u*b)), M d := by
    have h2 (d : ℕ) := sum_opt (fun p : R × E₀ => (Z.D p.1).ed p.2) fun a p => pr (Z.C hu hb hH hw m θ a.1) fun ω => ln p.1.1 p.2.1 p.1.2 p.2.2 ω = d
    simp only [Fintype.sum_prod_type (f := fun p : R × E₀ => _)] at h2
    rw [hMd, sum_congr rfl fun d _ => h2 d, sum_comm]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun e _ => edge_mass hu hb hH hw ok h0 h1 hs e.1.1.1 (ok.ed _ _ _ _ _ _ e.2).1 e.1.2.1.2 e.1.2.2.2)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have mt : ∑ d ∈ Icc 1 (20*(u*b)), itp b (Z.mnod m θ w u b) d ≤ Fintype.card Z.Ed := by
    have e1 : Icc 1 (20*(u*b)) = insert (20*(u*b)) (Ico 1 (20*(u*b))) := by ext d; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    have e2 : itp b (Z.mnod m θ w u b) (20*(u*b)) = 0 := by
      have hN (D : ℕ) (hD : 20*u ≤ D) : Z.mnod m θ w u b D = 0 := by unfold Bulk.mnod; rw [if_neg (by omega)]
      unfold itp
      rw [← mul_assoc, Nat.mul_div_cancel _ hb, hN _ le_rfl, hN _ (Nat.le_succ _)]; simp
    rw [e1, sum_insert (by simp), e2, zero_add]
    exact mnod_sum hu hb hw ok h0 h1 hs (mnod_nn hu hw ok h0 h1 hs)
  have low : ∑ d ∈ S, itp b (Z.mnod m θ w u b) d - (40*u+4)*Fintype.card Z.Ed/b ≤ ∑ d ∈ S, M d := by
    have a1 := sum_sdiff (f := M) hS
    have a2 := sum_sdiff (f := fun d => itp b (Z.mnod m θ w u b) d) hS
    have a3 := sum_le_sum fun d (hd : d ∈ Icc 1 (20*(u*b)) \ S) => up d (mem_sdiff.1 hd).1
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at a3
    have a4 : ((Icc 1 (20*(u*b)) \ S).card : ℝ) * (2*Fintype.card Z.Ed/b^2) ≤ 40*u*Fintype.card Z.Ed/b := by
      have h2 : ((Icc 1 (20*(u*b)) \ S).card : ℝ) ≤ 20*(u*b) := by
        have := card_le_card (sdiff_subset (s := Icc 1 (20*(u*b))) (t := S))
        rw [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast this
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
      field_simp; ring
    have a5 : (40*(u:ℝ)+4)*Fintype.card Z.Ed/b = 40*u*Fintype.card Z.Ed/b + Fintype.card Z.Ed * (4/b) := by ring
    rw [a5]; rw [mul_sub, mul_one] at tot
    linarith
  -- strings are exact
  have str : ∀ d ∈ S, (if h : d < H then Z.load hu hb hH hw hL m θ Zs F (3, ⟨d, h⟩) else 0) = M d + (itp b (Z.anod m θ w u b) d +
        Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2)))) := fun d hd => by
    obtain ⟨g1, g2⟩ := mem_Icc.1 (hS hd)
    have hd' : d < H := by omega
    rw [dif_pos hd']
    unfold Bulk.load Bulk.row
    simp only [RowD.load_len]
    rw [sum_add_distrib, bk_str hu hb hH hw ok h0 h1 hs hL z1 z2 z3 (d := ⟨d, hd'⟩) g1 g2, hMd]
    dsimp only; ring
  rw [sum_congr rfl str]
  simp only [sum_add_distrib]
  linarith
end LargeTrees.LongChains
