import LargeTrees.LongChains.Lengths.MainRows
import LargeTrees.LongChains.Rows.MainLabelLoads
import LargeTrees.LongChains.Rows.StringLoads

/-!
# Classes 3/4: exact loads of all main rows

`Bulk`: rows with a main cluster (`clus`) and strings. **`bk_lab`**: loads of the label classes, exactly; **`bk_len`**: loads of the lengths, exactly up to `2/b²` per edge. The anchors of the strings load the lengths
like `itp b (anod …)` (`cnl_block`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- `cnl` of a block-constant law is linear on blocks. -/
theorem cnl_block {N b : ℕ} (hb : 0 < b) {π c : ℕ → ℝ} (h : ∀ j < N, ∀ r < b, π (j*b+r) = c j) {d : ℕ} (hd : d ≤ N*b) :
    cnl (N*b) π d = itp b (fun D => (∑ j ∈ range (N-D), c j + ∑ j ∈ Ico D N, c j) / N) d := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have full : ∀ k ≤ N, ∑ y ∈ range (k*b), π y = b * ∑ j ∈ range k, c j := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Nat.succ_mul, sum_range_add, ih (by omega), sum_range_succ, sum_congr rfl fun r hr => h k (by omega) r (mem_range.1 hr), sum_const, card_range, nsmul_eq_mul]; ring
  have part : ∀ k < N, ∀ r ≤ b, ∑ y ∈ range (k*b+r), π y = b * ∑ j ∈ range k, c j + r * c k := fun k hk r hr => by
    rw [sum_range_add, full k hk.le, sum_congr rfl fun i hi => h k hk i (lt_of_lt_of_le (mem_range.1 hi) hr), sum_const, card_range, nsmul_eq_mul]
  have ico : ∀ k ≤ N, ∑ j ∈ Ico k N, c j = ∑ j ∈ range N, c j - ∑ j ∈ range k, c j := fun k hk => sum_Ico_eq_sub _ hk
  have icd : ∑ y ∈ Ico d (N*b), π y = ∑ y ∈ range (N*b), π y - ∑ y ∈ range d, π y := sum_Ico_eq_sub _ hd
  obtain ⟨D, r, hr, rfl⟩ : ∃ D r, r < b ∧ d = D*b+r := ⟨d/b, d%b, Nat.mod_lt _ hb, (Nat.div_add_mod' d b).symm⟩
  rw [itp_eq _ hr]
  unfold cnl
  rw [icd, full N le_rfl]
  by_cases hD : D < N
  · have e : N*b - (D*b+r) = (N-D-1)*b + (b-r) := by
      have : N*b = D*b + b + (N-D-1)*b := by rw [← Nat.succ_mul, ← add_mul]; congr 1; omega
      omega
    rw [e, part _ (by omega) _ (Nat.sub_le _ _), part D hD r hr.le, ico D hD.le, ico (D+1) hD, sum_range_succ c D, show N-(D+1) = N-D-1 by omega,
      show ∑ j ∈ range (N-D), c j = ∑ j ∈ range (N-D-1), c j + c (N-D-1) by rw [← sum_range_succ]; congr 2; omega, Nat.cast_sub hr.le]
    have n0 : (N:ℝ) ≠ 0 := by have : 0 < N := by omega
                              positivity
    push_cast; field_simp; ring
  · have h1 : D = N ∧ r = 0 := by
      have h2 : N*b ≤ D*b := Nat.mul_le_mul_right _ (not_lt.1 hD)
      have h3 : D*b ≤ N*b := by omega
      exact ⟨le_antisymm (Nat.le_of_mul_le_mul_right h3 hb) (not_lt.1 hD), by omega⟩
    obtain ⟨rfl, rfl⟩ := h1
    rw [add_zero, Nat.sub_self, range_zero, sum_empty, full D le_rfl, Nat.sub_self, range_zero, sum_empty, Ico_self, sum_empty]; simp

/-- Main rows. -/
structure Bulk (R J₀ E₀ St : Type) where
  D : R → RowD J₀ E₀ St
  β : R → J₀ → Bool
  h : R → J₀ → ℕ
  κ : R → J₀ → ℕ

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

/-- Variables of the class `c`. -/
abbrev Bulk.V (Z : Bulk R J₀ E₀ St) (c : Fin 3) : Type := {p : R × J₀ // (Z.D p.1).cla p.2 = some c}
/-- Edges of the main clusters. -/
abbrev Bulk.Ed (Z : Bulk R J₀ E₀ St) : Type := {p : (R × E₀) × ((J₀ × Option Bool) × (J₀ × Option Bool)) // (Z.D p.1.1).ed p.1.2 = some p.2}
/-- Strings with their anchors. -/
abbrev Bulk.An (Z : Bulk R J₀ E₀ St) : Type := {p : (R × St) × J₀ // (Z.D p.1.1).an p.1.2 = some p.2}

/-- Local conditions on the rows. -/
structure Bulk.Ok (Z : Bulk R J₀ E₀ St) : Prop where
  c2 : ∀ ρ i, (Z.D ρ).cla i ≠ some 2
  h1 : ∀ ρ i, Z.h ρ i ≤ 1
  k2 : ∀ ρ i, Z.κ ρ i ≠ 3 ∧ Z.κ ρ i ≤ 5
  ed : ∀ ρ e i j σ τ, (Z.D ρ).ed e = some ((i, σ), (j, τ)) → i ≠ j ∧ (Z.β ρ i ^^ decide (σ ≠ none)) = (Z.β ρ j ^^ decide (τ ≠ none)) ∧ Z.h ρ i + Z.h ρ j = 1 ∧ Z.κ ρ j = 0
  an : ∀ ρ s v, (Z.D ρ).an s = some v → Z.κ ρ v = 0

theorem sum_opt {A B : Type} [Fintype A] [Fintype B] (o : A → Option B) [Fintype {p : A × B // o p.1 = some p.2}] (f : A → B → ℝ) :
    ∑ a, (o a).elim 0 (f a) = ∑ p : {p : A × B // o p.1 = some p.2}, f p.1.1 p.1.2 := by
  rw [← sum_subtype (univ.filter fun p : A × B => o p.1 = some p.2) (fun p => by simp) fun p : A × B => f p.1 p.2, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => Eq.symm ?_
  rcases h : o a with _ | y
  · exact sum_eq_zero fun x _ => if_neg (by show ¬ o a = some x; rw [h]; simp)
  · rw [sum_eq_single y (fun x _ hx => if_neg (by show ¬ o a = some x; rw [h]; exact fun h' => hx (Option.some.inj h').symm)) fun h' => absurd (mem_univ y) h']
    exact if_pos h

theorem sum_cla {A : Type} [Fintype A] (Q : A → Prop) [Fintype {a : A // Q a}] (f : A → ℝ) : ∑ a, ch (Q a) * f a = ∑ p : {a : A // Q a}, f p.1 := by
  rw [← sum_subtype (univ.filter Q) (fun p => by simp) f, sum_filter]
  exact sum_congr rfl fun a _ => by unfold ch; split_ifs <;> simp
theorem ev_vl : ev = vl := by funext H σ x; rcases σ with _ | _ | _ <;> rfl

section loads
variable {H u b T m q L : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ} (Z : Bulk R J₀ E₀ St) (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) w)

include hH in
theorem fitT : T + 20*(u*b) ≤ H := by rw [← mul_assoc]; omega

def Bulk.C (m : ℕ) (θ : ℝ) (ρ : R) : Law (J₀ → Fin H) := clus hb (by omega : 0 < 20*u) hH hw m θ (Z.β ρ) (Z.h ρ) (Z.κ ρ)

/-- Nodes of the lengths of the main edges. -/
def Bulk.mnod (m : ℕ) (θ : ℝ) (w : ℕ → ℝ) (u b D : ℕ) : ℝ := if D < 20*u then (∑ e : Z.Ed, lq (20*u) m θ w (Z.κ e.1.1.1 e.1.2.1.1) D) / b else 0
/-- Block densities of the anchors, and the nodes of the edges to them. -/
def Bulk.adn (m : ℕ) (θ : ℝ) (w : ℕ → ℝ) (u b j : ℕ) : ℝ := ∑ a : Z.An, lb (20*u) m θ w 0 (tb (20*u) (Z.β a.1.1.1 a.1.2) j) / b
def Bulk.anod (m : ℕ) (θ : ℝ) (w : ℕ → ℝ) (u b D : ℕ) : ℝ := (∑ j ∈ range (20*u-D), Z.adn m θ w u b j + ∑ j ∈ Ico D (20*u), Z.adn m θ w u b j) / (20*u : ℕ)

variable {Z}

omit [Fintype R] [Fintype E₀] [Fintype St] [DecidableEq St] in
theorem bk_den (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (ρ : R) (i : J₀) (x : Fin H) : pr (Z.C hu hb hH hw m θ ρ) (fun ω => ω i = x) = den (20*u) m θ w b T (Z.κ ρ i) (Z.β ρ i) x := by
  have hN : 0 < 20*u := by omega
  unfold Bulk.C den
  rw [clus_lab]
  by_cases h : T ≤ x.1 ∧ x.1 < T + 20*u*b
  · rw [if_pos h, if_pos h, labP_eq hw hN h0 h1 hs i (ok.h1 ρ i) (ok.k2 ρ i).1 (tb_lt _ ((Nat.div_lt_iff_lt_mul hb).2 (by omega)))]
  · rw [if_neg h, if_neg h]

omit [Fintype E₀] [DecidableEq St] in
theorem card_an : (∑ ρ, ((univ.filter fun s => (Z.D ρ).an s ≠ none).card : ℝ)) = Fintype.card Z.An := by
  have h := sum_opt (fun p : R × St => (Z.D p.1).an p.2) fun _ _ => (1:ℝ)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun ρ _ => ?_
  rw [card_filter, Nat.cast_sum]
  exact sum_congr rfl fun s _ => by rcases (Z.D ρ).an s with _ | v <;> simp

/-- **Labels of the class `c`.** -/
theorem bk_lab (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hL : 0 < L) (Y : Law (SV q L → Fin H)) (c : Fin 3) (x : Fin H) :
    ∑ ρ, ∑ r, pr (rowL (Z.C hu hb hH hw m θ ρ) Y) (fun ω => ((Z.D ρ).f hL r).slot ω = some (c.castSucc, x)) = ∑ p : Z.V c, den (20*u) m θ w b T (Z.κ p.1.1 p.1.2) (Z.β p.1.1 p.1.2) x +
      Fintype.card Z.An * ((if c = 2 then pr Y fun ω => ω (.inl 0) = x else 0) + if c = 0 then ∑ w, pr Y (fun ω => ω w = x) - pr Y (fun ω => ω (.inl 0) = x) else 0) := by
  simp only [RowD.load_lab]
  rw [sum_add_distrib, ← sum_mul, card_an]
  refine congrArg (· + _) ?_
  refine Eq.trans ?_ (sum_cla (fun p : R × J₀ => (Z.D p.1).cla p.2 = some c) fun p => den (20*u) m θ w b T (Z.κ p.1 p.2) (Z.β p.1 p.2) x)
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun ρ _ => sum_congr rfl fun i _ => by rw [bk_den hu hb hH hw ok h0 h1 hs]

omit [Fintype R] [Fintype E₀] [Fintype St] [DecidableEq St] in
theorem bk_out (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (ρ : R) (i : J₀) (x : Fin H) (hx : ¬ (T ≤ x.1 ∧ x.1 < T + 20*(u*b))) : pr (Z.C hu hb hH hw m θ ρ) (fun ω => ω i = x) = 0 := by
  rw [bk_den hu hb hH hw ok h0 h1 hs]; unfold den; rw [if_neg (by rwa [mul_assoc])]

variable {P₀ P₁ : Law (Fin (20*(u*b)))} {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

omit [Fintype St] [DecidableEq St] in
/-- Lengths of the main edges. -/
theorem bk_main (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) {d : Fin H} (hd : 1 ≤ d.1) :
    ∑ ρ, ∑ e, ((Z.D ρ).ed e).elim 0 (fun p => pr (Z.C hu hb hH hw m θ ρ) fun ω => ln p.1.1 p.2.1 p.1.2 p.2.2 ω = d) ≤ itp b (Z.mnod m θ w u b) d + 2*Fintype.card Z.Ed/b^2 := by
  have hN : 0 < 20*u := by omega
  have h2 := sum_opt (fun p : R × E₀ => (Z.D p.1).ed p.2) fun a p => pr (Z.C hu hb hH hw m θ a.1) fun ω => ln p.1.1 p.2.1 p.1.2 p.2.2 ω = d
  rw [Fintype.sum_prod_type] at h2
  rw [h2]
  have h3 (e : Z.Ed) : pr (Z.C hu hb hH hw m θ e.1.1.1) (fun ω => ln e.1.2.1.1 e.1.2.2.1 e.1.2.1.2 e.1.2.2.2 ω = d) ≤ (∑ D ∈ range (20*u), lq (20*u) m θ w (Z.κ e.1.1.1 e.1.2.1.1) D * tent b D d) / b^2 + 2/b^2 := by
    obtain ⟨a1, a2, a3, a4⟩ := ok.ed _ _ _ _ _ _ e.2
    have h4 := clus_len (m := m) (θ := θ) hb hN hH hw (Z.β e.1.1.1) (Z.h e.1.1.1) (Z.κ e.1.1.1) a1 a2 a3 a4 hd
    rw [ev_vl] at h4
    refine h4.trans_eq (congrArg (fun x : ℝ => x / b^2 + 2/b^2) (sum_congr rfl fun D hD => ?_))
    rw [lenP_eq hw hN h0 h1 hs _ (ok.h1 _ _) (ok.k2 _ _).1 (mem_range.1 hD)]
  refine (sum_le_sum fun e _ => h3 e).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, sum_comm]
  refine congrArg₂ (· + ·) ?_ (by rw [mul_div_assoc', mul_comm])
  simp only [← sum_mul]
  rw [sum_congr rfl fun D hD => (by rw [if_pos (mem_range.1 hD)] : (∑ e : Z.Ed, lq (20*u) m θ w (Z.κ e.1.1.1 e.1.2.1.1) D) * (tent b D d : ℝ) = (if D < 20*u then ∑ e : Z.Ed, lq (20*u) m θ w (Z.κ e.1.1.1 e.1.2.1.1) D else 0) * tent b D d),
    tent_itp hb (fun D => if D < 20*u then ∑ e : Z.Ed, lq (20*u) m θ w (Z.κ e.1.1.1 e.1.2.1.1) D else 0) fun D hD => if_neg (by omega)]
  refine congrArg (fun g => itp b g d) (funext fun D => ?_)
  unfold Bulk.mnod; split_ifs; exacts [rfl, zero_div _]

omit [Fintype E₀] [DecidableEq St] in
set_option maxHeartbeats 1000000 in
/-- Lengths of the strings and of the edges to them, exactly. -/
theorem bk_str (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hL : 0 < L) (z1 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a)
    (z2 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) (z3 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a)
    {d : Fin H} (hd : 1 ≤ d.1) (hd' : d.1 ≤ 20*(u*b)) :
    ∑ ρ, ∑ s, ((Z.D ρ).an s).elim 0 (fun v => ∑ r : SL q L, pr (strL (fitT hH) Zs F) (fun ω => ln (lo r) (hi r) none none ω = d) +
        mean (Z.C hu hb hH hw m θ ρ) fun ω => mean (strL (fitT hH) Zs F) fun a => ch (((a (lstV hL) : ℤ) - (ω v : ℤ)).natAbs = d)) =
      Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) + itp b (Z.anod m θ w u b) d := by
  have hN : 0 < 20*u := by omega
  have h2 := sum_opt (fun p : R × St => (Z.D p.1).an p.2) fun a v => ∑ r : SL q L, pr (strL (fitT hH) Zs F) (fun ω => ln (lo r) (hi r) none none ω = d) +
      mean (Z.C hu hb hH hw m θ a.1) fun ω => mean (strL (fitT hH) Zs F) fun a => ch (((a (lstV hL) : ℤ) - (ω v : ℤ)).natAbs = d)
  rw [Fintype.sum_prod_type] at h2
  rw [h2, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, str_edges hu hb (fitT hH) hL z1 z2 z3 hd hd']
  refine congrArg _ ?_
  rw [sum_congr rfl fun a _ => str_anchor hu hb (fitT hH) hL (Z.C hu hb hH hw m θ a.1.1.1) a.1.2 (fun x hx => bk_out hu hb hH hw ok h0 h1 hs _ _ x hx) z3 hd]
  have h3 : ∀ j < 20*u, ∀ r < b, (∑ a : Z.An, pr (Z.C hu hb hH hw m θ a.1.1.1) fun ω => (ω a.1.2 : ℕ) = T + (j*b+r)) = Z.adn m θ w u b j := fun j hj r hr => by
    have hx : j*b + r < 20*u*b := by have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hj); rw [Nat.succ_mul] at this; omega
    refine sum_congr rfl fun a _ => ?_
    have h4 := bk_den hu hb hH hw ok h0 h1 hs a.1.1.1 a.1.2 ⟨T+(j*b+r), by omega⟩
    rw [den_at hb _ _ hj hr, ok.an _ _ _ a.2] at h4
    rw [← h4]; simp only [Fin.ext_iff]
  have h5 := cnl_block hb (π := fun y => ∑ a : Z.An, pr (Z.C hu hb hH hw m θ a.1.1.1) fun ω => (ω a.1.2 : ℕ) = T + y) h3 (d := d) (by rw [mul_assoc]; exact hd')
  refine Eq.trans ?_ h5
  rw [mul_assoc]; unfold cnl
  rw [← sum_div, sum_add_distrib, sum_comm, sum_comm (s := univ) (t := Ico _ _)]

/-- **Lengths.** -/
theorem bk_len (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hL : 0 < L) (z1 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a)
    (z2 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) (z3 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a)
    {d : Fin H} (hd : 1 ≤ d.1) (hd' : d.1 ≤ 20*(u*b)) :
    ∑ ρ, ∑ r, pr (rowL (Z.C hu hb hH hw m θ ρ) (strL (fitT hH) Zs F)) (fun ω => ((Z.D ρ).f hL r).slot ω = some (3, d)) ≤ itp b (Z.mnod m θ w u b) d + 2*Fintype.card Z.Ed/b^2 + itp b (Z.anod m θ w u b) d +
      Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) := by
  simp only [RowD.load_len]
  rw [sum_add_distrib, bk_str hu hb hH hw ok h0 h1 hs hL z1 z2 z3 hd hd']
  linarith [bk_main hu hb hH hw ok h0 h1 hs hd]

end loads
end LargeTrees.LongChains
