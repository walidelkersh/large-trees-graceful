import LargeTrees.Place.BulkLengths
import LargeTrees.Place.Tiles

/-!
# Loads of tiles

Every load of a tile is an average of the weight over the times that hit the wanted number (`A1`, `A2`), so a bound
for the weight at those times bounds the load (`A1_le`, `A1_ge`, `A2_le`, `A2_ge`).
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

section average
variable {n w p s e x P : ℕ} {g : ℕ → ℝ} {M : ℝ}

/-- One offset. -/
def A1 (n w : ℕ) (g : ℕ → ℝ) (p s e x : ℕ) : ℝ := ∑ k ∈ range n, g k * win e w (p+s*k) x

/-- Two offsets. -/
def win2 (e w P x : ℕ) : ℝ := (∑ i ∈ range w, win e w (P+e*i) x)/w
def A2 (n w : ℕ) (g : ℕ → ℝ) (p s e x : ℕ) : ℝ := ∑ k ∈ range n, g k * win2 e w (p+s*k) x

theorem win_sum (he : 1 ≤ e) : win e w P x = (∑ j ∈ range w, if P + e*j = x then (1:ℝ) else 0)/w := by
  unfold win
  split
  next h =>
    obtain ⟨j, hj, h1⟩ := h
    rw [sum_eq_single_of_mem j (mem_range.2 hj), if_pos h1]
    intro i _ hi
    exact if_neg fun h2 => hi (Nat.eq_of_mul_eq_mul_left he (by omega))
  next h =>
    rw [sum_eq_zero fun j hj => if_neg fun h1 => h ⟨j, mem_range.1 hj, h1⟩, zero_div]

theorem A1_eq (he : 1 ≤ e) :
    A1 n w g p s e x = (∑ j ∈ range w, ∑ k ∈ range n, if p + s*k + e*j = x then g k else 0)/w := by
  unfold A1
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [win_sum he, mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by rw [mul_ite, mul_one, mul_zero]

theorem A1_le (hw : 0 < w) (hs : 1 ≤ s) (he : 1 ≤ e) (hse : s ∣ e) (hM : 0 ≤ M)
    (h : ∀ k < n, ∀ j < w, p + s*k + e*j = x → g k ≤ M) : A1 n w g p s e x ≤ if x % s = p % s then M else 0 := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  obtain ⟨r, rfl⟩ := hse
  rw [A1_eq he, div_le_iff₀ hw']
  have key (j) (hj : j ∈ range w) : ∑ k ∈ range n, (if p + s*k + s*r*j = x then g k else 0) ≤
      if x % s = p % s then M else 0 := by
    by_cases h1 : ∃ k ∈ range n, p + s*k + s*r*j = x
    · obtain ⟨k, hk, h1⟩ := h1
      rw [sum_eq_single_of_mem k hk, if_pos h1, if_pos]
      · exact h k (mem_range.1 hk) j (mem_range.1 hj) h1
      · rw [← h1, mul_assoc, add_assoc, ← mul_add, Nat.add_mul_mod_self_left]
      · intro i _ hi
        exact if_neg fun h2 => hi (Nat.eq_of_mul_eq_mul_left hs (by omega))
    · push_neg at h1
      rw [sum_eq_zero fun k hk => if_neg (h1 k hk)]
      split
      exacts [hM, le_rfl]
  refine (sum_le_sum key).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem A1_ge (hw : 0 < w) (he : 1 ≤ e) (hg : ∀ k, 0 ≤ g k)
    (h : ∀ j < w, ∃ k < n, p + s*k + e*j = x ∧ M ≤ g k) : M ≤ A1 n w g p s e x := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  rw [A1_eq he, le_div_iff₀ hw']
  have key (j) (hj : j ∈ range w) : M ≤ ∑ k ∈ range n, (if p + s*k + e*j = x then g k else 0) := by
    obtain ⟨k, hk, h1, h2⟩ := h j (mem_range.1 hj)
    refine h2.trans ?_
    have h3 := single_le_sum (f:=fun k => if p + s*k + e*j = x then g k else 0)
      (fun i _ => by dsimp only; split; exacts [hg i, le_rfl]) (mem_range.2 hk)
    simpa only [if_pos h1] using h3
  refine le_trans (le_of_eq ?_) (sum_le_sum key)
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem A2_eq : A2 n w g p s e x = (∑ i ∈ range w, A1 n w g (p+e*i) s e x)/w := by
  unfold A2 A1 win2
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show p + s*k + e*i = p + e*i + s*k by ring]

theorem A2_le (hw : 0 < w) (hs : 1 ≤ s) (he : 1 ≤ e) (hse : s ∣ e) (hM : 0 ≤ M)
    (h : ∀ k < n, ∀ i < w, ∀ j < w, p + s*k + e*i + e*j = x → g k ≤ M) :
    A2 n w g p s e x ≤ if x % s = p % s then M else 0 := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  rw [A2_eq, div_le_iff₀ hw']
  have key (i) (hi : i ∈ range w) : A1 n w g (p+e*i) s e x ≤ if x % s = p % s then M else 0 := by
    have h1 := A1_le (n:=n) (p:=p+e*i) (x:=x) (g:=g) hw hs he hse hM fun k hk j hj h2 =>
      h k hk i (mem_range.1 hi) j hj (by omega)
    obtain ⟨r, hr⟩ := hse
    rwa [show (p+e*i) % s = p % s by rw [hr, mul_assoc, Nat.add_mul_mod_self_left]] at h1
  refine (sum_le_sum key).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem A2_ge (hw : 0 < w) (he : 1 ≤ e) (hg : ∀ k, 0 ≤ g k)
    (h : ∀ i < w, ∀ j < w, ∃ k < n, p + s*k + e*i + e*j = x ∧ M ≤ g k) : M ≤ A2 n w g p s e x := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  rw [A2_eq, le_div_iff₀ hw']
  have key (i) (hi : i ∈ range w) : M ≤ A1 n w g (p+e*i) s e x := A1_ge hw he hg fun j hj => by
    obtain ⟨k, hk, h1, h2⟩ := h i (mem_range.1 hi) j hj
    exact ⟨k, hk, by omega, h2⟩
  refine le_trans (le_of_eq ?_) (sum_le_sum key)
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- Reflection at `m`. -/
theorem win_refl {m : ℕ} (hP : P + e*(w-1) ≤ m) (hx : x ≤ m) : win e w (m - e*(w-1) - P) x = win e w P (m-x) := by
  have key {j : ℕ} (hj : j < w) : e*(w-1) = e*j + e*(w-1-j) := by
    rw [← Nat.mul_add]; congr 1; omega
  unfold win
  congr 1
  refine propext ⟨fun ⟨j, hj, h6⟩ => ⟨w-1-j, by omega, ?_⟩, fun ⟨j, hj, h6⟩ => ⟨w-1-j, by omega, ?_⟩⟩
  · have := key hj; omega
  · have := key hj; omega

/-- Offsets in both directions. -/
theorem card_dp (o : Bool) (he : 1 ≤ e) (Q : Fin w → Prop) [DecidablePred Q] (hQ : ∀ j, Q j ↔ dp w o e P j = x) :
    ((univ.filter Q).card : ℝ)/w = win e w P x := by
  unfold win
  split
  next h =>
    obtain ⟨j, hj, h1⟩ := h
    have h2 : (univ.filter Q).card = 1 := by
      refine (congrArg card (?_ : _ = {(⟨if o then j else w-1-j, by split <;> omega⟩ : Fin w)})).trans (card_singleton _)
      ext i
      have hi := i.isLt
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, hQ]
      unfold dp
      constructor
      · intro h3
        have h4 : (if o then i.val else w-1-i.val) = j := Nat.eq_of_mul_eq_mul_left he (by omega)
        cases o
        · simp only [Bool.false_eq_true, if_false] at h4 ⊢; omega
        · simp only [if_true] at h4 ⊢; exact h4
      · intro h3
        have h4 : (if o then i.val else w-1-i.val) = j := by
          cases o
          · simp only [Bool.false_eq_true, if_false] at h3 ⊢; omega
          · simp only [if_true] at h3 ⊢; exact h3
        rw [h4]; exact h1
    rw [h2, Nat.cast_one]
  next h =>
    have h2 : (univ.filter Q).card = 0 := by
      refine (congrArg card (?_ : _ = ∅)).trans card_empty
      refine eq_empty_of_forall_not_mem fun i hi => h ⟨if o then i.val else w-1-i.val, ?_, (hQ i).1 (mem_filter.1 hi).2⟩
      have := i.isLt
      split <;> omega
    rw [h2, Nat.cast_zero, zero_div]

variable {B : Type} [Fintype B] [DecidableEq B] (hw : 0 < w)

theorem prob_dp (o : Bool) (he : 1 ≤ e) (v : B) :
    prob (offs B w hw) (fun X => dp w o e P (X v) = x) = win e w P x := by
  rw [prob_offs hw v fun j => dp w o e P j = x]
  convert card_dp (w:=w) (P:=P) (x:=x) o he (fun j => dp w o e P j = x) fun _ => Iff.rfl

theorem prob_dp2 (o o' : Bool) (he : 1 ≤ e) {u v : B} (huv : u ≠ v) {P' : ℕ} :
    prob (offs B w hw) (fun X => dp w o e P (X u) + dp w o' e P' (X v) = x) = win2 e w (P+P') x := by
  rw [prob_pair hw huv fun i j => dp w o e P i + dp w o' e P' j = x]
  unfold win2
  congr 1
  have h1 (i : Fin w) : ((univ.filter fun j : Fin w => dp w o e P i + dp w o' e P' j = x).card : ℝ)/w =
      win e w (P+P'+e*(if o then i.val else w-1-i.val)) x := by
    convert card_dp (w:=w) (P:=P+P'+e*(if o then i.val else w-1-i.val)) (x:=x) o' he
      (fun j => dp w o e P i + dp w o' e P' j = x) fun j => by unfold dp; omega
  have h2 : ∑ i ∈ range w, win e w (P+P'+e*(if o then i else w-1-i)) x = ∑ i ∈ range w, win e w (P+P'+e*i) x := by
    cases o
    · simp only [Bool.false_eq_true, if_false]
      exact sum_range_reflect (fun i => win e w (P+P'+e*i) x) w
    · simp only [if_true]
  rw [← h2, ← Fin.sum_univ_eq_sum_range (fun i => win e w (P+P'+e*(if o then i else w-1-i)) x) w]
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (h1 i)
  congr
end average

namespace Tiles
variable {m n H w : ℕ} {Cx Tx V : Type} {R : Tiles m Cx Tx V} [Fintype Cx] [DecidableEq Cx] [Fintype Tx] {E : Env m H}
  {L r A₀ J₀ s₀ hm : ℕ}

omit [DecidableEq Cx] in
/-- **Label loads of tiles.** -/
theorem Good.LV_eq (h : R.Good E w L r A₀ J₀ s₀ hm) (Q : Fin (m+1) → Prop) {x : ℕ} (hx : x ≤ m) :
    (E.fam w (R.part n w)).LV Q x = (∑ c, ∑ τ, ∑ v ∈ (R.A τ).filter (fun v => Q (R.e c v)),
      A1 n w (R.g τ) (R.p τ v) (R.s τ v) (R.st τ) (atd m (R.lf τ v) x))/Fintype.card Cx := by
  unfold Fam.LV
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun τ _ => ?_
  have h1 (U : Fin n) : (R.part n w).φ (c, τ) U * ∑ u ∈ ((R.part n w).Z (c, τ)).filter Q,
      win (R.st τ) w ((R.part n w).P (c, τ) U u) x =
      ∑ v ∈ (R.A τ).filter (fun v => Q (R.e c v)),
        R.g τ U * win (R.st τ) w (R.p τ v + R.s τ v*U) (atd m (R.lf τ v) x)/Fintype.card Cx := by
    show R.g τ U/Fintype.card Cx * ∑ u ∈ ((R.A τ).image (R.e c)).filter Q, _ = _
    by_cases hg : R.g τ U = 0
    · rw [hg, zero_div, zero_mul]
      exact (sum_eq_zero fun v _ => by rw [zero_mul, zero_div]).symm
    rw [filter_image, sum_image fun v _ v' _ he => h.inj c he, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have hv := (mem_filter.1 hv).1
    have h2 : win (R.st τ) w ((R.part n w).P (c, τ) U (R.e c v)) x =
        win (R.st τ) w (R.at' τ v U) (atd m (R.lf τ v) x) := by
      have h3 : (R.part n w).P (c, τ) U (R.e c v) =
          if R.lf τ v then R.at' τ v U else m - R.st τ*(w-1) - R.at' τ v U := by
        show ∑ v' ∈ (R.A τ).filter (fun v' => R.e c v' = R.e c v), _ = _
        rw [show (R.A τ).filter (fun v' => R.e c v' = R.e c v) = {v} by
          ext v'
          rw [mem_filter, mem_singleton]
          exact ⟨fun h2 => h.inj _ h2.2, fun h2 => by rw [h2]; exact ⟨hv, rfl⟩⟩, sum_singleton]
      rw [h3]
      unfold atd
      cases hl : R.lf τ v
      · simp only [Bool.false_eq_true, if_false]
        have h4 := h.rng _ _ hg v hv
        have h5 := h.hm
        refine win_refl ?_ hx
        have h6 : R.st τ*(w-1) ≤ R.st τ*w := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        omega
      · simp only [if_true]
    rw [h2]
    unfold at'
    ring
  refine (sum_congr rfl fun U _ => h1 U).trans ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun v _ => ?_
  unfold A1
  rw [← Fin.sum_univ_eq_sum_range (fun k => R.g τ k * win (R.st τ) w (R.p τ v + R.s τ v*k) (atd m (R.lf τ v) x)) n, sum_div]

/-- **Length loads of tiles.** -/
theorem Good.LD_eq (h : R.Good E w L r A₀ J₀ s₀ hm) {d : ℕ} (hd : d ≤ m) :
    (E.fam w (R.part n w)).LD h.hw (E.fam w (R.part n w)).new d = (∑ c, ∑ τ,
      (∑ f ∈ R.Ed.filter (fun f => f.1 ∈ R.A τ ∧ f.2 ∈ R.A τ),
          A2 n w (R.g τ) (R.p τ f.1 + R.p τ f.2) (R.s τ f.1 + R.s τ f.2) (R.st τ) (m-d) +
        ∑ v ∈ R.A τ, ∑ y ∈ E.nbs (R.e c v),
          A1 n w (R.g τ) (R.p τ v + (E.f₀ y).val) (R.s τ v) (R.st τ) (m-d)))/Fintype.card Cx := by
  unfold Fam.LD
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun τ _ => ?_
  have hst := h.hst τ
  have h1 (U : Fin n) : (R.part n w).φ (c, τ) U * ∑ a ∈ (E.fam w (R.part n w)).new (c, τ),
      prob (offs (Fin (m+1)) w h.hw) (fun X => (E.fam w (R.part n w)).len (c, τ) U X a = d) =
      (∑ f ∈ R.Ed.filter (fun f => f.1 ∈ R.A τ ∧ f.2 ∈ R.A τ),
          R.g τ U * win2 (R.st τ) w (R.p τ f.1 + R.p τ f.2 + (R.s τ f.1 + R.s τ f.2)*U) (m-d) +
        ∑ v ∈ R.A τ, ∑ y ∈ E.nbs (R.e c v),
          R.g τ U * win (R.st τ) w (R.p τ v + (E.f₀ y).val + R.s τ v*U) (m-d))/Fintype.card Cx := by
    show R.g τ U/Fintype.card Cx * _ = _
    by_cases hg : R.g τ U = 0
    · simp only [hg, zero_div, zero_mul, sum_const_zero, add_zero]
    rw [sum_new (F:=E.fam w (R.part n w)) (i:=(c, τ)) (h.disj (n:=n) (c, τ))]
    have e1 : ∑ a ∈ internal E.G ((R.part n w).Z (c, τ)),
        prob (offs (Fin (m+1)) w h.hw) (fun X => (E.fam w (R.part n w)).len (c, τ) U X a = d) =
        ∑ f ∈ R.Ed.filter (fun f => f.1 ∈ R.A τ ∧ f.2 ∈ R.A τ),
          win2 (R.st τ) w (R.p τ f.1 + R.p τ f.2 + (R.s τ f.1 + R.s τ f.2)*U) (m-d) := by
      rw [h.internal_eq (c, τ), sum_image fun f hf f' hf' he =>
        h.edge_inj c (mem_filter.1 hf).1 (mem_filter.1 hf').1 he]
      refine sum_congr rfl fun f hf => ?_
      obtain ⟨h2, h3, h4⟩ := mem_filter.1 hf
      have h5 : R.e c f.1 ≠ R.e c f.2 := fun h5 => by
        have h6 := h.inj c h5
        have h7 := h.opp τ f h2 h3 h4
        rw [h6] at h7
        exact h7 rfl
      have h6 := prob_dp2 h.hw (P:=R.at' τ f.1 U) (P':=R.at' τ f.2 U) (x:=m-d) (R.lf τ f.1) (R.lf τ f.2) hst.1 h5
      rw [show R.p τ f.1 + R.p τ f.2 + (R.s τ f.1 + R.s τ f.2)*U = R.at' τ f.1 U + R.at' τ f.2 U by unfold at'; ring,
        ← h6]
      congr 1
      funext X
      have h7 := h.len_in (z:=(c, τ)) hg X h2 h3 h4
      dsimp only at h7
      exact propext ⟨fun h8 => by omega, fun h8 => by omega⟩
    have e2 : ∑ u ∈ (R.part n w).Z (c, τ), ∑ y ∈ E.Y₀.filter (E.G.Adj u),
        prob (offs (Fin (m+1)) w h.hw) (fun X => (E.fam w (R.part n w)).len (c, τ) U X s(u, y) = d) =
        ∑ v ∈ R.A τ, ∑ y ∈ E.nbs (R.e c v), win (R.st τ) w (R.p τ v + (E.f₀ y).val + R.s τ v*U) (m-d) := by
      show ∑ u ∈ (R.A τ).image (R.e c), _ = _
      rw [sum_image fun v _ v' _ he => h.inj c he]
      refine sum_congr rfl fun v hv => sum_congr rfl fun y hy => ?_
      obtain ⟨hy, ha⟩ := mem_filter.1 hy
      have h6 := prob_dp h.hw (P:=R.at' τ v U + (E.f₀ y).val) (x:=m-d) (R.lf τ v) hst.1 (R.e c v)
      rw [show R.p τ v + (E.f₀ y).val + R.s τ v*U = R.at' τ v U + (E.f₀ y).val by unfold at'; ring, ← h6]
      congr 1
      funext X
      have h7 := h.len_ct (z:=(c, τ)) hg X hv hy ha
      dsimp only at h7
      unfold dp at h7 ⊢
      exact propext ⟨fun h8 => by omega, fun h8 => by omega⟩
    show R.g τ U/Fintype.card Cx * (∑ a ∈ internal E.G ((R.part n w).Z (c, τ)),
        prob (offs (Fin (m+1)) w h.hw) (fun X => (E.fam w (R.part n w)).len (c, τ) U X a = d) +
      ∑ u ∈ (R.part n w).Z (c, τ), ∑ y ∈ E.Y₀.filter (E.G.Adj u),
        prob (offs (Fin (m+1)) w h.hw) (fun X => (E.fam w (R.part n w)).len (c, τ) U X s(u, y) = d)) = _
    rw [e1, e2]
    simp only [← mul_sum]
    ring
  refine (sum_congr rfl fun U _ => h1 U).trans ?_
  rw [← sum_div, sum_add_distrib]
  congr 2
  · rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    unfold A2
    exact Fin.sum_univ_eq_sum_range (fun k => R.g τ k *
      win2 (R.st τ) w (R.p τ f.1 + R.p τ f.2 + (R.s τ f.1 + R.s τ f.2)*k) (m-d)) n
  · rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    unfold A1
    exact Fin.sum_univ_eq_sum_range (fun k => R.g τ k * win (R.st τ) w (R.p τ v + (E.f₀ y).val + R.s τ v*k) (m-d)) n

end Tiles
end LargeTrees.Place
