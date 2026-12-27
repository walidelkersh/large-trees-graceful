import LargeTrees.LongChains.Rows.MainRowWithStrings

/-!
# Classes 3/4: loads of the strings inside a main row

The string law `strL` in the row `rowL`: label of the free end (`str_first`), all edges of a string (`str_edges`), the edge to the main variable (`str_anchor`).
`cnl` = load of an edge at a uniform end: `2(M-d)/M^2` between two uniform ends (`cnl_un`), at most `2 c` if the other label has atoms at most `c`, `0` beyond the support.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

theorem cnl_un {M d : ℕ} (hd : d ≤ M) : cnl M (fun _ => 1/(M:ℝ)) d = 2*((M:ℝ)-d)/M^2 := by
  unfold cnl
  rw [sum_const, sum_const, card_range, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hd]
  rcases Nat.eq_zero_or_pos M with rfl | h
  · simp
  · field_simp; ring

theorem cnl_congr {M d : ℕ} {π π' : ℕ → ℝ} (h : ∀ y < M, π y = π' y) : cnl M π d = cnl M π' d := by
  unfold cnl
  rw [sum_congr rfl fun y hy => h y (by have := mem_range.1 hy; omega), sum_congr rfl fun y hy => h y (mem_Ico.1 hy).2]

section string
variable {u b : ℕ} (hu : 0 < u) (hb : 0 < b) {q L T H : ℕ} (hT : T + 20*(u*b) ≤ H) {P₀ P₁ : Law (Fin (20*(u*b)))}
  {Z : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

theorem off_at {r : ℕ} (p : Law (Fin r → Fin (20*(u*b)))) (j : Fin r) (x : Fin H) : pr p (fun a => strOff hT (a j) = x) = if T ≤ x.1 ∧ x.1 < T + 20*(u*b) then mean p (fun a => ch ((a j : ℕ) = x - T)) else 0 := by
  unfold pr
  by_cases h : T ≤ x.1 ∧ x.1 < T + 20*(u*b)
  · rw [if_pos h]
    refine congrArg _ (funext fun a => ?_)
    have : strOff hT (a j) = x ↔ (a j : ℕ) = x - T := by rw [Fin.ext_iff]; show T + (a j).1 = x.1 ↔ _; omega
    simp only [this]
  · rw [if_neg h, ← constant p 0]
    refine congrArg _ (funext fun a => ch_not fun e => h ?_)
    have h1 : T + (a j).1 = x.1 := congrArg Fin.val e
    have := (a j).2; omega

/-- Label of the free end. -/
theorem str_first (h0 : ∀ f : ℕ → ℝ, mean Z (fun ω => f (ω 0)) = mean P₀ fun a => f a) (x : Fin H) :
    pr (strL (L := L) hT Z F) (fun ω => ω (.inl 0) = x) = if T ≤ x.1 ∧ x.1 < T + 20*(u*b) then mean P₀ (fun a => ch ((a:ℕ) = x - T)) else 0 := by
  rw [strL_seg hT Z F fun a => a 0 = x, off_at hT Z 0 x, h0 fun a => ch (a = x - T)]

theorem off_out {r : ℕ} (p : Law (Fin r → Fin (20*(u*b)))) (j : Fin r) (x : Fin H) (h : ¬ (T ≤ x.1 ∧ x.1 < T + 20*(u*b))) : pr (push (fun a j => strOff hT (a j)) p) (fun ω => ω j = x) = 0 := by
  rw [pr_push, off_at, if_neg h]

theorem off_shift {r : ℕ} (p : Law (Fin r → Fin (20*(u*b)))) (j : Fin r) (y : ℕ) : pr (push (fun a j => strOff hT (a j)) p) (fun ω => (ω j : ℕ) = T + y) = mean p fun a => ch ((a j : ℕ) = y) := by
  rw [pr_push]; unfold pr
  refine congrArg _ (funext fun a => ?_)
  have : (strOff hT (a j) : ℕ) = T + y ↔ (a j : ℕ) = y := by show T + (a j).1 = _ ↔ _; omega
  simp only [this]

theorem un_at {y : ℕ} (hy : y < 20*(u*b)) : mean (un hu hb) (fun a => ch ((a:ℕ) = y)) = 1/(20*(u*b) : ℕ) := by
  unfold un
  rw [mean_unif _ fun a => ch (a = y), sum_eq_single y (fun a _ h => ch_not h) (fun h => absurd (mem_range.2 hy) h), ch_of rfl]

/-- The edge between two pieces of a string. -/
theorem conn_push {r r' : ℕ} (p : Law (Fin r → Fin (20*(u*b)))) (j : Fin r) (F : Law (Fin r' → Fin (20*(u*b)))) (e : Fin r') (h2 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω e)) = mean (un hu hb) fun a => f a) {d : ℕ} (hd : 1 ≤ d) :
    mean (push (fun a j => strOff hT (a j)) p) (fun a => mean (push (fun a j => strOff hT (a j)) F) fun a' => ch (((a j : ℤ) - (a' e : ℤ)).natAbs = d)) =
      cnl (20*(u*b)) (fun y => mean p fun a => ch ((a j : ℕ) = y)) d := by
  have := conn_len hu hb hT (push (fun a j => strOff hT (a j)) p) j (fun x hx => by rw [off_out hT p j x hx]) F e h2 hd
  simp only [off_shift hT p j] at this
  rw [← this]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_push]
  refine congrArg _ (funext fun a' => ?_)
  rw [← Int.natAbs_neg, neg_sub]

/-- Edge between the segment and a window, for arbitrary laws. -/
theorem glue_first {X J J' : Type} [Fintype X] [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] (p : Law (J → X)) (p' : Law (J' → X)) (j : J) (i : Fin L) (e : J') (f : X → X → ℝ) :
    mean (glue p (glues fun _ : Fin L => p')) (fun ω => f (ω (.inl j)) (ω (.inr (i, e)))) = mean p fun a => mean p' fun a' => f (a j) (a' e) := by
  rw [mean_glue_lr p (glues fun _ : Fin L => p') j (i, e) f]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_glues]
  exact mean_coord (fun _ : Fin L => p') i fun a' => f (a j) (a' e)

/-- Edge between two windows, for arbitrary laws. -/
theorem glue_next {X J J' : Type} [Fintype X] [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] (p : Law (J → X)) (p' : Law (J' → X)) {i i' : Fin L} (hi : i ≠ i') (e e' : J') (f : X → X → ℝ) :
    mean (glue p (glues fun _ : Fin L => p')) (fun ω => f (ω (.inr (i, e))) (ω (.inr (i', e')))) = mean p' fun a => mean p' fun a' => f (a e) (a' e') := by
  have h : mean (glue p (glues fun _ : Fin L => p')) (fun ω => f (ω (.inr (i, e))) (ω (.inr (i', e')))) = mean (glues fun _ : Fin L => p') fun ω => f (ω (i, e)) (ω (i', e')) := by
    rw [mean_glue]
    show ∑ z : (J → X) × (Fin L × J' → X), p.mass z.1 * (glues fun _ : Fin L => p').mass z.2 * f (z.2 (i, e)) (z.2 (i', e')) = ∑ b, (glues fun _ : Fin L => p').mass b * f (b (i, e)) (b (i', e'))
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    show ∑ a, p.mass a * (glues fun _ : Fin L => p').mass b * f (b (i, e)) (b (i', e')) = _
    rw [← sum_mul, ← sum_mul, p.total, one_mul]
  rw [h]; exact mean_glues_ne (fun _ : Fin L => p') hi e e' f

theorem str_c0 {H : ℕ} (p : Law (Fin (q+13+1) → Fin H)) (p' : Law (Fin (0+13+1) → Fin H)) (i : Fin L) (h : i.1 = 0) (d : ℕ) :
    pr (glue p (glues fun _ : Fin L => p')) (fun ω => ln (lo (.inr i : SL q L)) (hi (.inr i : SL q L)) none none ω = d) = mean p fun a => mean p' fun a' => ch (((a (Fin.last _) : ℤ) - (a' 0 : ℤ)).natAbs = d) := by
  have : lo (.inr i : SL q L) = .inl (Fin.last _) := by unfold lo; dsimp only; rw [dif_pos h]
  rw [this]
  exact glue_first p p' (Fin.last _) i 0 fun x y : Fin H => ch (((x : ℤ) - (y : ℤ)).natAbs = d)

theorem str_c1 {H : ℕ} (p : Law (Fin (q+13+1) → Fin H)) (p' : Law (Fin (0+13+1) → Fin H)) (i : Fin L) (h : ¬ i.1 = 0) (d : ℕ) :
    pr (glue p (glues fun _ : Fin L => p')) (fun ω => ln (lo (.inr i : SL q L)) (hi (.inr i : SL q L)) none none ω = d) = mean p' fun a => mean p' fun a' => ch (((a (Fin.last _) : ℤ) - (a' 0 : ℤ)).natAbs = d) := by
  have : lo (.inr i : SL q L) = .inr (⟨i.1-1, by omega⟩, Fin.last _) := by unfold lo; dsimp only; rw [dif_neg h]
  rw [this]
  exact glue_next p p' (i := ⟨i.1-1, by omega⟩) (i' := i) (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) (Fin.last _) 0 fun x y : Fin H => ch (((x : ℤ) - (y : ℤ)).natAbs = d)

set_option maxHeartbeats 1000000 in
/-- **All edges of a string.** -/
theorem str_edges (hL : 0 < L) (h1 : ∀ f : ℕ → ℝ, mean Z (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a) (h2 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a)
    (h3 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 20*(u*b)) :
    ∑ r : SL q L, pr (strL hT Z F) (fun ω => ln (lo r) (hi r) none none ω = d) =
      lenOf Z d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2)) := by
  have conn {r : ℕ} (p : Law (Fin r → Fin (20*(u*b)))) (j : Fin r) := conn_push hu hb hT p j F (0 : Fin (0+13+1)) h2 hd
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (strL_len hT Z F d) ?_
  have e (i : Fin L) : pr (strL hT Z F) (fun ω => ln (lo (.inr i : SL q L)) (hi (.inr i : SL q L)) none none ω = d) =
      if i.1 = 0 then cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d else 2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2 := by
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0]
      unfold strL
      rw [str_c0 _ _ i hi0 d, conn Z (Fin.last _)]
      exact cnl_congr fun y _ => h1 fun a => ch (a = y)
    · rw [if_neg hi0]
      unfold strL
      rw [str_c1 _ _ i hi0 d, conn F (Fin.last _), ← cnl_un hd']
      exact cnl_congr fun y hy => (h3 fun a => ch (a = y)).trans (un_at hu hb hy)
  rw [sum_congr rfl fun i _ => e i, sum_ite, sum_const, sum_const]
  have c1 : (univ.filter fun i : Fin L => i.1 = 0).card = 1 := card_eq_one.2 ⟨⟨0, hL⟩, by ext i; simp [Fin.ext_iff]⟩
  have c2 := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin L))) fun i => i.1 = 0
  rw [c1, card_univ, Fintype.card_fin] at c2
  have c3 : ((univ.filter fun i : Fin L => ¬ i.1 = 0).card : ℝ) = L - 1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast (by omega : _ + 1 = L)
  rw [c1, one_smul, nsmul_eq_mul, c3]

/-- **The edge from a string to its main variable.** -/
theorem str_anchor (hL : 0 < L) {J : Type} [Fintype J] [DecidableEq J] (C : Law (J → Fin H)) (v : J) (hv : ∀ x : Fin H, ¬ (T ≤ x.1 ∧ x.1 < T + 20*(u*b)) → pr C (fun ω => ω v = x) = 0)
    (h3 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) {d : ℕ} (hd : 1 ≤ d) :
    mean C (fun ω => mean (strL (q := q) hT Z F) fun a => ch (((a (lstV hL) : ℤ) - (ω v : ℤ)).natAbs = d)) = cnl (20*(u*b)) (fun y => pr C fun ω => (ω v : ℕ) = T + y) d := by
  rw [← conn_len hu hb hT C v hv F (Fin.last _) h3 hd]
  refine congrArg _ (funext fun ω => ?_)
  exact strL_win hT Z F ⟨L-1, by omega⟩ fun a => ((a (Fin.last _) : ℤ) - (ω v : ℤ)).natAbs = d

end string
end LargeTrees.LongChains
