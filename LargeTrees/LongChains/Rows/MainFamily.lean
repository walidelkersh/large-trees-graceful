import LargeTrees.LongChains.Colouring.RowFamilies
import LargeTrees.LongChains.Rows.MainRowLoads

/-!
# Classes 3/4: the main rows as a family

`bkS`: slots of the main rows (lengths up to `20ub + T`: those above `20ub` are for links to labels outside the window, `bk_far`). **`bk_supp`**: a request hits another slot with probability `O(1/b)` (middle labels as gadget centres, lengths `0` and `20ub`). **`bulkFam`**: the main rows with fitting strings form a family for
`place_one`, as soon as the loads are at most the allotment.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- Slots of the main rows. -/
def bkS (u b T H : ℕ) : Finset (Fin 4 × Fin H) := univ.filter fun z =>
  if z.1 = 0 then T ≤ z.2.1 ∧ z.2.1 < T + 20*(u*b) else if z.1 = 1 then (T < z.2.1 ∧ z.2.1 < T + 20*(u*b)) ∧ Val H z.2 else if z.1 = 2 then T + 9*(u*b) ≤ z.2.1 ∧ z.2.1 ≤ T + 11*(u*b) else (1 ≤ z.2.1 ∧ z.2.1 ≠ 20*(u*b)) ∧ z.2.1 < 20*(u*b) + T

theorem bkS_card {u b T : ℕ} (hub : 0 < u*b) (hT : T ≤ 20*(u*b)) (H : ℕ) : (bkS u b T H).card ≤ 160*u*b := by
  have h1 : ((univ : Finset (Fin H)).filter fun x : Fin H => x.1 < 20*(u*b) + T).card ≤ 40*(u*b) := by
    rw [← card_map Fin.valEmbedding]
    refine (card_le_card (t := range (20*(u*b) + T)) fun x hx => ?_).trans (by rw [card_range]; omega)
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    have := (mem_filter.1 hy).2
    exact mem_range.2 this
  refine (card_le_card (t := (univ : Finset (Fin 4)) ×ˢ (univ : Finset (Fin H)).filter fun x : Fin H => x.1 < 20*(u*b) + T) fun z hz => mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩).trans ?_
  · have := (mem_filter.1 hz).2
    split_ifs at this <;> omega
  · rw [card_product, card_univ, Fintype.card_fin]
    calc 4 * _ ≤ 4*(40*(u*b)) := Nat.mul_le_mul_left _ h1
      _ = 160*u*b := by ring

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

/-- A law whose variables stay in the window gives no length above `20ub`. -/
theorem far_zero {J : Type} [Fintype J] [DecidableEq J] {H T M : ℕ} (hH : M + 2*T = H) {p : Law (J → Fin H)} (h : ∀ v (x : Fin H), ¬ (T ≤ x.1 ∧ x.1 < T + M) → pr p (fun ω => ω v = x) = 0) (r : Rq J) (hf : ∀ i σ e, r = .fix i σ e → T ≤ e ∧ e ≤ T + M) {d : Fin H} (hd : M < d.1) :
    pr p (fun ω => r.slot ω = some (3, d)) = 0 := by
  have h2 : pr p (fun ω => ∃ z : J × Fin H, ω z.1 = z.2 ∧ ¬ (T ≤ z.2.1 ∧ z.2.1 < T + M)) = 0 := by
    refine le_antisymm ((pr_exists p fun (z : J × Fin H) ω => ω z.1 = z.2 ∧ ¬ (T ≤ z.2.1 ∧ z.2.1 < T + M)).trans (sum_nonpos fun z _ => ?_)) (pr_nn _)
    by_cases hz : T ≤ z.2.1 ∧ z.2.1 < T + M
    · refine le_of_eq ((congrArg _ (funext fun ω => ch_not fun h' => h'.2 hz)).trans (constant _ _))
    · exact (pr_mono fun ω h' => h'.1).trans (h _ _ hz).le
  refine le_antisymm ((pr_mono fun ω hω => ?_).trans h2.le) (pr_nn _)
  by_contra hc
  push_neg at hc
  have w : ∀ v, T ≤ (ω v).1 ∧ (ω v).1 < T + M := fun v => hc (v, ω v) rfl
  have rg : ∀ σ v, (T:ℤ) ≤ vl H σ (ω v) ∧ vl H σ (ω v) ≤ T + M := fun σ v => by
    have := w v; rcases σ with _ | _ | _ <;> unfold vl <;> dsimp only <;> omega
  rcases r with _ | ⟨c, v⟩ | ⟨i, j, σ, τ⟩ | ⟨i, σ, e⟩
  · exact absurd hω (by simp [Rq.slot])
  · have h3 := congrArg Prod.fst (Option.some.inj hω)
    have := congrArg Fin.val h3; have := c.2; simp at *; omega
  · have h4 : ln i j σ τ ω = d.1 := by
      unfold Rq.slot at hω; dsimp only at hω
      by_cases h' : ln i j σ τ ω < H
      · rw [dif_pos h'] at hω; exact congrArg Fin.val (Prod.mk.inj (Option.some.inj hω)).2
      · rw [dif_neg h'] at hω; exact absurd hω (by simp)
    have h5 := rg σ i; have h6 := rg τ j
    unfold ln at h4; omega
  · have h4 : fxl i σ e ω = d.1 := by
      unfold Rq.slot at hω; dsimp only at hω
      by_cases h' : fxl i σ e ω < H
      · rw [dif_pos h'] at hω; exact congrArg Fin.val (Prod.mk.inj (Option.some.inj hω)).2
      · rw [dif_neg h'] at hω; exact absurd hω (by simp)
    have h5 := rg σ i; have h6 := hf i σ e rfl
    unfold fxl at h4; omega

section
variable {H u b T m q L : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) w)
  {P₀ P₁ : Law (Fin (20*(u*b)))} {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

/-- Law of a main row. -/
def Bulk.row (Z : Bulk R J₀ E₀ St) (L m : ℕ) (θ : ℝ) (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))) (ρ : R) : Law (J₀ ⊕ (St × SV q L) → Fin H) :=
  rowL (Z.C hu hb hH hw m θ ρ) (strL (fitT hH) Zs F)

/-- Load of a slot by all main rows. -/
def Bulk.load (Z : Bulk R J₀ E₀ St) (hL : 0 < L) (m : ℕ) (θ : ℝ) (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))) (z : Fin 4 × Fin H) : ℝ :=
  ∑ ρ, ∑ r, pr (Z.row hu hb hH hw L m θ Zs F ρ) fun ω => ((Z.D ρ).f hL r).slot ω = some z

omit [Fintype R] [Fintype E₀] in
theorem row_spread (h0 : ∀ x, P₀.mass x ≤ 1/b) (h1 : ∀ x, P₁.mass x ≤ 1/b) (hZ : ∀ ω, Zs.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) (hF : ∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω) (ρ : R) :
    Spread ((2*2^L)^Fintype.card St) (1/b) (Z.row hu hb hH hw L m θ Zs F ρ) := by
  have s0 : (0:ℝ) ≤ 1/b := by positivity
  have off_inj' : Function.Injective (strOff (fitT hH)) := off_inj (fitT hH)
  have hY : Spread (2*2^L) (1/b) (strL (L := L) (fitT hH) Zs F) := by
    have h2 := ((seg_spread hu hb q h0 h1 hZ).push s0 off_inj').glue (Spread.glues (S := Fin L) (fun _ => (win_spread hu hb hF).push s0 off_inj') zero_le_two)
    rwa [Fintype.card_fin] at h2
  have h3 := rowL_spread (St := St) (clus_spread (m := m) (θ := θ) hb (by omega : 0 < 20*u) hH hw (Z.β ρ) (Z.h ρ) (Z.κ ρ)) hY
  rwa [one_mul] at h3

omit [Fintype R] [Fintype E₀] in
theorem row_out (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (ρ : R) (v : J₀ ⊕ (St × SV q L)) (x : Fin H) (hx : ¬ (T ≤ x.1 ∧ x.1 < T + 20*(u*b))) :
    pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => ω v = x) = 0 := by
  rcases v with i | ⟨s, v⟩
  · exact (rowL_main _ _ fun ω => ω i = x).trans (bk_out hu hb hH hw ok h0 h1 hs ρ i x hx)
  · refine (rowL_str _ _ s fun ω => ω v = x).trans ?_
    have h2 := strL_lab (L := L) (fitT hH) Zs F x
    rw [if_neg hx] at h2
    exact (sum_eq_zero_iff_of_nonneg fun v _ => pr_nn _).1 h2 v (mem_univ _)
end
/-- Slots that are hit rarely instead of never. -/
def rare (M T H : ℕ) : Finset (Fin 4 × Fin H) := univ.filter fun z => (z.1 = 1 ∧ (¬ Val H z.2 ∨ z.2.1 = T)) ∨ (z.1 = 3 ∧ (z.2.1 = 0 ∨ z.2.1 = M))

theorem rare_card (M T H : ℕ) : (rare M T H).card ≤ 5 := by
  let S : Finset (Fin 4 × ℕ) := {(1, T), (1, 0), (1, H/2), (3, 0), (3, M)}
  refine le_trans (card_le_card_of_injOn (fun z : Fin 4 × Fin H => (z.1, z.2.1)) (t := S) (fun z hz => ?_) fun z _ z' _ h => ?_) ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_four))
  · obtain ⟨a, x, hx⟩ := z
    have h2 := (mem_filter.1 (mem_coe.1 hz)).2
    dsimp only at h2
    refine mem_coe.2 ?_
    simp only [S, mem_insert, mem_singleton, Prod.mk.injEq]
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have : x = T ∨ x = 0 ∨ x = H/2 := by unfold Val at h4; omega
      rcases this with h | h | h
      · exact .inl ⟨h3, h⟩
      · exact .inr (.inl ⟨h3, h⟩)
      · exact .inr (.inr (.inl ⟨h3, h⟩))
    · rcases h4 with h | h
      · exact .inr (.inr (.inr (.inl ⟨h3, h⟩)))
      · exact .inr (.inr (.inr (.inr ⟨h3, h⟩)))
  · have h2 := Prod.mk.inj h
    exact Prod.ext h2.1 (Fin.ext h2.2)

section
variable {H u b T m q L : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) w)
  {P₀ P₁ : Law (Fin (20*(u*b)))} {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

omit [Fintype R] [Fintype E₀] in
/-- Slots outside `bkS` and `rare` are never hit. -/
theorem bk_never (hL : 0 < L) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (z0 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a)
    (ρ : R) (r : RowQ E₀ J₀ St q L) {z : Fin 4 × Fin H} (hz : z ∉ bkS u b T H) (hz' : z ∉ rare (20*(u*b)) T H) : pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => ((Z.D ρ).f hL r).slot ω = some z) = 0 := by
  have hz1 : ¬ _ := fun h => hz (mem_filter.2 ⟨mem_univ _, h⟩)
  have hz2 : ¬ _ := fun h => hz' (mem_filter.2 ⟨mem_univ _, h⟩)
  have out := row_out (L := L) (q := q) (Zs := Zs) (F := F) hu hb hH hw ok h0 h1 hs ρ
  obtain ⟨a, x⟩ := z
  dsimp only at hz1 hz2
  rcases hr : (Z.D ρ).f hL r with _ | ⟨c, v⟩ | ⟨i, j, σ, τ⟩ | ⟨i, σ, e⟩
  · exact pr_no _ _
  · refine (pr_lab _ _ _ _).trans ?_
    by_cases hc : c.castSucc = a
    swap
    · exact (congrArg (· * _) (ch_not hc)).trans (zero_mul _)
    subst hc
    refine (congrArg _ ?_).trans (mul_zero _)
    dsimp only
    fin_cases c
    · refine out v x fun h => hz1 ?_
      rw [if_pos (by decide)]; exact h
    · refine out v x fun h => ?_
      by_cases hv : Val H x ∧ x.1 ≠ T
      · refine hz1 ?_; rw [if_neg (by decide), if_pos (by decide)]; exact ⟨⟨by omega, h.2⟩, hv.1⟩
      · exact hz2 (.inl ⟨rfl, by by_cases h5 : Val H x; exacts [.inr (not_not.1 fun h6 => hv ⟨h5, h6⟩), .inl h5]⟩)
    · have hr' : (Z.D ρ).f hL r = .lab 2 v := hr
      have hk := (Z.D ρ).f_lab hL hr'
      subst hk
      rcases v with i | ⟨s, v⟩
      · have h3 : labQ ((Z.D ρ).cla i) (J := J₀ ⊕ (St × SV q L)) (.inl i) = .lab 2 (.inl i) := hr'
        rcases h4 : (Z.D ρ).cla i with _ | c'
        · rw [h4] at h3; cases h3
        · rw [h4] at h3; injection h3 with h5; exact absurd (h5 ▸ h4) (ok.c2 ρ i)
      · have h3 : strQ hL ((Z.D ρ).an s) s (.inl v) = .lab 2 (.inr (s, v)) := hr'
        have hv : v = .inl 0 := by
          rcases h4 : (Z.D ρ).an s with _ | v'
          · rw [h4] at h3; cases h3
          · rw [h4] at h3
            injection h3 with h5
            exact by_contra fun h6 => absurd ((if_neg h6).symm.trans h5 : (0 : Fin 3) = 2) (by decide)
        subst hv
        refine (rowL_str _ _ s fun ω => ω (.inl 0) = x).trans ((strL_seg (fitT hH) Zs F fun a => a 0 = x).trans ?_)
        have e : pr Zs (fun a => strOff (fitT hH) (a 0) = x) = mean Zs fun a => (fun y : ℕ => ch (T + y = x.1)) (a 0) := by
          unfold pr; refine congrArg _ (funext fun a => ?_)
          simp only [strOff, Fin.ext_iff]
        refine e.trans ((z0 fun y => ch (T + y = x.1)).trans ?_)
        unfold mean
        refine sum_eq_zero fun a _ => ?_
        by_cases ha : P₀.mass a = 0
        · rw [ha, zero_mul]
        have h7 := hP₀ a ha
        refine (congrArg _ (ch_not fun h8 => hz1 ?_)).trans (mul_zero _)
        rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; omega
  · by_cases ha : a = 3
    swap
    · refine (pr_len _ _ _ _ _ _).trans ((congrArg (· * _) (ch_not ha)).trans (zero_mul _))
    subst ha
    refine far_zero (M := 20*(u*b)) (T := T) (by rw [← mul_assoc]; exact hH) (fun v x hx => out v x hx) _ (fun _ _ _ h => by cases h) ?_
    have h2 : ¬ ((1 ≤ x.1 ∧ x.1 ≠ 20*(u*b)) ∧ x.1 < 20*(u*b) + T) := fun h => hz1 (by rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact h)
    have h3 : ¬ (x.1 = 0 ∨ x.1 = 20*(u*b)) := fun h => hz2 (.inr ⟨rfl, h⟩)
    omega
  · exact absurd hr ((Z.D ρ).f_fix hL _ _ _ _)

/-- Main rows have no length above `20ub`. -/
theorem bk_far (hL : 0 < L) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) {d : Fin H} (hd : 20*(u*b) < d.1) : Z.load hu hb hH hw hL m θ Zs F (3, d) = 0 :=
  sum_eq_zero fun ρ _ => sum_eq_zero fun _ _ => far_zero (M := 20*(u*b)) (T := T) (by rw [← mul_assoc]; exact hH) (fun v x hx => row_out hu hb hH hw ok h0 h1 hs ρ v x hx) _ (fun _ _ _ h => absurd h ((Z.D ρ).f_fix hL _ _ _ _)) hd

omit [Fintype R] [Fintype E₀] in
/-- **Other slots are hit rarely.** -/
theorem bk_supp (hL : 0 < L) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (z0 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a)
    {c : ℝ} (ρ : R) (hsp : Spread c (1/b) (Z.row hu hb hH hw L m θ Zs F ρ)) (hi : Rq.Indep ((Z.D ρ).f (q := q) hL)) (r : RowQ E₀ J₀ St q L) :
    pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => ∃ x ∉ bkS u b T H, ((Z.D ρ).f hL r).slot ω = some x) ≤ 10*c/b := by
  have s0 : (0:ℝ) ≤ 1/b := by positivity
  refine (pr_exists _ fun x ω => x ∉ bkS u b T H ∧ ((Z.D ρ).f hL r).slot ω = some x).trans ?_
  have h2 : ∀ x, pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => x ∉ bkS u b T H ∧ ((Z.D ρ).f hL r).slot ω = some x) ≤ if x ∈ rare (20*(u*b)) T H then c*(2*(1/b)) else 0 := fun x => by
    split_ifs with hx
    · exact (pr_mono fun ω h => h.2).trans (Spread.one s0 hsp hi r x)
    · by_cases hx' : x ∈ bkS u b T H
      · exact ((congrArg _ (funext fun ω => ch_not fun h => h.1 hx')).trans (constant _ _)).le
      · exact (pr_mono fun ω h => h.2).trans (bk_never hu hb hH hw hL ok h0 h1 hs hP₀ z0 ρ r hx' hx).le
  refine (sum_le_sum fun x _ => h2 x).trans ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have c0 : 0 ≤ c*(2*(1/b:ℝ)) := mul_nonneg hsp.1 (by positivity)
  have h3 : ((rare (20*(u*b)) T H).card : ℝ) ≤ 5 := by exact_mod_cast rare_card _ _ _
  refine (mul_le_mul_of_nonneg_right h3 c0).trans_eq ?_
  ring

/-- **The main rows as a family.** -/
def bulkFam {cut : ℕ} {q' : ℝ} {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {a : Fin 4 × Fin H → K → ℝ} (pal : Pal cut q' P base col a) (k : K)
    {n r : ℕ} {c p₀ : ℝ} (hL : 0 < L) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (z0 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a)
    (p0 : ∀ x, P₀.mass x ≤ 1/b) (p1 : ∀ x, P₁.mass x ≤ 1/b) (hZ : ∀ ω, Zs.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) (hF : ∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω)
    (hinj : ∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → (Z.D ρ).ed e = some ((i, σ), (j, τ)) → (Z.D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')))
    (cls : R → Fin n) (W : Fin n → Fin 4 × Fin H → Prop) (hR : (Fintype.card R : ℝ) ≤ r*b) (hr : 160*u ≤ r) (hc : 10*(2*2^L)^Fintype.card St ≤ c)
    (hQ : Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV q L) + (Fintype.card (SL q L) + 1))) ≤ r) (h56 : 112 ≤ r) (hT : T ≤ 20*(u*b))
    (a0 : ∀ z ∈ bkS u b T H, p₀ ≤ a z k) (a1 : ∀ z ∈ bkS u b T H, a z k ≤ 1) (cap : ∀ z ∈ bkS u b T H, Z.load hu hb hH hw hL m θ Zs F z ≤ a z k) : Fam P H n r c p₀ b := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have c1 : (1:ℝ) ≤ (2*2^L)^Fintype.card St := one_le_pow₀ (by have : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num); linarith)
  have sp := row_spread (L := L) (Z := Z) (m := m) (θ := θ) hu hb hH hw p0 p1 hZ hF
  have ne : ∀ ρ e i j σ τ, (Z.D ρ).ed e = some ((i, σ), (j, τ)) → i ≠ j := fun ρ e i j σ τ h => (ok.ed ρ e i j σ τ h).1
  exact rowFam pal k R Z.D hL (Z.C hu hb hH hw m θ) (strL (fitT hH) Zs F) cls W (bkS u b T H) hR
    (by
      have h2 : ((bkS u b T H).card : ℝ) ≤ ((160*u*b : ℕ) : ℝ) := by exact_mod_cast bkS_card (Nat.mul_pos hu hb) hT H
      refine h2.trans ?_
      have h3 : ((160*u : ℕ) : ℝ) ≤ r := by exact_mod_cast hr
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right h3 b0.le)
    hQ h56 a0 a1 ne hinj (fun ρ => (sp ρ).mono (by linarith) (div_le_div_of_nonneg_right (by linarith) b0.le))
    (fun ρ s => (bk_supp hu hb hH hw hL ok h0 h1 hs hP₀ z0 ρ (sp ρ) ((Z.D ρ).indep hL (ne ρ) (hinj ρ)) s).trans (div_le_div_of_nonneg_right hc b0.le)) cap
end
end LargeTrees.LongChains
