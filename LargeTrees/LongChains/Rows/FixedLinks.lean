import LargeTrees.LongChains.Rows.LinksToFixedLabels
import LargeTrees.LongChains.Stage.SlotLoads

/-!
# Classes 3/4: main rows with links to fixed labels

`conR fx ρ i`: request of the link from the variable `i` of the row `ρ` to the fixed label `fx ρ i`. `Cts`: the fixed labels are outside the window and not at the ends, there are few links in all (`num`) and few to one label (`deg`), and
the ties of the colouring seldom meet them (`tie`). **`tz_count`**: a label and its distance to a fixed label seldom use the same trials. **`bulk_con`**: the main rows with these links form a tame family.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

theorem tz_count {H : ℕ} {e : ℤ} (h1 : 4 ≤ e) (h2 : e + 4 ≤ H) :
    (univ.filter fun x : Fin H => ∃ d : Fin H, ((x.1:ℤ) - e).natAbs = d.1 ∧ ¬ Disjoint (tzN ((0 : Fin 4), x)) (tzN ((0 : Fin 4), d))).card ≤ 12 := by
  rw [← card_map (Fin.valEmbedding.trans (Nat.castEmbedding (R := ℤ)))]
  refine (card_le_card (t := Icc (e/2-2) (e/2+2) ∪ Icc ((H+e)/2-3) ((H+e)/2+3)) fun y hy => ?_).trans ((card_union_le _ _).trans (by simp only [Int.card_Icc]; omega))
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
  obtain ⟨d, hd, h3⟩ := (mem_filter.1 hx).2
  obtain ⟨i, h4, h5⟩ := not_disjoint_iff.1 h3
  have h6 := (mem_filter.1 h4).2; have h7 := (mem_filter.1 h5).2
  have hx2 := x.2; have hd2 := d.2
  dsimp only at h6 h7
  show ((x.1 : ℕ) : ℤ) ∈ _
  rw [mem_union, mem_Icc, mem_Icc]
  unfold ldep at h6 h7
  split_ifs at h6 h7 <;> omega

/-- Request of the link from `i` to a fixed label. -/
def conR {R J₀ : Type} (fx : R → J₀ → Option ℤ) (X : Type) (ρ : R) (i : J₀) : Rq (J₀ ⊕ X) := (fx ρ i).elim .no fun e => .fix (.inl i) none e

/-- **Links to fixed labels.** `z`: weight allowed for one fixed label. -/
structure Cts {R J₀ : Type} [Fintype R] [Fintype J₀] (u b T H : ℕ) (fx : R → J₀ → Option ℤ) (g : Fin H → Option (Fin H)) (p₀ c z : ℝ) : Prop where
  rng : ∀ ρ i e, fx ρ i = some e → (4 ≤ e ∧ e < T) ∨ (T + 20*(u*b) ≤ e ∧ e + 4 ≤ H)
  num : 2*(1/b) * (univ.filter fun p : R × J₀ => ∃ e, fx p.1 p.2 = some e).card ≤ p₀
  deg : ∀ e : ℤ, 2*((univ.filter fun p : R × J₀ => fx p.1 p.2 = some e).card * (c*(2*(c/b)))) ≤ z
  tie : ∀ ρ i e, fx ρ i = some e → (univ.filter fun x : Fin H => ∃ d y : Fin H, ((x.1:ℤ) - e).natAbs = d.1 ∧ g d = some y ∧ ¬ Disjoint (tzN ((0 : Fin 4), x)) (tzN ((0 : Fin 4), y))).card ≤ 1000

section
variable {H u b T : ℕ}

theorem cq_slot {A I : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {n r : ℕ} {c p₀ B : ℝ} {D : Fam P H n r c p₀ B} {S : Type} {v : S → D.J} {fx : D.R → S → Option ℤ} {ρ : D.R} {i : S} {ω : D.J → Fin H} {x : Fin 4 × Fin H} (h : (D.cq v fx ρ i).slot ω = some x) :
    ∃ e, fx ρ i = some e ∧ x.1 = 3 ∧ (((ω (v i)).1:ℤ) - e).natAbs = x.2.1 := by
  unfold Fam.cq at h
  rcases h1 : fx ρ i with _ | e
  · rw [h1] at h; simp [Rq.slot] at h
  · rw [h1] at h
    unfold Rq.slot at h; dsimp only [Option.elim] at h
    split_ifs at h with h2
    have e2 := Option.some.inj h
    subst e2
    exact ⟨e, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **Links to fixed labels for a family with the slots `bkS`.** -/
theorem con_ok {K A : Type} [Fintype A] {P : Tr2 H → Law A} {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} (k : K) {g : Fin H → Option (Fin H)} {tz : Fin 4 × Fin H → Finset (Tr2 H)} (tr : Trl col g tz)
    {n r : ℕ} {c p₀ c' z : ℝ} (D : Fam P H n r c p₀ b) (free : D.Free) {S : Type} [Fintype S] {v : S → D.J} (inj : Function.Injective v) {fx : D.R → S → Option ℤ} (ct : Cts u b T H fx g p₀ c z) (hub : 0 < u*b) (hb : 0 < b) (hH : 20*(u*b) + 2*T = H)
    (hQ : Fintype.card D.Req + Fintype.card S ≤ r) (h56 : 112 ≤ r) (c1 : 1 ≤ c) (hc : 2*c' ≤ c) (sp : ∀ ρ, Spread c' (1/b) (D.p ρ)) (hX : D.X₀ = bkS u b T H) (hav : ∀ x y, D.av x y ↔ col x y = some k)
    (win : ∀ ρ i, pr (D.p ρ) (fun ω => ¬ (T ≤ (ω (v i)).1 ∧ (ω (v i)).1 < T + 20*(u*b))) = 0) (den : ∀ ρ i x, pr (D.p ρ) (fun ω => ω (v i) = x) ≤ 1/b) (cap : ∀ x ∈ D.X₀, D.load x + p₀ ≤ D.px x) :
    D.ConOk v fx tz z ∧ ∀ d : Fin H, T + 20*(u*b) ≤ d.1 → ∑ ρ, ∑ i, pr (D.p ρ) (fun ω => (D.cq v fx ρ i).slot ω = some (3, d)) = 0 := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have s0 : (0:ℝ) ≤ 1/b := by positivity
  have load3 : ∀ x : Fin 4 × Fin H, ∑ ρ, ∑ i, pr (D.p ρ) (fun ω => (D.cq v fx ρ i).slot ω = some x) ≤ p₀ := fun x => by
    have g1 : ∀ ρ i, pr (D.p ρ) (fun ω => (D.cq v fx ρ i).slot ω = some x) ≤ if ∃ e, fx ρ i = some e then (2*(1/b) : ℝ) else 0 := fun ρ i => by
      split_ifs with h2
      · obtain ⟨e, h2⟩ := h2
        have g2 : ∀ y : ℤ, pr (D.p ρ) (fun ω => ((ω (v i)).1:ℤ) = y) ≤ 1/b := fun y => by
          by_cases hy : ∃ x : Fin H, (x.1:ℤ) = y
          · obtain ⟨x, rfl⟩ := hy
            exact (pr_mono fun ω h => Fin.ext (by exact_mod_cast h)).trans (den ρ i x)
          · exact ((congrArg _ (funext fun ω => ch_not fun h => hy ⟨_, h⟩)).trans (constant (D.p ρ) 0)).trans_le ((pr_nn _).trans (den ρ i ⟨0, by omega⟩))
        refine (pr_mono (Q' := fun ω => ((ω (v i)).1:ℤ) = e + x.2.1 ∨ ((ω (v i)).1:ℤ) = e - x.2.1) fun ω h => ?_).trans ((pr_or _ _).trans (by linarith [g2 (e + x.2.1), g2 (e - x.2.1)]))
        obtain ⟨e', h3, -, h4⟩ := cq_slot h
        obtain rfl := Option.some.inj (h2.symm.trans h3)
        omega
      · exact ((congrArg _ (funext fun ω => ch_not fun h => h2 (by obtain ⟨e, h3, -⟩ := cq_slot h; exact ⟨e, h3⟩))).trans (constant (D.p ρ) 0)).le
    refine (sum_le_sum fun ρ _ => sum_le_sum fun i _ => g1 ρ i).trans ?_
    rw [← Fintype.sum_prod_type (f := fun p : D.R × S => if ∃ e, fx p.1 p.2 = some e then (2*(1/b) : ℝ) else 0), ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact ct.num
  have r2 : 12544 ≤ r^2 := le_trans (by norm_num) (Nat.pow_le_pow_left h56 2)
  refine ⟨⟨free, inj, hQ, div_nonneg (by linarith) b0.le, c1, fun x _ => (tr.card x).trans h56, fun t => (card_le_card fun z hz => by simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.2).trans ((tr.few t).trans h56),
      fun x _ => ?_, fun ρ i e he => ?_, fun ρ i e he => ?_, fun x hx => (add_le_add le_rfl (load3 x)).trans (cap x hx), fun ρ i e he => ?_, ct.deg⟩, fun d hd => sum_eq_zero fun ρ _ => sum_eq_zero fun i _ => ?_⟩
  · have h2 := tr.dep x k
    rwa [show (fun ω => ch (D.av x ω)) = fun ω => ch (col x ω = some k) from funext fun ω => congrArg ch (propext (hav x ω))]
  · have := ct.rng ρ i e he; omega
  · -- only the length `20ub` is outside
    have h2 := ct.rng ρ i e he
    refine (pr_mono (Q' := fun ω => fxl (v i) none e ω = 20*(u*b) ∨ ¬ (T ≤ (ω (v i)).1 ∧ (ω (v i)).1 < T + 20*(u*b))) fun ω h => ?_).trans ((pr_or _ _).trans ((add_le_add ((sp ρ).fl_eq _ _ _ _) (win ρ i).le).trans ?_))
    · by_contra h3
      rw [not_or, not_not] at h3
      obtain ⟨h3, h4⟩ := h3
      obtain ⟨x, hx, h5⟩ := h
      unfold Rq.slot at h5; dsimp only at h5
      split_ifs at h5 with h6
      have e2 := Option.some.inj h5
      subst e2
      rw [hX] at hx
      refine hx (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_neg (show ¬ (3 : Fin 4) = 2 by decide)]
      dsimp only
      unfold fxl vl at h3 ⊢; dsimp only at h3 ⊢; omega
    · rw [add_zero, ← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) b0.le
  · -- trials
    have h2 := ct.rng ρ i e he
    have h3 := tz_count (H := H) (e := e) (by omega) (by omega)
    have h4 := ct.tie ρ i e he
    have h0 : ∀ Y : Finset (Fin H), (∀ x ∈ Y, ∃ (k : Fin 4) (d : Fin H), k ≠ 3 ∧ ((x.1:ℤ) - e).natAbs = d.1 ∧ ¬ Disjoint (tz (k, x)) (tz (3, d))) → Y.card ≤ 1012 := by
      intro Y hY
      refine (card_le_card fun x hx => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add h3 h4))
      obtain ⟨k', d, h5, h6, h7⟩ := hY x hx
      obtain ⟨t, h8, h9⟩ := not_disjoint_iff.1 h7
      rw [tr.lab _ h5] at h8
      rw [mem_union, mem_filter, mem_filter]
      rcases tr.len d t h9 with h10 | ⟨y, h10, h11⟩
      · exact .inl ⟨mem_univ _, d, h6, not_disjoint_iff.2 ⟨t, h8, h10⟩⟩
      · exact .inr ⟨mem_univ _, d, y, h6, h10, not_disjoint_iff.2 ⟨t, h8, h11⟩⟩
    have h6 : 2*1012 ≤ r^2 := by omega
    refine le_trans ?_ h6
    refine Nat.mul_le_mul_left 2 (h0 _ fun x hx => ?_)
    simp only [mem_filter, mem_univ, true_and] at hx
    exact hx
  · refine le_antisymm ((pr_mono fun ω h => ?_).trans (win ρ i).le) (pr_nn _)
    obtain ⟨e, h2, -, h3⟩ := cq_slot h
    have h4 := ct.rng ρ i e h2; dsimp only at h3; omega
end

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

section
variable {H u b T m q L : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) w)
  {P₀ P₁ : Law (Fin (20*(u*b)))} {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

omit [Fintype R] [Fintype E₀] in
/-- Values stay in the window. -/
theorem row_win (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (ρ : R) (v : J₀ ⊕ (St × SV q L)) :
    pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => ¬ (T ≤ (ω v).1 ∧ (ω v).1 < T + 20*(u*b))) = 0 := by
  refine le_antisymm ((pr_mono fun ω h => ⟨ω v, rfl, h⟩).trans ((pr_exists _ fun (x : Fin H) ω => ω v = x ∧ ¬ (T ≤ x.1 ∧ x.1 < T + 20*(u*b))).trans (sum_nonpos fun x _ => ?_))) (pr_nn _)
  by_cases hx : T ≤ x.1 ∧ x.1 < T + 20*(u*b)
  · exact ((congrArg _ (funext fun ω => ch_not fun h => h.2 hx)).trans (constant _ _)).le
  · exact (pr_mono fun ω h => h.1).trans (row_out hu hb hH hw ok h0 h1 hs ρ v x hx).le

omit [Fintype R] [Fintype E₀] [Fintype St] [DecidableEq St] in
/-- One value of an unknown is taken with probability at most `1/b`. -/
theorem cen_le (ρ : R) (i : J₀) (x : Fin H) : pr (Z.C hu hb hH hw m θ ρ) (fun ω => ω i = x) ≤ 1/b := by
  unfold Bulk.C
  rw [clus_lab]
  split_ifs
  · exact div_le_div_of_nonneg_right ((mono _ fun _ => ch_le _).trans_eq (constant _ _)) (Nat.cast_nonneg _)
  · positivity

/-- **Main rows with links to fixed labels.** -/
theorem bulk_con {cut : ℕ} {q' : ℝ} {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {a : Fin 4 × Fin H → K → ℝ} (pal : Pal cut q' P base col a) (k : K)
    {g : Fin H → Option (Fin H)} {tz : Fin 4 × Fin H → Finset (Tr2 H)} (tr : Trl col g tz) {fx : R → J₀ → Option ℤ} {z : ℝ}
    {n r : ℕ} {c p₀ : ℝ} (ct : Cts u b T H fx g p₀ c z) (hL : 0 < L) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (z0 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a)
    (p0 : ∀ x, P₀.mass x ≤ 1/b) (p1 : ∀ x, P₁.mass x ≤ 1/b) (hZ : ∀ ω, Zs.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) (hF : ∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω)
    (hinj : ∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → (Z.D ρ).ed e = some ((i, σ), (j, τ)) → (Z.D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')))
    (cls : R → Fin n) (W : Fin n → Fin 4 × Fin H → Prop) (hR : (Fintype.card R : ℝ) ≤ r*b) (hr : 160*u ≤ r) (hc : 10*(2*2^L)^Fintype.card St ≤ c)
    (hQ : Fintype.card J₀ + (Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV q L) + (Fintype.card (SL q L) + 1)))) ≤ r) (h56 : 112 ≤ r) (hT : T ≤ 20*(u*b))
    (a1 : ∀ z ∈ bkS u b T H, a z k ≤ 1) (cap : ∀ z ∈ bkS u b T H, Z.load hu hb hH hw hL m θ Zs F z + p₀ ≤ a z k) (pp : 0 ≤ p₀) :
    ∃ D : Fam P H n r c p₀ b, D.shp = ⟨R, J₀ ⊕ (St × SV q L), RowQ E₀ J₀ St q L ⊕ J₀, fun ρ => Sum.elim ((Z.D ρ).f hL) (conR fx _ ρ)⟩ ∧ (∀ x y, D.av x y → col x y = some k) ∧
      (∀ x, Z.load hu hb hH hw hL m θ Zs F x ≤ D.load x) ∧ (∀ d : Fin H, T + 20*(u*b) ≤ d.1 → D.load (3, d) = 0) ∧ D.X₀ = bkS u b T H ∧ D.W = W ∧ D.Tame z := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have hH' : 20*(u*b) + 2*T = H := by rw [← mul_assoc]; exact hH
  have c1 : (1:ℝ) ≤ (2*2^L)^Fintype.card St := one_le_pow₀ (by have : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num); linarith)
  have lb0 := load_nn' (Z := Z) (Zs := Zs) (F := F) (m := m) (θ := θ) hu hb hH hw hL
  obtain ⟨D, hD⟩ : ∃ D : Fam P H n r c p₀ b, D = bulkFam hu hb hH hw pal k hL ok h0 h1 hs hP₀ z0 p0 p1 hZ hF hinj cls W hR hr hc (by omega) h56 hT (fun z hz => by linarith [cap z hz, lb0 z]) a1 (fun z hz => by linarith [cap z hz]) := ⟨_, rfl⟩
  have key := @con_ok H u b T K A _ P col k g tz tr n r c p₀ ((2*2^L)^Fintype.card St) z (bulkFam hu hb hH hw pal k hL ok h0 h1 hs hP₀ z0 p0 p1 hZ hF hinj cls W hR hr hc (by omega) h56 hT (fun z hz => by linarith [cap z hz, lb0 z]) a1 (fun z hz => by linarith [cap z hz]))
    (fun ρ => (Z.D ρ).f_fix hL) J₀ _ (Sum.inl : J₀ → J₀ ⊕ (St × SV q L)) Sum.inl_injective fx ct (Nat.mul_pos hu hb) hb hH'
    (by
      have g1 : Fintype.card (RowQ E₀ J₀ St q L) ≤ r - Fintype.card J₀ := by
        simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin] using Nat.le_sub_of_add_le' hQ
      show Fintype.card (RowQ E₀ J₀ St q L) + _ ≤ r
      omega) h56 (by linarith) (by linarith)
    (fun ρ => row_spread (L := L) (Z := Z) (m := m) (θ := θ) hu hb hH hw p0 p1 hZ hF ρ) rfl (fun _ _ => Iff.rfl) (fun ρ i => row_win hu hb hH hw ok h0 h1 hs ρ (.inl i)) (fun ρ i x => (rowL_main _ _ fun ω => ω i = x).trans_le (cen_le hu hb hH hw ρ i x)) cap
  refine ⟨Fam.con _ key.1, rfl, fun x y h => h, con_load_ge key.1, fun d hd => ?_, rfl, rfl, con_tame key.1 (by omega) b0⟩
  exact (con_load key.1 _).trans ((congrArg₂ _ (bk_far hu hb hH hw hL ok h0 h1 hs (d := d) (by omega)) (key.2 d hd)).trans (add_zero 0))
end
end LargeTrees.LongChains
