import LargeTrees.LongChains.Class4.LongLengthSupply
import LargeTrees.LongChains.Hubs.Labelling
import LargeTrees.LongChains.Hubs.MainRowLoads
import LargeTrees.LongChains.Supply.AllLongLengths

/-!
# Class 4: supply of the long lengths with hub links

`lnT_ge`, `links_ge`: a hub link loads every length between `16ub` and `20ub` at least like its node (`pl_lo`). `hub_sum`: main rows with links and bundles have the load of the target of `Z.ph`. `low4C`, `fe4C`: supply at small deficits by paths and contacts, for any trials.
**`fl4h`**: supply of the late deficits with hubs.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Place
open scoped Classical

section
variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]
variable {H u b T m q L Kh oN : ℕ} {θ Bw ω : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx : R → J₀ → Option ℤ}
  (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H)

variable (hw : BaseW (20*u) w) {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

omit [Fintype R] [Fintype E₀] in
/-- Links of one variable, from below. -/
theorem lnT_ge (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w Bw ω) (hb' : Hbs oN Z u b T H gb eHub fx) (d : Fin H) (ρ : R) (i : J₀) (h : (∃ e, fx ρ i = some e) ∨ ∃ a, gb ρ i = some a) (hd : d.1 ≤ eLk H T gb eHub fx ρ i) (hdH : eLk H T gb eHub fx ρ i < H + d.1) :
    den (20*u) m θ w b T (Z.κ ρ i) (bLk Z.β T gb eHub fx ρ i) (eLk H T gb eHub fx ρ i - d.1) ≤ lnT hu hb hH hw Z L m θ Zs F gb eHub fx d ρ i := by
  have g2 := (eLk_rng (by rw [← mul_assoc]; exact hH) hb' h).2
  obtain ⟨E, hE⟩ : ∃ E, E = eLk H T gb eHub fx ρ i := ⟨_, rfl⟩
  rw [← hE] at hdH
  have hx : E - d.1 < H := by omega
  have d2 := d.2
  have ub0 : (0:ℤ) ≤ ((u*b : ℕ) : ℤ) := Int.natCast_nonneg _
  unfold lnT
  rcases h1' : fx ρ i with _ | e
  · obtain ⟨a, ha⟩ : ∃ a, gb ρ i = some a := h.resolve_left fun ⟨e, he⟩ => by rw [h1'] at he; cases he
    have cs := eLk_big (by rw [← mul_assoc]; exact hH) hb' ha
    rw [← hE] at g2 hd cs ⊢
    refine le_trans ?_ (le_add_of_nonneg_left (pr_nn _))
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = if eHub a < T then H - 1 - (E - d.1) else E - d.1 := ⟨_, rfl⟩
    have hYH : Y < H := by rw [hY]; split_ifs <;> omega
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun p : Fin Kh × Fin H => if hubDist (eHub p.1) p.2 = d.1 then pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => gb ρ i = some p.1 ∧ ω (.inl i) = p.2) else 0)
      (fun p _ => by dsimp only; split_ifs; exacts [pr_nn _, le_rfl]) (mem_univ (a, ⟨Y, hYH⟩)))
    dsimp only
    rcases cs with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · rw [if_neg (by omega)] at hY
      rw [if_pos (by unfold hubDist; dsimp only; omega), bu_eq hu hb hH hw ok h0 h1 hs, if_pos ha, c4]
      exact congrArg (den (20*u) m θ w b T (Z.κ ρ i) (Z.β ρ i)) hY.symm
    · rw [if_pos c2] at hY
      rw [if_pos (by unfold hubDist; dsimp only; omega), bu_eq hu hb hH hw ok h0 h1 hs, if_pos ha, c4]
      exact (den_flip (by omega) hb hH h0 h1 hs _ _ (show E - d.1 + Y + 1 = H by omega)).symm
  · have cs := eLk_fx (by rw [← mul_assoc]; exact hH) hb' h1'
    rw [← hE] at g2 hd cs ⊢
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun p _ => by split_ifs; exacts [pr_nn _, le_rfl]))
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = if e < T then H - 1 - (E - d.1) else E - d.1 := ⟨_, rfl⟩
    have hYH : Y < H := by rw [hY]; split_ifs <;> omega
    have e1 : pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => ω (.inl i) = ⟨Y, hYH⟩) = den (20*u) m θ w b T (Z.κ ρ i) (bLk Z.β T gb eHub fx ρ i) (E - d.1) := by
      refine (rowL_main _ _ fun ω => ω i = _).trans ((bk_den hu hb hH hw ok h0 h1 hs ρ i _).trans ?_)
      rcases cs with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
      · rw [if_neg (by omega)] at hY; rw [c4]; exact congrArg (den (20*u) m θ w b T (Z.κ ρ i) (Z.β ρ i)) hY
      · rw [if_pos c2] at hY; rw [c4]; exact den_flip (by omega) hb hH h0 h1 hs _ _ (show E - d.1 + Y + 1 = H by omega)
    refine e1.ge.trans (pr_mono fun ω h3 => ?_)
    unfold conR; rw [h1']
    have e2 : fxl (Sum.inl i : J₀ ⊕ (St × SV q L)) none e ω = d.1 := by
      show (((ω (.inl i)).1:ℤ) - e).natAbs = d.1
      rw [h3]; dsimp only
      rcases cs with cs | cs
      · rw [if_neg (by omega)] at hY; omega
      · rw [if_pos cs.2.1] at hY; omega
    show (if h : fxl (Sum.inl i : J₀ ⊕ (St × SV q L)) none e ω < H then some ((3 : Fin 4), (⟨_, h⟩ : Fin H)) else none) = some (3, d)
    rw [dif_pos (by rw [e2]; exact d.2)]; exact congrArg some (Prod.ext rfl (Fin.ext e2))

/-- Stripping the labels does not change the lengths. -/
theorem strip_len (hL : 0 < L) (d : Fin H) : Z.load hu hb hH hw hL m θ Zs F (3, d) ≤ (Z.strip gb).load hu hb hH hw hL m θ Zs F (3, d) := by
  unfold Bulk.load
  refine sum_le_sum fun ρ _ => sum_le_sum fun r _ => ?_
  rcases r with i | r
  · refine (le_of_eq ?_ : pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => (labQ ((Z.D ρ).cla i) (.inl i)).slot ω = some (3, d)) ≤ 0).trans (pr_nn _)
    refine (congrArg _ (funext fun ω => ch_not fun h => ?_)).trans (constant _ 0)
    rcases ho : (Z.D ρ).cla i with _ | c <;> rw [ho] at h
    · cases h
    · have h2 : c.1 = 3 := congrArg (fun z : Fin 4 × Fin H => z.1.1) (Option.some.inj h)
      omega
  · rcases r with e | ⟨s, r⟩ <;> exact le_rfl

/-- Load of a long length by rows, links and bundles. -/
def Bulk.hl (Z : Bulk R J₀ E₀ St) (hL : 0 < L) (m : ℕ) (θ : ℝ) (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))) (gb : R → J₀ → Option (Fin Kh)) (eHub : Fin Kh → ℤ) (fx : R → J₀ → Option ℤ) (d : ℕ) : ℝ :=
  if h : d < H then Z.lm hu hb hH hw hL m θ Zs F gb fx (3, ⟨d, h⟩) + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) (3, ⟨d, h⟩) else 0
end

section
variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]
variable {H u b T m q L Kh oN : ℕ} {θ Bw ω X₀ X₁ pε : ℝ} {Z : Bulk R J₀ E₀ St} {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx : R → J₀ → Option ℤ} {P₁ : Law (Fin (20*(u*b)))}
  {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁))

omit [Fintype E₀] in
/-- **Hub links against the extra edges, from below.** -/
theorem links_ge (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (x0 : 12 ≤ X₀) (x1 : X₀ < X₁) (hW : 0 < tw (20*u) X₀ X₁) (hT : T + oN ≤ 3*b) (hb' : Hbs oN Z u b T H gb eHub fx)
    (x4 : X₁ ≤ 16*u) (err : Fintype.card (HLk gb fx) * plE (20*u) m X₀ X₁ Bw ω / b ≤ pε) (d : Fin H) (d1 : 16*(u*b) < d.1) (d2 : d.1 < 20*(u*b)) :
    itp b (fun D => (∑ h : HLk gb fx, pl (20*u) m θ X₀ X₁ (Z.κ h.1.1 h.1.2) (bLk Z.β T gb eHub fx h.1.1 h.1.2) D) / b) d ≤ Z.lk hu hb hH hw L m θ Zs F fx (3, d) + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) (3, d) + pε := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have e20 : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  rw [lnT_sum, ← Fintype.sum_prod_type (f := fun p : R × J₀ => lnT hu hb hH hw Z L m θ Zs F gb eHub fx d p.1 p.2),
    sum_sub (fun p : R × J₀ => (∃ e, fx p.1 p.2 = some e) ∨ ∃ a, gb p.1 p.2 = some a) (fun p => lnT hu hb hH hw Z L m θ Zs F gb eHub fx d p.1 p.2) fun p hp => lnT_no hu hb hH hw ok h0 h1 hs d p.1 p.2 hp]
  have h2 := sum_le_sum (s := (univ : Finset (HLk gb fx))) (f := fun h => itp b (pl (20*u) m θ X₀ X₁ (Z.κ h.1.1 h.1.2) (bLk Z.β T gb eHub fx h.1.1 h.1.2)) d / b - plE (20*u) m X₀ X₁ Bw ω / b) (g := fun h => lnT hu hb hH hw Z L m θ Zs F gb eHub fx d h.1.1 h.1.2) fun h _ => by
    obtain ⟨g1, g2⟩ := eLk_rng (by omega) hb' h.2
    have ub : b ≤ u*b := Nat.le_mul_of_pos_left b hu
    dsimp only; rw [← sub_div]
    refine (pl_lo h0 h1 hs hw (by omega) x0 x1 hW hb (hb'.k3 h) (bLk Z.β T gb eHub fx h.1.1 h.1.2) (e := eLk H T gb eHub fx h.1.1 h.1.2) (by omega) (Nat.sub_add_cancel (by omega)) (by omega) ?_ ?_).trans (lnT_ge hu hb hH hw ok h0 h1 hs hb' d h.1.1 h.1.2 h.2 (by omega) (by omega))
    · have g4 : (4*u+4)*b = 4*(u*b) + 4*b := by ring
      have g3 : (eLk H T gb eHub fx h.1.1 h.1.2 - d.1 - T)/b < 4*u+4 := (Nat.div_lt_iff_lt_mul hb).2 (by omega)
      omega
    · refine le_trans (Nat.ceil_le.2 (by exact_mod_cast x4) : ⌈X₁⌉₊ ≤ 16*u) ((Nat.le_div_iff_mul_le hb).2 ?_)
      rw [mul_assoc]; exact d1.le
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc] at h2
  rw [itp_fsum]; linarith

/-- **Rows, links and bundles have the load of the target.** -/
theorem hub_sum (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (hL : 0 < L) (hT : 0 < T) (x0 : 12 ≤ X₀) (x1 : X₀ < X₁) (hW : 0 < tw (20*u) X₀ X₁) (hT3 : T + oN ≤ 3*b) (hb' : Hbs oN Z u b T H gb eHub fx) {i₀ i₁ : J₀} {e₀ : E₀}
    (x4 : X₁ ≤ 16*u) (err : Fintype.card (HLk gb fx) * plE (20*u) m X₀ X₁ Bw ω / b ≤ pε) (z1 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a)
    (z2 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) (z3 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) {ε ζ : ℝ}
    (tgt : ∀ d < 20*(u*b), 16*(u*b) < d → itp b (Z.ndH u b T m θ X₀ X₁ gb eHub fx) d + itp b ((Z.ph (HLk gb fx) i₀ i₁ e₀).anod m θ (baseW (20*u) X₀ X₁) u b) d +
        Fintype.card (Z.ph (HLk gb fx) i₀ i₁ e₀).An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) = itp b (tgn (20*u) X₀ X₁ ε ζ) d) :
    0 ≤ pε ∧ (∀ d, 0 ≤ Z.hl hu hb hH hw hL m θ Zs F gb eHub fx d + pε) ∧ ∀ S ⊆ Ioo (16*(u*b)) (20*(u*b)), ∑ d ∈ S, itp b (tgn (20*u) X₀ X₁ ε ζ) d - (40*u+4)*Fintype.card Z.Ed/b ≤ ∑ d ∈ S, (Z.hl hu hb hH hw hL m θ Zs F gb eHub fx d + pε) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have pe0 : 0 ≤ pε := le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (plE_nn h0 hs x0 x1 hW)) b0.le) err
  have bu0 (p) := bu_nn (Z := Z) (gb := gb) (L := L) (m := m) (θ := θ) (Zs := Zs) (F := F) hu hb hH hw p
  refine ⟨pe0, fun d => ?_, fun S hS => ?_⟩
  · unfold Bulk.hl; split_ifs
    · exact add_nonneg (add_nonneg (lm_nn hu hb hH hw hL _) (blS_nn bu0 _)) pe0
    · linarith
  have g1 := bk_len_ge (Z := Z) hu hb hH hw ok h0 h1 hs hL hT z1 z2 z3 (S := S) fun d hd => by have := mem_Ioo.1 (hS hd); exact mem_Icc.2 (by omega)
  have g2 : ∑ d ∈ S, itp b (tgn (20*u) X₀ X₁ ε ζ) d = ∑ d ∈ S, (itp b (Z.mnod m θ (baseW (20*u) X₀ X₁) u b) d + itp b (Z.anod m θ (baseW (20*u) X₀ X₁) u b) d +
        Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2)))) + ∑ d ∈ S, itp b (fun D => (∑ h : HLk gb fx, pl (20*u) m θ X₀ X₁ (Z.κ h.1.1 h.1.2) (bLk Z.β T gb eHub fx h.1.1 h.1.2) D) / b) d := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have h2 := mem_Ioo.1 (hS hd)
    rw [← tgt d h2.2 h2.1, ph_An, show (Z.ph (HLk gb fx) i₀ i₁ e₀).anod m θ (baseW (20*u) X₀ X₁) u b = Z.anod m θ (baseW (20*u) X₀ X₁) u b from funext fun D => ph_anod D,
      show Z.ndH u b T m θ X₀ X₁ gb eHub fx = fun D => Z.mnod m θ (baseW (20*u) X₀ X₁) u b D + (∑ h : HLk gb fx, pl (20*u) m θ X₀ X₁ (Z.κ h.1.1 h.1.2) (bLk Z.β T gb eHub fx h.1.1 h.1.2) D) / b from rfl, itp_add]
    ring
  have g3 : (∑ d ∈ S, if h : d < H then Z.load hu hb hH hw hL m θ Zs F (3, ⟨d, h⟩) else 0) + ∑ d ∈ S, itp b (fun D => (∑ h : HLk gb fx, pl (20*u) m θ X₀ X₁ (Z.κ h.1.1 h.1.2) (bLk Z.β T gb eHub fx h.1.1 h.1.2) D) / b) d ≤ ∑ d ∈ S, (Z.hl hu hb hH hw hL m θ Zs F gb eHub fx d + pε) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have h2 := mem_Ioo.1 (hS hd)
    have h4 : 20*u*b = 20*(u*b) := mul_assoc _ _ _
    have h3 : d < H := by omega
    unfold Bulk.hl; rw [dif_pos h3, dif_pos h3]
    have h4 := links_ge (Zs := Zs) (F := F) (L := L) hu hb hH hw ok h0 h1 hs x0 x1 hW hT3 hb' x4 err ⟨d, h3⟩ h2.1 h2.2
    have h5 := strip_len (Z := Z) (gb := gb) (m := m) (θ := θ) (Zs := Zs) (F := F) hu hb hH hw hL ⟨d, h3⟩
    unfold Bulk.lm; dsimp only at h4; linarith
  rw [g2]; linarith
end

/-- **Supply of the long lengths** for any load `ld` of the main rows. -/
theorem supply_gen {H u b : ℕ} (hb : 0 < b) {X₀ X₁ ε ζ κ E : ℝ} {ld : ℕ → ℝ} (l0 : ∀ d, 0 ≤ ld d) (g0 : ∀ S ⊆ Ioo (16*(u*b)) (20*(u*b)), ∑ d ∈ S, itp b (tgn (20*u) X₀ X₁ ε ζ) d - E ≤ ∑ d ∈ S, ld d)
    (hε : ε + ζ ≤ 1) (bd : ℕ → ℝ) {lo hi : ℕ} (hhi : hi + 16*(u*b) ≤ H) (hb1 : ∀ k, lo < k → k < hi → H - k < 20*(u*b) → ζ * itp b (uwE (20*u) X₀ X₁) (H-k) - κ ≤ bd (H-k)) (hb2 : ∀ k, lo < k → k < hi → 20*(u*b) ≤ H - k → ζ - κ ≤ bd (H-k)) :
    (ζ - κ) * (Ioo lo hi).card - E ≤ ∑ k ∈ Ioo lo hi, (bd (H-k) + ld (H-k)) := by
  obtain ⟨S, hS⟩ : ∃ S, S = (Ioo lo hi).filter fun k => H - k < 20*(u*b) := ⟨_, rfl⟩
  have mS {k} : k ∈ S ↔ (lo < k ∧ k < hi) ∧ H - k < 20*(u*b) := by rw [hS, mem_filter, mem_Ioo]
  have inj : Set.InjOn (fun k => H - k) (S : Set ℕ) := fun k hk k' hk' e => by
    have := mS.1 (mem_coe.1 hk); have := mS.1 (mem_coe.1 hk'); dsimp only at e; omega
  have g2 := g0 (S.image fun k => H - k) fun d hd => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hd
    have := mS.1 hk; exact mem_Ioo.2 (by omega)
  rw [sum_image inj, sum_image inj] at g2
  have g3 : ∑ k ∈ S, ld (H-k) ≤ ∑ k ∈ Ioo lo hi, ld (H-k) := sum_le_sum_of_subset_of_nonneg (hS ▸ filter_subset _ _) fun k _ _ => l0 _
  have g4 : (ζ - κ) * (Ioo lo hi).card ≤ ∑ k ∈ Ioo lo hi, (bd (H-k) + if k ∈ S then itp b (tgn (20*u) X₀ X₁ ε ζ) (H-k) else 0) := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun k hk => ?_
    have hk := mem_Ioo.1 hk
    split_ifs with h
    · have h2 := (mS.1 h).2
      have h3 := tgn_uwE (N := 20*u) hb (X₀ := X₀) (X₁ := X₁) hε (H-k)
      have h4 := hb1 k hk.1 hk.2 h2
      linarith
    · have h2 : 20*(u*b) ≤ H - k := not_lt.1 fun h2 => h (mS.2 ⟨hk, h2⟩)
      have := hb2 k hk.1 hk.2 h2; linarith
  rw [sum_add_distrib] at g4 ⊢
  have g5 : ∑ k ∈ Ioo lo hi, (if k ∈ S then itp b (tgn (20*u) X₀ X₁ ε ζ) (H-k) else 0) = ∑ k ∈ S, itp b (tgn (20*u) X₀ X₁ ε ζ) (H-k) := by
    rw [← sum_filter]; congr 1; ext k; rw [mem_filter, hS, mem_filter]; tauto
  rw [g5] at g4
  linarith

section
variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] {B : Bun J E} {H U I σ : ℕ} {Q : ℕ → ℕ} {η : ℕ → ℝ} {n r : ℕ} {c p₀ b : ℝ} {I₀ Ω : Type} [Fintype I₀] [DecidableEq I₀] [Fintype Ω] {P : I₀ → Law Ω}
omit [DecidableEq J] in
theorem dld_bdC {D : Fam P H n r c p₀ b} {j : ℕ} (hD : ∀ x, D.load (3, x) = B.loadS U Q η I σ j (3, x)) (hI : I + 2*σ = H) {x : ℕ} (h1 : 2*σ < x) (h2 : x ≤ H) :
    dldC D x = ∑ e, be1 U Q η (B.a (B.l e)) (B.a (B.r e)) j (dfc I (B.σ e) (B.τ e) false (H-x)) (dfc I (B.σ e) (B.τ e) true (H-x)) := by
  unfold dldC
  rw [dif_pos ⟨by omega, h2⟩, hD, loadS_len, dif_pos (show H - x < I by omega), load_c3]
end

variable {I₀ R J₀ E₀ St J E : Type} [Fintype I₀] [DecidableEq I₀] [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] [Fintype J] [DecidableEq J] [Fintype E] {Z : Bulk R J₀ E₀ St} {B : Bun J E} {u b T I σ Ic σc H m q L U A mJ Kh oN : ℕ} {Qf : ℕ → ℕ} {kf : ℕ → ℝ} {θ Bw ω X₀ X₁ : ℝ}
  {P₁ : Law (Fin (20*(u*b)))} {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))} {hu : 0 < u} {hb : 0 < b} {hH : 20*u*b + 2*T = H} {hw : BaseW (20*u) (baseW (20*u) X₀ X₁)}
  {n r : ℕ} {c p₀ : ℝ} {Bf : Option (Fin mJ) → ℝ} {Bg : Fin mJ → ℝ} {Ω : Type} [Fintype Ω] {P : I₀ → Law Ω} {D : ∀ k, Fam P H n r c p₀ (Bf k)} {C : ∀ j, Fam P H n r c p₀ (Bg j)} {tg : Fin H → Option (Fin H)}

omit [DecidableEq J] in
theorem bd_lowC (nu : LowNum u b T I σ H U A mJ Qf X₀ X₁) (ok : B.Ok A) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (k0 : ∀ j, 0 ≤ kf j) (hD : ∀ j x, (D (some j)).load (3, x) = B.loadS U Qf (eta U (bn kf X₀ X₁ U b)) I σ j (3, x))
    {x : ℕ} (hx : 2*σ + 4*(A*(Qf 0 + 1)) ≤ x) (hx' : x ≤ H) {y ϑ ι ε : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hϑ1 : 8*A*ϑ ≤ 1) (hι : 2*A*ι ≤ 1)
    (h : ∀ j < mJ, x ≤ 6*(A*(2^j*U)) + 2*σ + 2 → (y ≤ kf j ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε) ∧ 1/(Qf j : ℝ) ≤ ι) :
    (y * (itp b (uwE (20*u) X₀ X₁) (H-x) - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) * B.len (-ι) ≤ ∑ j, dldC (D (some j)) x := by
  have A1 : (1:ℝ) ≤ A := by exact_mod_cast nu.A1
  have hσ := nu.hσ; have hI := nu.hI; have a1 := nu.A1
  have hA0 : 1 ≤ A*(Qf 0 + 1) := Nat.mul_pos nu.A1 (Nat.succ_pos _)
  have e1 : ∑ j, dldC (D (some j)) x = ∑ j ∈ range mJ, ∑ e, be1 U Qf (eta U (bn kf X₀ X₁ U b)) (B.a (B.l e)) (B.a (B.r e)) j (dfc I (B.σ e) (B.τ e) false (H-x)) (dfc I (B.σ e) (B.τ e) true (H-x)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ e, be1 U Qf (eta U (bn kf X₀ X₁ U b)) (B.a (B.l e)) (B.a (B.r e)) j (dfc I (B.σ e) (B.τ e) false (H-x)) (dfc I (B.σ e) (B.τ e) true (H-x)))]
    exact sum_congr rfl fun j _ => dld_bdC (hD j) nu.hI (by omega) hx'
  have e2 : B.len (-ι) = ∑ e, (1/((B.a (B.l e) : ℝ) + B.a (B.r e)) - ι) := by unfold Bun.len; exact sum_congr rfl fun e _ => (sub_eq_add_neg _ _).symm
  rw [e1, e2]
  refine bn_len_ge (T := T-σ) (fun e => B.a (B.l e)) (fun e => B.a (B.r e)) (fun e => ok.a1 _) (fun e => ok.a1 _) B.σ B.τ nu.U1 (fun j => (nu.Q1 j).2) nu.mJ1 k0 nu.X1 nu.X2 hb ?_ nu.hUb (by omega) (by omega) (by have := nu.top; omega) hy hϑ (by nlinarith) hι fun j hj hr => ?_
  · have := nu.hT; push_cast at this ⊢; linarith
  · obtain ⟨h1, h2⟩ := h j hj (by have := hr.1; omega)
    refine ⟨h1, h2, (nu.Q1 j).1, ?_⟩
    rcases hr.2 with rfl | hr
    · have : 2*(A*(Qf 0 + 1)) + 2 ≤ 4*(A*(Qf 0 + 1)) := by omega
      omega
    · -- `Qf j` is small against the deficit
      have h3 : (8*(A*Qf j) : ℝ) ≤ ((2^j*U : ℕ) : ℝ) := by
        have h4 : (0:ℝ) ≤ ((2^j*U : ℕ) : ℝ) := Nat.cast_nonneg _
        calc (8*(A*Qf j) : ℝ) = 8*A*Qf j := by ring
          _ ≤ 8*A*(ϑ*((2^j*U : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1.2.1 (by positivity)
          _ = 8*A*ϑ*((2^j*U : ℕ) : ℝ) := by ring
          _ ≤ 1*((2^j*U : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hϑ1 h4
          _ = _ := one_mul _
      have h3' : 8*(A*Qf j) ≤ 2^j*U := by exact_mod_cast h3
      have h5 : 2*(A*(Qf j + 1)) = 2*(A*Qf j) + 2*A := by ring
      have h6 : 2*A*A ≤ A*Qf j := by have := Nat.mul_le_mul_left A (nu.Q1 j).1; calc 2*A*A = A*(2*A) := by ring
        _ ≤ _ := this
      have h7 : A ≤ A*A := Nat.le_mul_of_pos_left _ nu.A1
      have h8 : 2*A*A = 2*(A*A) := by ring
      omega

theorem cld_nnC {Bq : ℝ} {D : Fam P H n r c p₀ Bq} (x : ℕ) : 0 ≤ cldC tg D x := by
  unfold cldC; split_ifs
  · cases tg ⟨H - x, by omega⟩ with
    | none => exact le_rfl
    | some z => exact D.load_nn _
  · exact le_rfl

theorem dld_nnC {Bq : ℝ} {D : Fam P H n r c p₀ Bq} (x : ℕ) : 0 ≤ dldC D x := by unfold dldC; split_ifs; exacts [D.load_nn _, le_rfl]

theorem low4C (nu : LowNum u b T I σ H U 2 mJ Qf X₀ X₁) (top : I ≤ 2^(mJ-1)*U) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (k0 : ∀ j, 0 ≤ kf j) (hD : ∀ (j : Fin mJ) z, (D (some j)).load z = pathB.load U Qf (eta U (bn kf X₀ X₁ U b)) I σ j z)
    (hC : ∀ (j : Fin mJ) z, (C j).load z = ctB.load U Qf (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) Ic σc j z) (htg : ∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t)
    {x : ℕ} (hx : 2*σ + 4*(2*(Qf 0 + 1)) ≤ x) (hx' : x ≤ H) (ti : ¬ Unt tg x) {y ϑ ι ε : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hϑ1 : 16*ϑ ≤ 1) (hι : 4*ι ≤ 1)
    (h : ∀ j < mJ, x ≤ 6*(2*(2^j*U)) + 2*σ + 2 → (y ≤ kf j ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε) ∧ 1/(Qf j : ℝ) ≤ ι) :
    (y * (itp b (uwE (20*u) X₀ X₁) (H-x) - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) * pathB.bun.len (-ι) +
      (2*y * (itp b (uwE (20*u) X₀ X₁) (H-x) - Real.log (X₀+1) / Real.log (X₁/X₀) - Real.log 2 / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) ≤ ∑ j, (dldC (D (some j)) x + cldC tg (C j) x) := by
  have hσ := nu.hσ; have hI := nu.hI
  obtain ⟨hx1, hx2⟩ : ∃ h : H - x < H, tg ⟨H - x, h⟩ ≠ none := by unfold Unt at ti; push_neg at ti; exact ti
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hx2
  obtain ⟨t, t1, ⟨t0, t2⟩, t3⟩ := htg _ z hz
  dsimp only at t2 t3
  rw [sum_add_distrib]
  refine add_le_add (bd_lowC (D := D) nu pathB_ok.bun hb hH k0 (fun j x => (hD j _).trans (sb_len_eq x)) hx hx' hy hϑ (by push_cast; linarith) (by push_cast; linarith) h) ?_
  have e1 : ∑ j, cldC tg (C j) x = ∑ j ∈ range mJ, eta U (bn (fun j => 2*kf j) X₀ X₁ U b) j * labW 1 (Qf j) (Ico 1 (2*(2^j*U))) (fun s => wt U j s) t := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => eta U (bn (fun j => 2*kf j) X₀ X₁ U b) j * labW 1 (Qf j) (Ico 1 (2*(2^j*U))) (fun s => wt U j s) t)]
    refine sum_congr rfl fun j _ => ?_
    unfold cldC
    rw [dif_pos ⟨by omega, hx'⟩, hz]
    exact (hC j _).trans (ct_tied t1 t0)
  rw [e1]
  have pwm : ∀ j : ℕ, (0:ℝ) ≤ ((2^j*U : ℕ) : ℝ) := fun j => Nat.cast_nonneg _
  refine con_ge (H := I) (T := T-σ) nu.U1 (fun j => (nu.Q1 j).2) nu.mJ1 (fun j => mul_nonneg zero_le_two (k0 j)) nu.X1 nu.X2 hb ?_ nu.hUb (by omega) (by omega) (by omega) (by omega) (by linarith) hϑ (by linarith) fun j hj hr => ?_
  · have := nu.hT; push_cast at this ⊢; linarith
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := h j hj (by have := hr.2; omega)
    refine ⟨⟨by linarith, h2, h3⟩, by have := (nu.Q1 j).1; omega, ?_⟩
    rcases hr.1 with rfl | h4
    · omega
    · have h5 : 16*(Qf j : ℝ) ≤ ((2^j*U : ℕ) : ℝ) := by nlinarith [pwm j]
      have h6 : 16*Qf j ≤ 2^j*U := by exact_mod_cast h5
      omega

theorem fe4C (nu : LowNum u b T I σ H U 2 mJ Qf X₀ X₁) (top : I ≤ 2^(mJ-1)*U) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (k0 : ∀ j, 0 ≤ kf j) (hD : ∀ (j : Fin mJ) z, (D (some j)).load z = pathB.load U Qf (eta U (bn kf X₀ X₁ U b)) I σ j z)
    (hC : ∀ (j : Fin mJ) z, (C j).load z = ctB.load U Qf (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) Ic σc j z) (htg : ∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t)
    {Te : ℕ} (hTe : Te ≤ 2*T) {κu Eu : ℝ} (un : ∀ lo hi, 2*σ ≤ lo → hi ≤ Te → (((Ioo lo hi).filter (Unt tg)).card : ℝ) ≤ κu*hi + Eu) {y ϑ ι ε κ : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hϑ1 : 16*ϑ ≤ 1) (hι : 4*ι ≤ 1) (hκ : 0 ≤ κ)
    (h : ∀ j < mJ, (y ≤ kf j ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε) ∧ 1/(Qf j : ℝ) ≤ ι)
    (num : 1 - κ ≤ (y * (1 - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) * pathB.bun.len (-ι) + (2*y * (1 - Real.log (X₀+1) / Real.log (X₁/X₀) - Real.log 2 / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ))
    (lo hi : ℕ) (g1 : 2*σ ≤ lo) (g2 : hi ≤ Te) : (Ioo lo hi).card - (κ + κu)*hi - ((4*(2*(Qf 0 + 1)) : ℕ) + Eu) ≤ ∑ x ∈ Ioo lo hi, (∑ j, (dldC (D (some j)) x + cldC tg (C j) x) + dldC (D none) x) := by
  refine sum_unt (S := (Ioo lo hi).filter fun x => 2*σ + 4*(2*(Qf 0 + 1)) ≤ x ∧ ¬ Unt tg x) (fun x => add_nonneg (sum_nonneg fun j _ => add_nonneg (dld_nnC _) (cld_nnC _)) (dld_nnC _)) hκ (filter_subset _ _) (fun x hx => ?_) ?_
  · obtain ⟨h3, h4, h5⟩ := mem_filter.1 hx
    have h3 := mem_Ioo.1 h3
    have h6 := low4C (D := D) (C := C) nu top hb hH k0 hD hC htg h4 (by omega) h5 hy hϑ hϑ1 hι fun j hj _ => h j hj
    have h7 : itp b (uwE (20*u) X₀ X₁) (H-x) = 1 := by
      have h7 : 20*u ≤ (H-x)/b := (Nat.le_div_iff_mul_le hb).2 (by omega)
      have h8 : ∀ D, 20*u ≤ D → uwE (20*u) X₀ X₁ D = 1 := fun D hD => if_neg (by omega)
      exact le_antisymm (itp_leC hb (h8 _ h7).le (h8 _ (h7.trans (Nat.le_succ _))).le) (itp_ge hb (h8 _ h7).ge (h8 _ (h7.trans (Nat.le_succ _))).ge)
    rw [h7] at h6
    have h8 : 0 ≤ dldC (D none) x := dld_nnC x
    linarith
  · have h1 : Ioo lo hi ⊆ ((Ioo lo hi).filter fun x => 2*σ + 4*(2*(Qf 0 + 1)) ≤ x ∧ ¬ Unt tg x) ∪ Ioo (2*σ) (2*σ + 4*(2*(Qf 0 + 1))) ∪ (Ioo lo hi).filter (Unt tg) := fun x hx => by
      have h2 := mem_Ioo.1 hx
      by_cases h3 : Unt tg x
      · exact mem_union_right _ (mem_filter.2 ⟨hx, h3⟩)
      · by_cases h4 : 2*σ + 4*(2*(Qf 0 + 1)) ≤ x
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, h4, h3⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_Ioo.2 (by omega)))
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [Nat.card_Ioo (2*σ)] at h2
    have h3 : (Ioo lo hi).card ≤ ((Ioo lo hi).filter fun x => 2*σ + 4*(2*(Qf 0 + 1)) ≤ x ∧ ¬ Unt tg x).card + 4*(2*(Qf 0 + 1)) + ((Ioo lo hi).filter (Unt tg)).card := by omega
    have h4 := un lo hi g1 g2
    have h5 : ((Ioo lo hi).card : ℝ) ≤ ((Ioo lo hi).filter fun x => 2*σ + 4*(2*(Qf 0 + 1)) ≤ x ∧ ¬ Unt tg x).card + (4*(2*(Qf 0 + 1)) : ℕ) + ((Ioo lo hi).filter (Unt tg)).card := by exact_mod_cast h3
    linarith

/-- The main rows supply every length of depth at least `2T + (X₁+2)b`. -/
theorem uwE_deep {u b T H d : ℕ} {X₀ X₁ : ℝ} (hb : 0 < b) (h0 : 0 < X₀) (h1 : X₀ < X₁) (hH : 20*u*b + 2*T = H) (h : 2*T + (X₁+2)*b + d ≤ (H:ℝ)) : itp b (uwE (20*u) X₀ X₁) d = 0 := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have key : ∀ D, D ≤ d/b + 1 → uwE (20*u) X₀ X₁ D = 0 := fun D hD => by
    have e1 : D*b ≤ d + b := by
      calc D*b ≤ (d/b+1)*b := Nat.mul_le_mul_right b hD
        _ = d/b*b + b := by ring
        _ ≤ d + b := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have e2 : (D*b:ℝ) ≤ d + b := by exact_mod_cast e1
    have e3 : ((20*u : ℕ):ℝ)*b + 2*T = H := by exact_mod_cast hH
    have e4 : (D + X₁ + 1)*b ≤ ((20*u : ℕ):ℝ)*b := by linarith
    have e5 := le_of_mul_le_mul_right e4 b0
    have e6 : D < 20*u := by exact_mod_cast (by linarith : (D:ℝ) < (20*u : ℕ))
    unfold uwE; rw [if_pos e6]
    refine uw_zero h0 h1 (by omega) ?_
    have e7 : dep (20*u) (20*u-1-D) + 1 + D = 20*u := by unfold dep; omega
    have e8 : (dep (20*u) (20*u-1-D) : ℝ) + 1 + D = (20*u : ℕ) := by exact_mod_cast e7
    linarith
  exact le_antisymm (itp_leC hb (key _ (Nat.le_succ _)).le (key _ le_rfl).le) (itp_ge hb (key _ (Nat.le_succ _)).ge (key _ le_rfl).ge)

/-- **Supply of the late deficits with hubs.** Untied lengths are counted only up to the depth `K₀`; beyond it the main rows supply all lengths. -/
theorem fl4h (nu : LowNum u b T I σ H U 2 mJ Qf X₀ X₁) (top : I ≤ 2^(mJ-1)*U) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (hL : 0 < L) (hT : 0 < T) (x0 : 12 ≤ X₀) (hW : 0 < tw (20*u) X₀ X₁) (hT3 : T + oN ≤ 3*b) {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx : R → J₀ → Option ℤ} (hbs : Hbs oN Z u b T H gb eHub fx) {i₀ i₁ : J₀} {e₀ : E₀} {pε : ℝ} (x4 : X₁ ≤ 16*u) (err : Fintype.card (HLk gb fx) * plE (20*u) m X₀ X₁ Bw ω / b ≤ pε) (z1 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a)
    (z2 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) (z3 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) {ε ζ κ : ℝ}
    (tgt : ∀ d < 20*(u*b), 16*(u*b) < d → itp b (Z.ndH u b T m θ X₀ X₁ gb eHub fx) d + itp b ((Z.ph (HLk gb fx) i₀ i₁ e₀).anod m θ (baseW (20*u) X₀ X₁) u b) d +
        Fintype.card (Z.ph (HLk gb fx) i₀ i₁ e₀).An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) = itp b (tgn (20*u) X₀ X₁ ε ζ) d)
    (hε : ε + ζ ≤ 1) (ε0 : 0 ≤ ε) (ζ0 : 0 ≤ ζ) (κ0 : 0 ≤ κ) (k0 : ∀ j, 0 ≤ kf j) (hD : ∀ (j : Fin mJ) z, (D (some j)).load z = pathB.load U Qf (eta U (bn kf X₀ X₁ U b)) I σ j z)
    (hC : ∀ (j : Fin mJ) z, (C j).load z = ctB.load U Qf (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) Ic σc j z) (htg : ∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t) (hDn : ∀ z, Z.lm hu hb hH hw hL m θ Zs F gb fx z + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) z ≤ (D none).load z)
    {T₀ : ℕ} (hT₀ : 2*σ + 4*(2*(Qf 0 + 1)) ≤ T₀) {K₀ : ℕ} (hK₀ : 2*T + (X₁+2)*b ≤ (K₀:ℝ)) {κu Eu : ℝ} (κu0 : 0 ≤ κu) (un' : ∀ lo hi, T₀ ≤ lo → hi ≤ K₀ + 1 → (((Ioo lo hi).filter (Unt tg)).card : ℝ) ≤ κu*hi + Eu) {y ϑ ι ε₁ : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hϑ1 : 16*ϑ ≤ 1) (hι : 4*ι ≤ 1)
    (h : ∀ j < mJ, T₀ < 6*(2*(2^j*U)) + 2*σ + 2 → (y ≤ kf j ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε₁) ∧ 1/(Qf j : ℝ) ≤ ι)
    (num : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ζ*w - κ ≤ (y * (w - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε₁) * (1 - 6*ϑ) * pathB.bun.len (-ι) + (2*y * (w - Real.log (X₀+1) / Real.log (X₁/X₀) - Real.log 2 / Real.log (X₁/X₀)) - ε₁) * (1 - 6*ϑ))
    (lo hi : ℕ) (g1 : T₀ ≤ lo) (g2 : hi + 16*(u*b) ≤ H) :
    (Ioo lo hi).card - (1 - ζ + (κ + pε) + κu)*hi - ((40*u+4)*Fintype.card Z.Ed/b + Eu) ≤ ∑ x ∈ Ioo lo hi, (∑ j, (dldC (D (some j)) x + cldC tg (C j) x) + dldC (D none) x) := by
  have w0 : ∀ d, 0 ≤ itp b (uwE (20*u) X₀ X₁) d ∧ itp b (uwE (20*u) X₀ X₁) d ≤ 1 := fun d => by
    have h2 : ∀ D, 0 ≤ uwE (20*u) X₀ X₁ D ∧ uwE (20*u) X₀ X₁ D ≤ 1 := fun D => by unfold uwE; split_ifs; exacts [⟨uw_nn _, uw_le _⟩, ⟨zero_le_one, le_rfl⟩]
    exact ⟨itp_ge hb (h2 _).1 (h2 _).1, itp_leC hb (h2 _).2 (h2 _).2⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun x => ∑ j, (dldC (D (some j)) x + cldC tg (C j) x) := ⟨_, rfl⟩
  have f0 : ∀ x, 0 ≤ f x := fun x => by rw [hf]; exact sum_nonneg fun j _ => add_nonneg (dld_nnC _) (cld_nnC _)
  have low : ∀ k, lo < k → k < hi → ζ * itp b (uwE (20*u) X₀ X₁) (H-k) - κ ≤ f k + if Unt tg k ∧ k ≤ K₀ then 1 else 0 := fun k h2 h3 => by
    by_cases h4 : Unt tg k
    · have h6 := f0 k
      by_cases h5 : k ≤ K₀
      · rw [if_pos ⟨h4, h5⟩]; have h5 := mul_le_mul_of_nonneg_left (w0 (H-k)).2 ζ0; linarith
      · have h7 : ((H-k : ℕ):ℝ) + k = H := by exact_mod_cast (by omega : H - k + k = H)
        have h8 : (K₀:ℝ) ≤ k := by exact_mod_cast (not_le.1 h5).le
        rw [if_neg fun h => h5 h.2, uwE_deep hb (by linarith) nu.X2 hH (by linarith)]; linarith
    · rw [if_neg fun h => h4 h.1, add_zero, hf]
      exact (num _ (w0 _).1 (w0 _).2).trans (low4C (D := D) (C := C) nu top hb hH k0 hD hC htg (by omega) (by omega) h4 hy hϑ hϑ1 hι fun j hj h4 => h j hj (by omega))
  obtain ⟨hs1, hs2, hs3⟩ := hub_sum hu hb hH hw ok h0 h1 hs hL hT x0 nu.X2 hW hT3 hbs x4 err z1 z2 z3 tgt
  have h2 := supply_gen hb hs2 hs3 hε (fun d => f (H-d) + if Unt tg (H-d) ∧ H-d ≤ K₀ then 1 else 0) (lo := lo) (hi := hi) (κ := κ) g2
    (fun k h3 h4 _ => by have := low k h3 h4; dsimp only; rwa [Nat.sub_sub_self (by omega : k ≤ H)]) (fun k h3 h4 h5 => by
      have h6 := low k h3 h4
      have h7 : itp b (uwE (20*u) X₀ X₁) (H-k) = 1 := by
        have h7 : 20*u ≤ (H-k)/b := (Nat.le_div_iff_mul_le hb).2 (by rw [mul_assoc]; exact h5)
        have h8 : ∀ D, 20*u ≤ D → uwE (20*u) X₀ X₁ D = 1 := fun D hD => if_neg (by omega)
        exact le_antisymm (itp_leC hb (h8 _ h7).le (h8 _ (h7.trans (Nat.le_succ _))).le) (itp_ge hb (h8 _ h7).ge (h8 _ (h7.trans (Nat.le_succ _))).ge)
      rw [h7, mul_one] at h6; dsimp only; rwa [Nat.sub_sub_self (by omega : k ≤ H)])
  have h3 : ∑ k ∈ Ioo lo hi, ((fun d => f (H-d) + if Unt tg (H-d) ∧ H-d ≤ K₀ then 1 else 0) (H-k) + (Z.hl hu hb hH hw hL m θ Zs F gb eHub fx (H-k) + pε)) ≤ ∑ x ∈ Ioo lo hi, (f x + dldC (D none) x) + ((Ioo lo hi).filter fun k => Unt tg k ∧ k ≤ K₀).card + (Ioo lo hi).card*pε := by
    rw [card_filter, Nat.cast_sum, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    have hk := mem_Ioo.1 hk
    have h4 : Z.hl hu hb hH hw hL m θ Zs F gb eHub fx (H-k) ≤ dldC (D none) k := by
      unfold dldC Bulk.hl; rw [dif_pos (show H - k < H by omega), dif_pos ⟨by omega, by omega⟩]; exact hDn _
    dsimp only; rw [Nat.sub_sub_self (by omega : k ≤ H)]; push_cast; linarith
  replace h2 := h2.trans h3
  have h4 : (((Ioo lo hi).filter fun k => Unt tg k ∧ k ≤ K₀).card : ℝ) ≤ κu*hi + Eu := by
    refine (Nat.cast_le.2 (card_le_card (t := (Ioo lo (min hi (K₀+1))).filter (Unt tg)) fun k hk => ?_)).trans ((un' lo (min hi (K₀+1)) g1 (min_le_right _ _)).trans ?_)
    · obtain ⟨h5, h6, h7⟩ := mem_filter.1 hk
      have h5 := mem_Ioo.1 h5
      exact mem_filter.2 ⟨mem_Ioo.2 ⟨h5.1, lt_min h5.2 (by omega)⟩, h6⟩
    · have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 (min_le_left hi (K₀+1))) κu0; linarith
  have h5 : (((Ioo lo hi).card : ℕ):ℝ) ≤ hi := by rw [Nat.card_Ioo]; exact_mod_cast (by omega : hi - lo - 1 ≤ hi)
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 1 - ζ + (κ + pε))
  rw [hf] at h2
  linarith

end LargeTrees.LongChains
