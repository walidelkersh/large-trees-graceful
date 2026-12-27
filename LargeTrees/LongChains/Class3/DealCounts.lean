import LargeTrees.LongChains.Layout.Balance
import LargeTrees.LongChains.Layout.Design

/-!
# Class 3: helper counts connecting `Dsg` to `lay3`

- `exists_inj_le`, `exists_inj_finset`: finite injections from cardinality inequalities.
- `pick_g_theta`: choose `g_row` and `θ ∈ [1/(2·10¹⁴), 1/10¹⁴]` with `2 * (K * g_row) * θ = 28 * L * An`.
- `share_bounds`: packet share inequalities `a1, a2, l1, l2, d1, d2` from the `H` partition.
- `Dsg.Wk.card_An`: `Fintype.card Z.An = 2 * Fintype.card Ix`.
- `Dsg.Wk.nl_card`: `Z.nl = (univ.filter fun v => ∃ c, (D.lay ...).mn v c).card`.
- `Dsg.Wk.packet_sum`: exact partition of all `H` packets (`q = 500`).
- `Dsg.Wk.card_Ed_bounds`: exact upper/lower bounds on `Z.nl - Fintype.card Z.Ed`.
- `Dsg.Wk.card_V1_le`: upper bound on `Fintype.card (Z.V 1)`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- An injection exists whenever `card α ≤ card β`. -/
theorem exists_inj_le {α β : Type} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) :
    ∃ f : α → β, Function.Injective f := by
  have e := Fintype.equivFin α
  have e' := Fintype.equivFin β
  refine ⟨fun a => e'.symm ⟨(e a).1, (e a).2.trans_le h⟩, fun a b hab => ?_⟩
  have h1 := congrArg Fin.val (e'.symm.injective hab)
  exact e.injective (Fin.ext h1)

/-- An injection into a subset `S` exists whenever `card α ≤ S.card`. -/
theorem exists_inj_finset {α β : Type} [Fintype α] (S : Finset β) (h : Fintype.card α ≤ S.card) :
    ∃ f : α → β, Function.Injective f ∧ ∀ a, f a ∈ S := by
  have h' : Fintype.card α ≤ Fintype.card {b // b ∈ S} := by rwa [Fintype.card_coe]
  obtain ⟨f, hf⟩ := exists_inj_le h'
  exact ⟨fun a => (f a).1, fun a b hab => hf (Subtype.ext hab), fun a => (f a).2⟩

/-- Pick `g_row` and `θ ∈ [1/(2·10¹⁴), 1/10¹⁴]` matching `2 * (K * g_row) * θ = 28 * L * An`. -/
theorem pick_g_theta {K L An : ℕ} (hK : 1 ≤ K)
    (hbig : 2 * (K : ℝ) ≤ 28 * (L : ℝ) * (An : ℝ) * 10^14) :
    ∃ (g_row : ℕ) (θ : ℝ), 1 ≤ g_row ∧
      1 / (2 * 10^14) ≤ θ ∧ θ ≤ 1 / 10^14 ∧
      ((2 * (K * g_row) : ℕ) : ℝ) * θ = 28 * (L : ℝ) * (An : ℝ) ∧
      (g_row : ℝ) ≤ 28 * (L : ℝ) * (An : ℝ) * 10^14 / (K : ℝ) := by
  have KR : (0 : ℝ) < K := by exact_mod_cast hK
  let t : ℝ := 28 * (L : ℝ) * (An : ℝ) * 10^14 / (2 * (K : ℝ))
  have ht1 : 1 ≤ t := (one_le_div (by positivity)).2 hbig
  let g_row : ℕ := ⌈t⌉₊
  have hg1 : 1 ≤ g_row := by
    have : (1 : ℝ) ≤ g_row := ht1.trans (Nat.le_ceil t)
    exact_mod_cast this
  have hgt : t ≤ (g_row : ℝ) := Nat.le_ceil t
  have hgl : (g_row : ℝ) ≤ 2 * t := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ t)).le
    linarith
  let θ : ℝ := 28 * (L : ℝ) * (An : ℝ) / ((2 * (K * g_row) : ℕ) : ℝ)
  have hden : (0 : ℝ) < ((2 * (K * g_row) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * (K * g_row) by positivity)
  have h1 : θ ≤ 1 / 10^14 := by
    rw [show θ = 28 * (L : ℝ) * (An : ℝ) / ((2 * (K * g_row) : ℕ) : ℝ) from rfl, div_le_iff₀ hden]
    have h2 : 28 * (L : ℝ) * (An : ℝ) * 10^14 = 2 * (K : ℝ) * t := by
      dsimp only [t]; field_simp
    have h3 : (2 : ℝ) * K * t ≤ ((2 * (K * g_row) : ℕ) : ℝ) := by
      push_cast; nlinarith
    linarith
  have h2 : 1 / (2 * 10^14) ≤ θ := by
    rw [show θ = 28 * (L : ℝ) * (An : ℝ) / ((2 * (K * g_row) : ℕ) : ℝ) from rfl, le_div_iff₀ hden]
    have h3 : ((2 * (K * g_row) : ℕ) : ℝ) ≤ 4 * (K : ℝ) * t := by
      push_cast; nlinarith
    have h4 : 2 * (K : ℝ) * t = 28 * (L : ℝ) * (An : ℝ) * 10^14 := by
      dsimp only [t]; field_simp
    linarith
  refine ⟨g_row, θ, hg1, h2, h1, ?_, ?_⟩
  · show ((2 * (K * g_row) : ℕ) : ℝ) * (28 * (L : ℝ) * (An : ℝ) / ((2 * (K * g_row) : ℕ) : ℝ)) = _
    exact mul_div_cancel₀ _ hden.ne'
  · have h3 : 2 * t = 28 * (L : ℝ) * (An : ℝ) * 10^14 / (K : ℝ) := by
      dsimp only [t]; field_simp; ring
    linarith

set_option maxHeartbeats 800000 in
/-- Check packet shares (`a1, a2, l1, l2, d1, d2`) from the `H` partition and `rest` bounds. -/
theorem share_bounds {u b' T' H L An nl Ed m' G₀ S₀c Btot : ℕ} {s β ρ₂ : ℝ}
    (hu : 0 < u) (hb : 0 < b') (hH : 20 * u * b' + 2 * T' = H) (t3 : T' ≤ 3 * b')
    (s1 : s ≤ 1) (β0 : 0 < β) (sβ : β ≤ s / 10^30)
    (r0 : 0 < ρ₂) (r2 : ρ₂ ≤ β / 1000) (bu : 3 ≤ β * u)
    (hpart : nl + (14 * L + 517) * An + 2 * m' + G₀ + S₀c + Btot = H)
    (hAn_lo : (2 / 10^28 * s - β / 100) * (20 * u * b') ≤ An)
    (hAn_hi : (An : ℝ) + ρ₂ * (20 * u * b') ≤ 2 / 10^28 * s * (20 * u * b'))
    (hm_lo : β / 5 * H ≤ m')
    (hG_lo : 6 * m' ≤ G₀)
    (hrest_hi : (2 * m' + G₀ + S₀c + Btot : ℝ) ≤ 4 * β * H)
    (hEd_hi : (Ed : ℝ) ≤ nl - An / 2)
    (hEd_lo : (nl : ℝ) - Ed ≤ An / 2 + 5 * β * H) :
    let M : ℝ := (20 * u * b' : ℕ)
    let a₀ : ℝ := An / M
    let lam : ℝ := nl / M
    let D : ℝ := Ed / M
    (An : ℝ) = a₀ * M ∧ (Ed : ℝ) = D * M ∧ (nl : ℝ) = lam * M ∧
    2 / 10^28 * s ≤ a₀ + β / 100 ∧ a₀ + ρ₂ ≤ 2 / 10^28 * s ∧
    1 - 1000 * a₀ ≤ lam + 14 * L * a₀ ∧ lam + 14 * L * a₀ + 517 * a₀ ≤ 1 - β / 2 ∧
    1 - 1000 * a₀ ≤ D + 14 * L * a₀ ∧ D + 14 * L * a₀ + 517.5 * a₀ ≤ 1 - β / 2 := by
  have M0 : (0 : ℝ) < (20 * u * b' : ℕ) := by exact_mod_cast (by positivity : 0 < 20 * u * b')
  have HR : (H : ℝ) = (20 * u * b' : ℕ) + 2 * (T' : ℝ) := by exact_mod_cast hH.symm
  have t3R : (T' : ℝ) ≤ 3 * b' := by exact_mod_cast t3
  have bR : (0 : ℝ) < b' := by exact_mod_cast hb
  have uR : (0 : ℝ) < u := by exact_mod_cast hu
  have HM : (20 * u * b' : ℕ) ≤ (H : ℝ) := by linarith
  have HM_hi : (H : ℝ) ≤ (1 + β / 10) * (20 * u * b' : ℕ) := by
    have h1 : 2 * (T' : ℝ) ≤ 6 * b' := by linarith
    have h2 : 6 * (b' : ℝ) ≤ β / 10 * (20 * u * b' : ℕ) := by
      push_cast; nlinarith [mul_le_mul_of_nonneg_right bu bR.le]
    linarith
  have hβH_hi : β * H ≤ 2 * β * (20 * u * b' : ℕ) := by
    have hβ1 : β ≤ 1 := by linarith
    have : 1 + β / 10 ≤ 2 := by linarith
    nlinarith
  have hpartR : (nl : ℝ) + (14 * L + 517) * An + (2 * m' + G₀ + S₀c + Btot : ℝ) = H := by
    have h1 := congrArg (fun x : ℕ => (x : ℝ)) hpart
    push_cast at h1; linarith
  have ha_lo : 2 / 10^28 * s - β / 100 ≤ An / (20 * u * b' : ℕ) :=
    (le_div_iff₀ M0).2 (by push_cast at hAn_lo ⊢; exact hAn_lo)
  have ha_hi : An / (20 * u * b' : ℕ) + ρ₂ ≤ 2 / 10^28 * s := by
    rw [show (An : ℝ) / _ + ρ₂ = (An + ρ₂ * (20 * u * b' : ℕ)) / (20 * u * b' : ℕ) by field_simp,
      div_le_iff₀ M0]
    push_cast at hAn_hi ⊢; exact hAn_hi
  have hrest_lo : 8 / 5 * β * (20 * u * b' : ℕ) ≤ (2 * m' + G₀ + S₀c + Btot : ℝ) := by
    have hG_loR : (6 : ℝ) * m' ≤ G₀ := by exact_mod_cast hG_lo
    have h8 : 8 * (m' : ℝ) ≤ (2 * m' + G₀ + S₀c + Btot : ℝ) := by
      have : (0 : ℝ) ≤ S₀c := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ Btot := Nat.cast_nonneg _
      linarith
    have hhm : 8 / 5 * β * H ≤ 8 * m' := by linarith
    have hbm : 8 / 5 * β * (20 * u * b' : ℕ) ≤ 8 / 5 * β * H :=
      mul_le_mul_of_nonneg_left HM (by positivity)
    exact (hbm.trans hhm).trans h8
  have hsum_eq : (nl : ℝ) / (20 * u * b' : ℕ) + (14 * L + 517) * (An / (20 * u * b' : ℕ)) =
      (H - (2 * m' + G₀ + S₀c + Btot : ℝ)) / (20 * u * b' : ℕ) := by
    have e1 : (nl : ℝ) / (20 * u * b' : ℕ) + (14 * L + 517) * (An / (20 * u * b' : ℕ)) =
        ((nl : ℝ) + (14 * L + 517) * An) / (20 * u * b' : ℕ) := by ring
    rw [e1]; congr 1; linarith
  have hl_hi : (nl : ℝ) / (20 * u * b' : ℕ) + 14 * L * (An / (20 * u * b' : ℕ)) + 517 * (An / (20 * u * b' : ℕ)) ≤ 1 - β / 2 := by
    have e : (nl : ℝ) / (20 * u * b' : ℕ) + 14 * L * (An / (20 * u * b' : ℕ)) + 517 * (An / (20 * u * b' : ℕ)) =
        (nl : ℝ) / (20 * u * b' : ℕ) + (14 * L + 517) * (An / (20 * u * b' : ℕ)) := by ring
    rw [e, hsum_eq, div_le_iff₀ M0]
    linarith
  have hl_lo' : 1 - 999 * (An / (20 * u * b' : ℕ)) ≤ (nl : ℝ) / (20 * u * b' : ℕ) + 14 * L * (An / (20 * u * b' : ℕ)) := by
    have h1 : (2 * m' + G₀ + S₀c + Btot : ℝ) ≤ 8 * β * (20 * u * b' : ℕ) := by linarith
    have h2 : 8 * β ≤ 482 * (An / (20 * u * b' : ℕ)) := by linarith
    have h3 : (2 * m' + G₀ + S₀c + Btot : ℝ) ≤ 482 * (An / (20 * u * b' : ℕ)) * (20 * u * b' : ℕ) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 M0.le)
    have h4 := (le_div_iff₀ M0).2 (show (1 - 482 * (An / (20 * u * b' : ℕ))) * (20 * u * b' : ℕ) ≤ H - (2 * m' + G₀ + S₀c + Btot : ℝ) by linarith)
    linarith
  have hd_hi : (Ed : ℝ) / (20 * u * b' : ℕ) ≤ (nl : ℝ) / (20 * u * b' : ℕ) - 0.5 * (An / (20 * u * b' : ℕ)) := by
    rw [show (nl : ℝ) / _ - 0.5 * (An / _) = (nl - An / 2) / (20 * u * b' : ℕ) by ring]
    exact div_le_div_of_nonneg_right hEd_hi M0.le
  have hd_lo : (nl : ℝ) / (20 * u * b' : ℕ) - (Ed : ℝ) / (20 * u * b' : ℕ) ≤ 0.5 * (An / (20 * u * b' : ℕ)) + 10 * β := by
    have h1 : (nl : ℝ) - Ed ≤ An / 2 + 10 * β * (20 * u * b' : ℕ) := by linarith [hEd_lo, hβH_hi]
    rw [← sub_div, div_le_iff₀ M0]
    have h2 : (0.5 * ((An : ℝ) / (20 * u * b' : ℕ)) + 10 * β) * (20 * u * b' : ℕ) =
        An / 2 + 10 * β * (20 * u * b' : ℕ) := by field_simp; ring
    rw [h2]; exact h1
  refine ⟨(div_mul_cancel₀ _ M0.ne').symm, (div_mul_cancel₀ _ M0.ne').symm, (div_mul_cancel₀ _ M0.ne').symm,
    by linarith, ha_hi, by linarith, hl_hi, by linarith, by linarith⟩

section DsgCounts
variable {X R Λ Ix 𝔹 C E J₀ St : Type} [Fintype X] [Fintype R] [Fintype Λ] [Fintype Ix]
  [Fintype 𝔹] [Fintype C] [Fintype E] [Fintype J₀] [DecidableEq J₀] [Fintype St] [DecidableEq St]
  {F : UF X} {K : Fk C E} {s c₀ m' q L : ℕ} {ct : ℕ → ℤ} {kB : ℕ}
  {n : ℕ → ℕ} {mJ : ℕ}
  (D : Dsg F R Λ Ix ((j : Fin mJ) × Fin (n j)) C)
  (ok : D.Wk K s c₀ m' ct kB) (hK : K.Ok 1200) (hL : 0 < L)
  {jv : F.P → J₀} {sn : Ix → Bool → St}
  (hjv : Nam (D.lay K s c₀ m') F jv)
  (hsn : ∀ x x' c i i' e e', D.base x = some c → D.base x' = some c →
    D.zk x = some i → D.zk x' = some i' → sn i e = sn i' e' → i = i' ∧ e = e')
  {hh : Ix → X} {cr : Ix → R}
  (h1 : ∀ i, D.base (hh i) = some (cr i) ∧ D.zk (hh i) = some i)
  (hn : D.n₁ = q + 14 + 14 * L)

include ok hK hjv hsn h1 hn in
omit [Fintype Λ] [Fintype C] [Fintype E] [DecidableEq St] in
/-- `|Z.An| = 2 * |Ix|`. -/
theorem Dsg.Wk.card_An :
    Fintype.card ((D.lay K s c₀ m').bulk D.tlt D.ctr jv sn q hL).An = 2 * Fintype.card Ix := by
  let Y := D.lay K s c₀ m'
  let Z := Y.bulk D.tlt D.ctr jv sn q hL
  have ga := ok.gads (fun x y h => hK.gap x y (by omega) (by omega)) hK.flt
  have hm : Marks F.la F.lb hL (Y.mrk D.ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) :=
    ok.lok.marks ga hL hn hjv hsn
  have h2 : 2 * Fintype.card Ix = Fintype.card (Ix × Bool) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  rw [h2, ← card_univ, ← card_univ]
  have ex : ∀ p : Ix × Bool, ∃ j : J₀, (Z.D (cr p.1)).an (sn p.1 p.2) = some j := fun ⟨i, e⟩ => by
    have hst : Y.st (F.pk (hh i) (8 * D.Zb + spl D.n₁ e 0)) = .t (cr i) i e 0 := by
      have hlen : 8 * D.Zb + spl D.n₁ e 0 + 1 < F.len (hh i) := ok.lok.spl_lt (h1 i).1 (h1 i).2 ok.lok.n1 e
      rw [Lay.st_pk (by omega)]
      exact Lay.Ok.to_t (h1 i).1 (h1 i).2 ok.lok.n1 e
    obtain ⟨j, hj, -⟩ := hm.an_some (dir := Y.dir D.tlt D.ctr jv sn q L) (mk_t hst)
    exact ⟨j, hj⟩
  choose jf hjf using ex
  symm
  refine card_nbij (fun p : Ix × Bool => (⟨((cr p.1, sn p.1 p.2), jf p), hjf p⟩ : Z.An))
    (fun _ _ => mem_univ _) (fun p₁ _ p₂ _ h => ?_) fun a _ => ?_
  · rcases p₁ with ⟨i, e⟩; rcases p₂ with ⟨i', e'⟩
    have h3 : cr i = cr i' := congrArg (fun a : Z.An => a.1.1.1) h
    have h4 : sn i e = sn i' e' := congrArg (fun a : Z.An => a.1.1.2) h
    obtain ⟨rfl, rfl⟩ := hsn (hh i) (hh i') (cr i) i i' e e' (h1 i).1 (h3 ▸ (h1 i').1) (h1 i).2 (h1 i').2 h4
    rfl
  · rcases a with ⟨⟨⟨ρ, st⟩, j⟩, han⟩
    obtain ⟨l, u, v, -, hmu, -⟩ := rowM_an han
    obtain ⟨i, e, w', htu, rfl, -, -⟩ := mk_inr hmu
    obtain ⟨hb, hz, -, -⟩ := ok.lok.of_t htu
    have hx : u.1 = hh i := ok.zk2 u.1 (hh i) i hz (h1 i).2
    have hcr : ρ = cr i := Option.some.inj (hb.symm.trans ((congrArg D.base hx).trans (h1 i).1))
    subst hcr
    have hj_eq : jf (i, e) = j := Option.some.inj ((hjf (i, e)).symm.trans han)
    exact ⟨(i, e), mem_coe.2 (mem_univ _), Subtype.ext (Prod.ext rfl hj_eq)⟩

set_option maxHeartbeats 800000 in
include ok hK hjv in
omit [Fintype Ix] [Fintype C] [Fintype E] [DecidableEq J₀] [Fintype St] [DecidableEq St] in
/-- Exact `Z.nl` count: all `.m` and `.s` packets in rows. -/
theorem Dsg.Wk.nl_card
    (cm : ∀ γ c, (D.lay K s c₀ m').st (D.ctr γ) = .m c → ∃ x z, D.base x = some c ∧ z < D.Zb ∧ D.bk m' x z = .sd γ) :
    ((D.lay K s c₀ m').bulk D.tlt D.ctr jv sn q hL).nl =
      (univ.filter fun v : F.P => ∃ c, (D.lay K s c₀ m').mn v c).card := by
  let Y := D.lay K s c₀ m'
  let Z := Y.bulk D.tlt D.ctr jv sn q hL
  have ga := ok.gads (fun x y h => hK.gap x y (by omega) (by omega)) hK.flt
  have hv0 : Fintype.card (Z.V 0) = (univ.filter fun v : F.P => (∃ c, Y.st v = .m c) ∧ ¬ ∃ γ, D.ctr γ = v).card := by
    rw [← card_univ]
    have h := Lay.V_card (T := D.tlt) (sn := sn) (q := q) (hL := hL) (J₀ := J₀) ok.lok hjv cm 0 (.inl rfl) (fun _ => True)
    convert h using 2
    · ext x; simp
    · ext v; simp [Y]
  have hv1 : Fintype.card (Z.V 1) = (univ.filter fun v : F.P => (∃ c, Y.st v = .m c) ∧ ∃ γ, D.ctr γ = v).card := by
    rw [← card_univ]
    have h := Lay.V_card (T := D.tlt) (sn := sn) (q := q) (hL := hL) (J₀ := J₀) ok.lok hjv cm 1 (.inr rfl) (fun _ => True)
    convert h using 2
    · ext x; simp
    · ext v; simp [Y]
  have hm_sum : Fintype.card (Z.V 0) + Fintype.card (Z.V 1) = (univ.filter fun v : F.P => ∃ c, Y.st v = .m c).card := by
    rw [hv0, hv1, ← card_union_of_disjoint (disjoint_left.2 fun v h1 h2 => (mem_filter.1 h1).2.2 (mem_filter.1 h2).2.2)]
    congr 1; ext v; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  have hs_sum : 2 * Fintype.card (Z.V 1) = (univ.filter fun v : F.P => ∃ γ σ c, Y.st v = .s γ σ c).card := by
    let Cset := univ.filter fun γ : D.G => ∃ c, Y.st (D.ctr γ) = .m c
    have hc1 : Cset.card = Fintype.card (Z.V 1) := by
      rw [hv1]
      refine card_nbij D.ctr (fun γ hγ => ?_) (fun γ _ γ' _ h => ga.inj h) fun v hv => ?_
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hγ).2, γ, rfl⟩
      · obtain ⟨-, h1, γ, rfl⟩ := mem_filter.1 (mem_coe.1 hv)
        exact ⟨γ, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1⟩), rfl⟩
    rw [← hc1, mul_comm, ← Fintype.card_bool, ← card_univ (α := Bool), ← card_product]
    refine card_nbij (fun p : D.G × Bool => D.sd K p.1 p.2) (fun ⟨γ, σ⟩ hp => ?_) (fun ⟨γ, σ⟩ _ ⟨γ', σ'⟩ _ h => ?_) fun v hv => ?_
    · obtain ⟨c, hc⟩ := (mem_filter.1 (mem_product.1 hp).1).2
      obtain ⟨x, z, h1, h2, h3⟩ := cm γ c hc
      obtain ⟨h4, -, -, h5⟩ := ok.lok.side x z γ c h1 h2 h3
      have hst : Y.st (D.sd K γ σ) = .s γ σ c := by
        have hlen : 8 * z + (1 + D.ep γ + if σ then 4 else 0) < F.len x := by
          have he1 : D.ep γ ≤ 1 := ok.lok.e1 γ
          change 8 * D.Zb < F.len x at h4
          split_ifs <;> omega
        rw [h5]
        exact (Lay.st_pk (Y := Y) hlen).trans (Lay.Ok.to_s (Y := Y) h1 h2 h3 (ok.lok.e1 γ) σ)
      exact mem_filter.2 ⟨mem_univ _, γ, σ, c, hst⟩
    · obtain ⟨rfl, rfl⟩ := ga.sinj _ _ _ _ h; rfl
    · obtain ⟨-, γ, σ, c, hst⟩ := mem_filter.1 (mem_coe.1 hv)
      obtain ⟨h1, h2, -, -⟩ := ok.lok.side_of_st hst
      exact ⟨(γ, σ), mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, c, h2⟩, mem_univ _⟩), h1.symm⟩
  have hdisj : Disjoint (univ.filter fun v : F.P => ∃ c, Y.st v = .m c) (univ.filter fun v : F.P => ∃ γ σ c, Y.st v = .s γ σ c) :=
    disjoint_left.2 fun v h1 h2 => by
      obtain ⟨c, h1⟩ := (mem_filter.1 h1).2
      obtain ⟨γ, σ, c', h2⟩ := (mem_filter.1 h2).2
      rw [h1] at h2; cases h2
  have hunion : (univ.filter fun v : F.P => ∃ c, Y.mn v c) =
      (univ.filter fun v : F.P => ∃ c, Y.st v = .m c) ∪ (univ.filter fun v : F.P => ∃ γ σ c, Y.st v = .s γ σ c) := by
    ext v; simp only [mem_union, mem_filter, mem_univ, true_and, Lay.mn]
    constructor
    · rintro ⟨c, h | ⟨γ, σ, h⟩⟩
      exacts [.inl ⟨c, h⟩, .inr ⟨γ, σ, c, h⟩]
    · rintro (⟨c, h⟩ | ⟨γ, σ, c, h⟩)
      exacts [⟨c, .inl h⟩, ⟨c, .inr ⟨γ, σ, h⟩⟩]
  show Fintype.card (Z.V 0) + 3 * Fintype.card (Z.V 1) = _
  rw [hunion, card_union_of_disjoint hdisj, ← hm_sum, ← hs_sum]; ring

include ok hK hjv hsn h1 hn in
omit [Fintype E] [DecidableEq St] in
/-- Exact partition of all `H` packets (for `q = 500`). -/
theorem Dsg.Wk.packet_sum {H : ℕ} (hq : q = 500) (hH : ∑ x, F.len x = H)
    (cm : ∀ γ c, (D.lay K s c₀ m').st (D.ctr γ) = .m c → ∃ x z, D.base x = some c ∧ z < D.Zb ∧ D.bk m' x z = .sd γ)
    (hrp : ∀ k < m', ∃ c, D.base (D.rp k).1 = some c ∧ (D.rp k).2 < D.Zb ∧ 8 * D.Zb < F.len (D.rp k).1 ∧ D.bk m' (D.rp k).1 (D.rp k).2 = .re k)
    (hrp' : ∀ x z k c, D.base x = some c → z < D.Zb → D.bk m' x z = .re k → 8 * D.Zb < F.len x ∧ k < m' ∧ D.rp k = (x, z)) :
    let Y := D.lay K s c₀ m'
    let Z := Y.bulk D.tlt D.ctr jv sn q hL
    Z.nl + (14 * L + 517) * Fintype.card Z.An + 2 * m' +
      (univ.filter fun v : F.P => Y.st v = .g).card +
      (univ.filter fun v : F.P => Y.st v = .z).card +
      (univ.filter fun v : F.P => ∃ r i σ, Y.st v = .b r i σ).card = H := by
  let Y := D.lay K s c₀ m'
  let Z := Y.bulk D.tlt D.ctr jv sn q hL
  have hP : (univ : Finset F.P).card = H := by
    rw [card_univ, Fintype.card_sigma, ← hH]
    exact sum_congr rfl fun x _ => Fintype.card_fin _
  let tag : F.P → Fin 7 := fun v => match Y.st v with
    | .m _ => 0
    | .s _ _ _ => 0
    | .t _ _ _ _ => 1
    | .i => 2
    | .r _ => 3
    | .g => 4
    | .z => 5
    | .b _ _ _ => 6
  have hfib : ∑ k : Fin 7, (univ.filter fun v : F.P => tag v = k).card = H := by
    rw [← hP, card_eq_sum_card_fiberwise (f := tag) (s := univ) (t := univ) fun _ _ => mem_univ _]
  rw [Fin.sum_univ_seven] at hfib
  have h0 : (univ.filter fun v : F.P => tag v = 0).card = Z.nl := by
    rw [Dsg.Wk.nl_card D ok hK hL hjv cm]
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and, tag, Lay.mn]
    rcases Y.st v with _ | _ | _ | _ | c | ⟨γ, σ, c⟩ | _ | _ <;> simp
  have hT : (univ.filter fun v : F.P => tag v = 1).card = 2 * D.n₁ * Fintype.card Ix := by
    have e : 2 * D.n₁ * Fintype.card Ix = Fintype.card (Ix × Bool × Fin D.n₁) := by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
    rw [e, ← card_univ]
    symm
    refine card_nbij (fun p : Ix × Bool × Fin D.n₁ => F.pk (hh p.1) (8 * D.Zb + spl D.n₁ p.2.1 p.2.2.1))
      (fun ⟨i, e, w⟩ _ => ?_) (fun ⟨i, e, w⟩ _ ⟨i', e', w'⟩ _ heq => ?_) fun v hv => ?_
    · have hl : 8 * D.Zb + spl D.n₁ e w.1 + 1 < F.len (hh i) := ok.lok.spl_lt (h1 i).1 (h1 i).2 w.2 e
      have hst : Y.st (F.pk (hh i) (8 * D.Zb + spl D.n₁ e w.1)) = .t (cr i) i e w.1 := by
        rw [Lay.st_pk (by omega)]; exact Lay.Ok.to_t (Y := Y) (h1 i).1 (h1 i).2 w.2 e
      exact mem_filter.2 ⟨mem_univ _, by simp [tag, hst]⟩
    · have l1 : 8 * D.Zb + spl D.n₁ e w.1 + 1 < F.len (hh i) := ok.lok.spl_lt (h1 i).1 (h1 i).2 w.2 e
      have l2 : 8 * D.Zb + spl D.n₁ e' w'.1 + 1 < F.len (hh i') := ok.lok.spl_lt (h1 i').1 (h1 i').2 w'.2 e'
      obtain ⟨hx, hk⟩ := UF.pk_inj (Nat.lt_of_succ_lt l1) (Nat.lt_of_succ_lt l2) heq
      have hi : i = i' := Option.some.inj ((h1 i).2.symm.trans ((congrArg D.zk hx).trans (h1 i').2))
      subst hi
      have hsp : spl D.n₁ e w.1 = spl D.n₁ e' w'.1 := Nat.add_left_cancel hk
      have hwe : e = e' ∧ w.1 = w'.1 := by
        have := w.2; have := w'.2
        unfold spl at hsp
        cases e <;> cases e' <;> simp at hsp ⊢ <;> omega
      exact Prod.ext rfl (Prod.ext hwe.1 (Fin.ext hwe.2))
    · have ht := (mem_filter.1 (mem_coe.1 hv)).2
      simp only [tag] at ht
      rcases hst : Y.st v with _ | _ | _ | _ | _ | _ | ⟨c, i, e, w⟩ | _ <;> rw [hst] at ht <;> cases ht
      obtain ⟨hb, hz, hw, hv'⟩ := ok.lok.of_t hst
      change v.2.1 = 8 * D.Zb + spl D.n₁ e w at hv'
      have hx : v.1 = hh i := ok.zk2 v.1 (hh i) i hz (h1 i).2
      exact ⟨(i, e, ⟨w, hw⟩), mem_coe.2 (mem_univ _), by rw [← UF.pk_self v, hv', hx]⟩
  have hI : (univ.filter fun v : F.P => tag v = 2).card = 6 * Fintype.card Ix := by
    have e : 6 * Fintype.card Ix = Fintype.card (Ix × Fin 6) := by
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    rw [e, ← card_univ]
    symm
    refine card_nbij (fun p : Ix × Fin 6 => F.pk (hh p.1) (8 * D.Zb + D.n₁ + p.2.1))
      (fun ⟨i, j⟩ _ => ?_) (fun ⟨i, j⟩ _ ⟨i', j'⟩ _ heq => ?_) fun v hv => ?_
    · have hl : 8 * D.Zb + 2 * D.n₁ + 6 < F.len (hh i) := by
        rcases ok.lok.len _ _ (h1 i).1 with ⟨-, h⟩ | ⟨-, h⟩
        · change D.zk (hh i) = none at h; rw [(h1 i).2] at h; cases h
        · exact h (by change D.zk (hh i) ≠ none; rw [(h1 i).2]; simp)
      have hst : Y.st (F.pk (hh i) (8 * D.Zb + D.n₁ + j.1)) = .i := by
        rw [Lay.st_pk (by have := j.2; omega), show 8 * D.Zb + D.n₁ + j.1 = 8 * Y.Zb + (Y.n₁ + j.1) from by change _ = 8 * D.Zb + (D.n₁ + j.1); omega]
        exact Lay.Ok.to_i (Y := Y) (h1 i).1 (h1 i).2 (by change D.n₁ ≤ D.n₁ + j.1; omega) (by change D.n₁ + j.1 < D.n₁ + 6; have := j.2; omega)
      exact mem_filter.2 ⟨mem_univ _, by simp [tag, hst]⟩
    · have hl : ∀ i, 8 * D.Zb + 2 * D.n₁ + 6 < F.len (hh i) := fun i => by
        rcases ok.lok.len _ _ (h1 i).1 with ⟨-, h⟩ | ⟨-, h⟩
        · change D.zk (hh i) = none at h; rw [(h1 i).2] at h; cases h
        · exact h (by change D.zk (hh i) ≠ none; rw [(h1 i).2]; simp)
      have := hl i; have := hl i'; have := j.2; have := j'.2
      have hli : 8 * D.Zb + D.n₁ + j.1 < F.len (hh i) := by omega
      have hli' : 8 * D.Zb + D.n₁ + j'.1 < F.len (hh i') := by omega
      obtain ⟨hx, hk⟩ := UF.pk_inj hli hli' heq
      have hi : i = i' := Option.some.inj ((h1 i).2.symm.trans ((congrArg D.zk hx).trans (h1 i').2))
      exact Prod.ext hi (Fin.ext (Nat.add_left_cancel hk))
    · have ht := (mem_filter.1 (mem_coe.1 hv)).2
      simp only [tag] at ht
      rcases hst : Y.st v with _ | _ | _ | _ | _ | _ | _ | _ <;> rw [hst] at ht <;> cases ht
      obtain ⟨c, i, hb, hz, h2, h3⟩ := ok.lok.of_i hst
      change 8 * D.Zb + D.n₁ ≤ v.2.1 at h2
      change v.2.1 < 8 * D.Zb + D.n₁ + 6 at h3
      have hx : v.1 = hh i := ok.zk2 v.1 (hh i) i hz (h1 i).2
      refine ⟨(i, ⟨v.2.1 - (8 * D.Zb + D.n₁), by omega⟩), mem_coe.2 (mem_univ _), ?_⟩
      change F.pk (hh i) (8 * D.Zb + D.n₁ + (v.2.1 - (8 * D.Zb + D.n₁))) = v
      rw [show 8 * D.Zb + D.n₁ + (v.2.1 - (8 * D.Zb + D.n₁)) = v.2.1 by omega, ← hx, UF.pk_self]
  have hR : (univ.filter fun v : F.P => tag v = 3).card = 2 * m' := by
    have e : 2 * m' = Fintype.card (Fin m' × Bool) := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_comm]
    rw [e, ← card_univ]
    symm
    refine card_nbij (fun p : Fin m' × Bool => F.pk (D.rp p.1.1).1 (8 * (D.rp p.1.1).2 + if p.2 then 4 else 3))
      (fun ⟨k, σ⟩ _ => ?_) (fun ⟨k, σ⟩ _ ⟨k', σ'⟩ _ heq => ?_) fun v hv => ?_
    · obtain ⟨c, hb, hz, hl, hbk⟩ := hrp k.1 k.2
      have hlt : 8 * (D.rp k.1).2 + (if σ then 4 else 3) < F.len (D.rp k.1).1 := by
        cases σ <;> simp <;> omega
      have hst : Y.st (F.pk (D.rp k.1).1 (8 * (D.rp k.1).2 + if σ then 4 else 3)) = .r k.1 := by
        rw [Lay.st_pk (Y := Y) hlt]
        exact Lay.Ok.to_r (Y := Y) hb hz hbk (by cases σ <;> simp)
      exact mem_filter.2 ⟨mem_univ _, by simp [tag, hst]⟩
    · obtain ⟨c, hb, hz, hl, hbk⟩ := hrp k.1 k.2
      obtain ⟨c', hb', hz', hl', hbk'⟩ := hrp k'.1 k'.2
      have l1 : 8 * (D.rp k.1).2 + (if σ then 4 else 3) < F.len (D.rp k.1).1 := by cases σ <;> simp <;> omega
      have l2 : 8 * (D.rp k'.1).2 + (if σ' then 4 else 3) < F.len (D.rp k'.1).1 := by cases σ' <;> simp <;> omega
      obtain ⟨hx, hk⟩ := UF.pk_inj l1 l2 heq
      have hpk : D.rp k.1 = D.rp k'.1 := Prod.ext hx (by split_ifs at hk <;> omega)
      have hkk : k = k' := Fin.ext (ok.rp2 k.1 k.2 k'.1 k'.2 hpk)
      have hσ : σ = σ' := by cases σ <;> cases σ' <;> simp at hk ⊢ <;> omega
      exact Prod.ext hkk hσ
    · have ht := (mem_filter.1 (mem_coe.1 hv)).2
      simp only [tag] at ht
      rcases hst : Y.st v with _ | _ | _ | k | _ | _ | _ | _ <;> rw [hst] at ht <;> cases ht
      obtain ⟨c, hb, h2, h3, h4⟩ := ok.lok.of_r hst
      change v.2.1 < 8 * D.Zb at h2
      obtain ⟨hl, hk, hre⟩ := hrp' v.1 (v.2.1 / 8) k c hb (Nat.div_lt_of_lt_mul h2) h3
      refine ⟨(⟨k, hk⟩, decide (v.2.1 % 8 = 4)), mem_coe.2 (mem_univ _), ?_⟩
      dsimp only
      rw [hre]
      rcases h4 with h4 | h4
      · have hd : decide (v.2.1 % 8 = 4) = false := by simp [h4]
        rw [hd, if_neg (by simp), show 8 * (v.2.1 / 8) + 3 = v.2.1 by omega, UF.pk_self]
      · have hd : decide (v.2.1 % 8 = 4) = true := by simp [h4]
        rw [hd, if_pos rfl, show 8 * (v.2.1 / 8) + 4 = v.2.1 by omega, UF.pk_self]
  have h4 : (univ.filter fun v : F.P => tag v = 4).card = (univ.filter fun v : F.P => Y.st v = .g).card := by
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and, tag]; rcases Y.st v <;> simp
  have h5 : (univ.filter fun v : F.P => tag v = 5).card = (univ.filter fun v : F.P => Y.st v = .z).card := by
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and, tag]; rcases Y.st v <;> simp
  have h6 : (univ.filter fun v : F.P => tag v = 6).card = (univ.filter fun v : F.P => ∃ r i σ, Y.st v = .b r i σ).card := by
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and, tag]; rcases Y.st v <;> simp
  rw [h0, hT, hI, hR, h4, h5, h6, hn, hq] at hfib
  have hAn := Dsg.Wk.card_An D ok hK hL hjv hsn h1 hn
  change Z.nl + (14 * L + 517) * Fintype.card Z.An + 2 * m' + _ + _ + _ = H
  rw [hAn]
  linarith

include ok hK hjv hsn hn in
omit [Fintype Λ] [Fintype Ix] [Fintype C] [Fintype E] [Fintype St] [DecidableEq St] in
/-- Links of the rows correspond to the main packets whose parent is a main packet. -/
theorem Dsg.Wk.card_Ed_eq (nbs : ∀ γ σ u, F.Nbr u (D.sd K γ σ) → ∀ γ', D.ctr γ' ≠ u) :
    Fintype.card ((D.lay K s c₀ m').bulk D.tlt D.ctr jv sn q hL).Ed =
      ((univ.filter fun v : F.P => ∃ c, (D.lay K s c₀ m').mn v c).filter fun v => ∃ u, F.Par u v ∧ ∃ c, (D.lay K s c₀ m').mn u c).card := by
  let Y := D.lay K s c₀ m'
  let Z := Y.bulk D.tlt D.ctr jv sn q hL
  have ga := ok.gads (fun x y h => hK.gap x y (by omega) (by omega)) hK.flt
  have hm : Marks F.la F.lb hL (Y.mrk D.ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) :=
    ok.lok.marks ga hL hn hjv hsn
  let Mset := univ.filter fun v : F.P => ∃ c, Y.mn v c
  let Good := Mset.filter fun v => ∃ u, F.Par u v ∧ ∃ c, Y.mn u c
  change Fintype.card Z.Ed = Good.card
  have endOf : ∀ e : Z.Ed, ∃ v ∈ Good, ∃ u l, F.Par u v ∧ Jn F.la F.lb l u v ∧
      ((Y.mrk D.ctr jv sn u = some (e.1.1.1, .inl e.1.2.1.1, e.1.2.1.2) ∧
        Y.mrk D.ctr jv sn v = some (e.1.1.1, .inl e.1.2.2.1, e.1.2.2.2)) ∨
       (Y.mrk D.ctr jv sn v = some (e.1.1.1, .inl e.1.2.1.1, e.1.2.1.2) ∧
        Y.mrk D.ctr jv sn u = some (e.1.1.1, .inl e.1.2.2.1, e.1.2.2.2))) := fun e => by
    obtain ⟨he_eq, ⟨l, u, v, hjn, hu, hv⟩, -⟩ := rowM_ed e.2
    rw [← he_eq] at hu hv
    rcases UF.jn_iff.1 hjn with ⟨hp, -⟩ | ⟨hp, -⟩
    · exact ⟨v, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, e.1.1.1, mk_mn hv⟩, u, hp, e.1.1.1, mk_mn hu⟩, u, l, hp, hjn, .inl ⟨hu, hv⟩⟩
    · exact ⟨u, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, e.1.1.1, mk_mn hu⟩, v, hp, e.1.1.1, mk_mn hv⟩, v, l, hp, hjn.symm, .inr ⟨hu, hv⟩⟩
  choose ev hev using endOf
  rw [← card_univ]
  refine card_nbij ev (fun e _ => (hev e).1) (fun e _ e' _ heq => ?_) fun v hv => ?_
  · obtain ⟨-, u, l, hp, -, hor⟩ := hev e
    obtain ⟨-, u', l', hp', -, hor'⟩ := hev e'
    rw [← heq] at hp' hor'
    have huu : u = u' := UF.par_uniq hp hp'
    subst huu
    have dir_e := (rowM_ed e.2).2.2
    have dir_e' := (rowM_ed e'.2).2.2
    have hrho_e := (rowM_ed e.2).1
    have hrho_e' := (rowM_ed e'.2).1
    have same_pair : ∀ {a b : F.P} {c i j σ τ c' i' j' σ' τ'},
        (Y.mrk D.ctr jv sn a : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl i, σ) →
        (Y.mrk D.ctr jv sn b : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl j, τ) →
        (Y.mrk D.ctr jv sn a : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c', .inl i', σ') →
        (Y.mrk D.ctr jv sn b : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c', .inl j', τ') →
        c = c' ∧ ((i, σ), (j, τ)) = ((i', σ'), (j', τ')) := fun ha hb ha' hb' => by
      have h1 := Option.some.inj (ha.symm.trans ha')
      have h2 := Option.some.inj (hb.symm.trans hb')
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h1 h2
      exact ⟨h1.1, Prod.ext (Prod.ext h1.2.1 h1.2.2) (Prod.ext h2.2.1 h2.2.2)⟩
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hor' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · obtain ⟨hc, hp2⟩ := same_pair ha hb ha' hb'
      exact Subtype.ext (Prod.ext (Prod.ext hc (hrho_e.symm.trans (hp2.trans hrho_e'))) hp2)
    · have x1 := Option.some.inj (ha.symm.trans hb')
      have x2 := Option.some.inj (hb.symm.trans ha')
      simp only [Prod.mk.injEq, Sum.inl.injEq] at x1 x2
      have hc : e.1.1.1 = e'.1.1.1 := x1.1
      have h1 : e.1.2.1 = e'.1.2.2 := Prod.ext x1.2.1 x1.2.2
      have h2 : e.1.2.2 = e'.1.2.1 := Prod.ext x2.2.1 x2.2.2
      exfalso
      have hno_k : ∀ {x y : J₀ × Option Bool} {p q' : F.P},
          F.Par p q' →
          Y.mrk D.ctr jv sn p = some (e.1.1.1, .inl x.1, x.2) →
          Y.mrk D.ctr jv sn q' = some (e.1.1.1, .inl y.1, y.2) →
          Y.dir D.tlt D.ctr jv sn q L e.1.1.1 x y →
          Y.dir D.tlt D.ctr jv sn q L e.1.1.1 y x → False := fun hpar hx hy hd1 hd2 => by
        rcases hd2.2 with hkt | ⟨p', q', hpar', hx', hy'⟩
        · exact hkt hd1.1
        · have hp_eq := hm.inj _ _ _ hx' hy
          have hq_eq := hm.inj _ _ _ hy' hx
          rw [hp_eq, hq_eq] at hpar'
          exact UF.par_asymm hpar hpar'
      rw [← hrho_e] at dir_e; rw [← hrho_e'] at dir_e'
      have h_dir : Y.dir D.tlt D.ctr jv sn q L e.1.1.1 e.1.2.2 e.1.2.1 := by
        rw [hc, h1, h2]; exact dir_e'
      exact hno_k hp ha hb dir_e h_dir
    · exfalso
      have h1 := Option.some.inj (hb.symm.trans ha')
      have h2 := Option.some.inj (ha.symm.trans hb')
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h1 h2
      rw [← hrho_e] at dir_e; rw [← hrho_e'] at dir_e'
      have h_dir : Y.dir D.tlt D.ctr jv sn q L e.1.1.1 e.1.2.2 e.1.2.1 := by
        rw [h1.1, Prod.ext h1.2.1 h1.2.2, Prod.ext h2.2.1 h2.2.2]; exact dir_e'
      rcases dir_e.2 with hkt | ⟨p', q', hpar', hx', hy'⟩
      · exact hkt h_dir.1
      · have hp_eq := hm.inj _ _ _ hx' ha; have hq_eq := hm.inj _ _ _ hy' hb; rw [hp_eq, hq_eq] at hpar'; exact UF.par_asymm hp hpar'
    · obtain ⟨hc, hp2⟩ := same_pair hb ha hb' ha'
      exact Subtype.ext (Prod.ext (Prod.ext hc (hrho_e.symm.trans (by
        have := Prod.mk.inj hp2; exact (Prod.ext this.2 this.1).trans hrho_e'))) (by have := Prod.mk.inj hp2; exact Prod.ext this.2 this.1))
  · obtain ⟨hvm, u, hp, c', hum⟩ := mem_filter.1 (mem_coe.1 hv)
    obtain ⟨c, hvm'⟩ := (mem_filter.1 hvm).2
    obtain ⟨l, hl1, hl2⟩ := UF.lk_of hp
    have hjn : Jn F.la F.lb l u v := .inl ⟨hl1, hl2⟩
    obtain ⟨i, σ, hi⟩ := mn_mk (ctr := D.ctr) (jv := jv) (sn := sn) (q := q) (L := L) hum
    obtain ⟨j, τ, hj⟩ := mn_mk (ctr := D.ctr) (jv := jv) (sn := sn) (q := q) (L := L) hvm'
    have hcc : c' = c := (ok.lok.near hp (ok.lok.mk_base hi) (ok.lok.mk_base hj)).1
    subst hcc
    have hdir := Lay.bulk_dir ok.lok (D.tokW ok) hjv nbs c' (i, σ) (j, τ) l ⟨u, v, hjn, hi, hj⟩
    rcases hdir with hd | hd
    · let e : Z.Ed := ⟨((c', ((i, σ), (j, τ))), ((i, σ), (j, τ))), if_pos ⟨⟨l, u, v, hjn, hi, hj⟩, hd⟩⟩
      refine ⟨e, mem_univ _, ?_⟩
      obtain ⟨-, u', -, hp', -, hor⟩ := hev e
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hm.inj _ _ _ hb hj
      · exfalso; have hev' := hm.inj _ _ _ ha hi; have hu' := hm.inj _ _ _ hb hj; rw [hu', hev'] at hp'; exact UF.par_asymm hp hp'
    · let e : Z.Ed := ⟨((c', ((j, τ), (i, σ))), ((j, τ), (i, σ))), if_pos ⟨⟨l, v, u, hjn.symm, hj, hi⟩, hd⟩⟩
      refine ⟨e, mem_univ _, ?_⟩
      obtain ⟨-, u', -, hp', -, hor⟩ := hev e
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exfalso; have hu' := hm.inj _ _ _ ha hj; have hev' := hm.inj _ _ _ hb hi; rw [hu', hev'] at hp'; exact UF.par_asymm hp hp'
      · exact hm.inj _ _ _ ha hj

include ok hK hjv hsn h1 hn in
omit [Fintype C] [Fintype E] [Fintype St] [DecidableEq St] in
/-- Lower and upper bounds on `Z.nl - |Z.Ed|`. -/
theorem Dsg.Wk.card_Ed_bounds
    (cm : ∀ γ c, (D.lay K s c₀ m').st (D.ctr γ) = .m c → ∃ x z, D.base x = some c ∧ z < D.Zb ∧ D.bk m' x z = .sd γ)
    (nbs : ∀ γ σ u, F.Nbr u (D.sd K γ σ) → ∀ γ', D.ctr γ' ≠ u) :
    let Y := D.lay K s c₀ m'
    let Z := Y.bulk D.tlt D.ctr jv sn q hL
    Fintype.card Ix + Fintype.card Z.Ed ≤ Z.nl ∧
    Z.nl ≤ Fintype.card Z.Ed + Fintype.card Ix +
      (univ.filter fun v : F.P => Y.st v = .g).card +
      (univ.filter fun x : X => D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ D.base y = none).card +
      (univ.filter fun x : X => D.base x ≠ none ∧ ∃ a, F.up x = some (.inl a)).card := by
  let Y := D.lay K s c₀ m'
  let Z := Y.bulk D.tlt D.ctr jv sn q hL
  have ga := ok.gads (fun x y h => hK.gap x y (by omega) (by omega)) hK.flt
  have hm : Marks F.la F.lb hL (Y.mrk D.ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) :=
    ok.lok.marks ga hL hn hjv hsn
  let Mset := univ.filter fun v : F.P => ∃ c, Y.mn v c
  have hMcard : Mset.card = Z.nl := (Dsg.Wk.nl_card D ok hK hL hjv cm).symm
  let Good := Mset.filter fun v => ∃ u, F.Par u v ∧ ∃ c, Y.mn u c
  let Bad := Mset.filter fun v => ¬ ∃ u, F.Par u v ∧ ∃ c, Y.mn u c
  have hsplit : Good.card + Bad.card = Z.nl := by
    rw [← hMcard]; exact filter_card_add_filter_neg_card_eq_card _
  have hEd : Fintype.card Z.Ed = Good.card := Dsg.Wk.card_Ed_eq D ok hK hL hjv hsn hn nbs
  dsimp only
  change Fintype.card Ix + Fintype.card Z.Ed ≤ Z.nl ∧
    Z.nl ≤ Fintype.card Z.Ed + Fintype.card Ix +
      (univ.filter fun v : F.P => Y.st v = .g).card +
      (univ.filter fun x : X => D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ D.base y = none).card +
      (univ.filter fun x : X => D.base x ≠ none ∧ ∃ a, F.up x = some (.inl a)).card
  rw [hEd]
  constructor
  · -- Lower bound: `|Ix| ≤ Bad.card` from `.t i true (n₁-1) → .m (cr i)`
    have hlo : Fintype.card Ix ≤ Bad.card := by
      rw [← card_univ]
      refine card_le_card_of_injOn (fun i : Ix => F.pk (hh i) (8 * D.Zb + 2 * D.n₁ + 6)) (fun i _ => ?_) fun i _ i' _ heq => ?_
      · have hl : 8 * D.Zb + 2 * D.n₁ + 6 < F.len (hh i) := by
          rcases ok.lok.len _ _ (h1 i).1 with ⟨-, h⟩ | ⟨-, h⟩
          · change D.zk (hh i) = none at h; rw [(h1 i).2] at h; cases h
          · exact h (by change D.zk (hh i) ≠ none; rw [(h1 i).2]; simp)
        have hst : Y.st (F.pk (hh i) (8 * D.Zb + 2 * D.n₁ + 6)) = .m (cr i) := by
          rw [Lay.st_pk hl, show 8 * D.Zb + 2 * D.n₁ + 6 = 8 * Y.Zb + (2 * D.n₁ + 6) from by change _ = 8 * D.Zb + _; omega]
          rw [Lay.sa_zone (Y := Y) (h1 i).1, show Y.zk (hh i) = some i from (h1 i).2]
          show (if 2 * D.n₁ + 6 < D.n₁ then _ else if 2 * D.n₁ + 6 < D.n₁ + 6 then _ else if 2 * D.n₁ + 6 < 2 * D.n₁ + 6 then _ else .m (cr i) : Sts R D.G Ix ((j : Fin mJ) × Fin (n j)) K.J) = _
          simp [show ¬ 2 * D.n₁ + 6 < D.n₁ by omega, show ¬ 2 * D.n₁ + 6 < D.n₁ + 6 by omega]
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, cr i, .inl hst⟩, fun ⟨u, hpu, c', hum⟩ => ?_⟩
        have hup : u = F.pk (hh i) (8 * D.Zb + 2 * D.n₁ + 5) :=
          (UF.par_mid (by omega : 8 * D.Zb + 2 * D.n₁ + 5 + 1 < F.len (hh i))).1 hpu
        subst hup
        have htu : Y.st (F.pk (hh i) (8 * D.Zb + 2 * D.n₁ + 5)) = .t (cr i) i true (D.n₁ - 1) := by
          have hn1 : 0 < D.n₁ := ok.lok.n1
          have hlt5 : 8 * D.Zb + spl D.n₁ true (D.n₁ - 1) + 1 < F.len (hh i) :=
            ok.lok.spl_lt (Y := Y) (h1 i).1 (h1 i).2 (show D.n₁ - 1 < D.n₁ by omega) true
          have heq5 : 8 * D.Zb + 2 * D.n₁ + 5 = 8 * D.Zb + spl D.n₁ true (D.n₁ - 1) := by
            unfold spl; simp; omega
          rw [heq5, Lay.st_pk (Y := Y) (Nat.lt_of_succ_lt hlt5)]
          exact Lay.Ok.to_t (Y := Y) (h1 i).1 (h1 i).2 (show D.n₁ - 1 < Y.n₁ by change D.n₁ - 1 < D.n₁; omega) true
        rcases hum with h | ⟨γ, σ, h⟩ <;> rw [htu] at h <;> cases h
      · have hl : ∀ i, 8 * D.Zb + 2 * D.n₁ + 6 < F.len (hh i) := fun i => by
          rcases ok.lok.len (hh i) (cr i) (h1 i).1 with ⟨-, h⟩ | ⟨-, h⟩
          · change D.zk (hh i) = none at h
            exact absurd (h1 i).2 (by rw [h]; simp)
          · exact h (by show D.zk (hh i) ≠ none; rw [(h1 i).2]; simp)
        dsimp only at heq
        obtain ⟨hx, -⟩ := UF.pk_inj (hl i) (hl i') heq
        exact Option.some.inj ((h1 i).2.symm.trans ((congrArg D.zk hx).trans (h1 i').2))
    omega
  · -- Upper bound on `Bad.card`
    let B1 := Bad.filter fun v => ∃ u, F.Par u v ∧ Y.st u = .g ∧ D.base u.1 ≠ none
    let B2 := Bad.filter fun v => ∃ u i, F.Par u v ∧ ∃ c, Y.st u = .t c i true (D.n₁ - 1)
    let B3 := Bad.filter fun v => v.2.1 = 0 ∧ ∃ y, F.up v.1 = some (.inr y) ∧ D.base y = none
    let B4 := Bad.filter fun v => v.2.1 = 0 ∧ ∃ a, F.up v.1 = some (.inl a)
    have hcov : Bad ⊆ B1 ∪ (B2 ∪ (B3 ∪ B4)) := fun v hv => by
      obtain ⟨hvm, hno⟩ := mem_filter.1 hv
      obtain ⟨c, hvc⟩ := (mem_filter.1 hvm).2
      have hbv : D.base v.1 = some c := by rcases hvc with h | ⟨γ, σ, h⟩; exacts [ok.lok.base_m h, ok.lok.base_s h]
      rcases Nat.eq_zero_or_pos v.2.1 with h0 | hpos
      · rcases hup : F.up v.1 with _ | a | y
        · have hx := (F.top v.1).1 hup; rw [hx, ok.x0.2] at hbv; cases hbv
        · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hv, h0, a, hup⟩)))
        · rcases hby : D.base y with _ | c'
          · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hv, h0, y, hup, hby⟩)))
          · exfalso
            have hp : F.Par (F.lst y) v := .inr ⟨y, v.1, hup, rfl, by conv_lhs => rw [← UF.pk_self v, h0]⟩
            exact hno ⟨F.lst y, hp, c', .inl (by unfold UF.lst; rw [Lay.st_pk (UF.lst_lt y)]; exact ok.lok.last hby)⟩
      · obtain ⟨k, hk⟩ : ∃ k, v.2.1 = k + 1 := ⟨v.2.1 - 1, by omega⟩
        have hlt : k + 1 < F.len v.1 := hk ▸ v.2.2
        let u := F.pk v.1 k
        have hpu : F.Par u v := .inl ⟨v.1, k, hlt, rfl, by rw [← hk, UF.pk_self]⟩
        have hnb : Lay.Nb D.n₁ c (Y.st u) (Y.st v) :=
          (ok.lok.near hpu (show D.base u.1 = some c from hbv) hbv).2.2
        have hnu : ¬ Y.mn u c := fun h => hno ⟨u, hpu, c, h⟩
        have hvc' : Y.st v = .m c ∨ ∃ γ σ, Y.st v = .s γ σ c := hvc
        have hbu_ne : D.base u.1 ≠ none := by change D.base v.1 ≠ none; simp [hbv]
        revert hnu hvc'
        generalize hsu : Y.st u = su at hnb
        generalize hsv : Y.st v = sv at hnb
        intro hnu hvc'
        cases hnb with
        | gl => exact mem_union_left _ (mem_filter.2 ⟨hv, u, hpu, hsu, hbu_ne⟩)
        | gr => exact absurd hvc' (by rintro (h | ⟨_, _, h⟩) <;> cases h)
        | il =>
          exfalso
          have hsi : Y.sa v.1 k = .i := by
            rw [← Lay.st_pk (show k < F.len v.1 by omega)]; exact hsu
          obtain ⟨c', i', -, hz', hk1, hk2⟩ := ok.lok.of_i hsi
          change 8 * D.Zb + D.n₁ ≤ k at hk1
          change k < 8 * D.Zb + D.n₁ + 6 at hk2
          have hvst : Y.st v = if k + 1 - 8 * D.Zb < D.n₁ + 6 then Sts.i else Sts.t c i' true 0 := by
            have hn1 : 0 < D.n₁ := ok.lok.n1
            have hsub' : 8 * Y.Zb + (k + 1 - 8 * D.Zb) - 8 * D.Zb = k + 1 - 8 * D.Zb := by
              change 8 * D.Zb + (k + 1 - 8 * D.Zb) - 8 * D.Zb = _; omega
            rw [← UF.pk_self v, hk, Lay.st_pk (Y := Y) (by omega)]
            conv_lhs => rw [show k + 1 = 8 * Y.Zb + (k + 1 - 8 * D.Zb) from by change _ = 8 * D.Zb + _; omega]
            rw [Lay.sa_zone (Y := Y) hbv, hz']
            unfold Lay.zs
            change (if k + 1 - 8 * D.Zb < D.n₁ then _ else if k + 1 - 8 * D.Zb < D.n₁ + 6 then Sts.i else if k + 1 - 8 * D.Zb < 2 * D.n₁ + 6 then Sts.t c i' true (k + 1 - 8 * D.Zb - D.n₁ - 6) else Sts.m c) = _
            rw [if_neg (by omega)]
            by_cases h1 : k + 1 - 8 * D.Zb < D.n₁ + 6
            · rw [if_pos h1, if_pos h1]
            · rw [if_neg h1, if_neg h1, if_pos (by omega)]
              exact congrArg (Sts.t c i' true) (by omega)
          rw [hsv] at hvst
          split_ifs at hvst <;> rcases hvc' with h | ⟨_, _, h⟩ <;> rw [hvst] at h <;> cases h
        | ir => exact absurd hvc' (by rintro (h | ⟨_, _, h⟩) <;> cases h)
        | re => exact absurd hvc' (by rintro (h | ⟨_, _, h⟩) <;> cases h)
        | mm => exact absurd (.inl hsu) hnu
        | ms => exact absurd (.inl hsu) hnu
        | sm => exact absurd (.inr ⟨_, _, hsu⟩) hnu
        | td => exact absurd hvc' (by rintro (h | ⟨_, _, h⟩) <;> cases h)
        | tu => exact absurd hvc' (by rintro (h | ⟨_, _, h⟩) <;> cases h)
        | mt => exact absurd hvc' (by rintro (h | ⟨_, _, h⟩) <;> cases h)
        | tm i => exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hv, u, i, hpu, c, hsu⟩))
    have c1 : B1.card ≤ (univ.filter fun v : F.P => Y.st v = .g).card := by
      refine card_le_card_of_forall_subsingleton (fun v u => F.Par u v ∧ Y.st u = .g ∧ D.base u.1 ≠ none)
        (fun v hv => let ⟨u, h1, h2, h3⟩ := (mem_filter.1 hv).2; ⟨u, mem_filter.2 ⟨mem_univ _, h2⟩, h1, h2, h3⟩)
        fun u _ v₁ hv₁ v₂ hv₂ => ?_
      rcases hv₁.2.1 with ⟨x, k, hk, h1, h2⟩ | ⟨x, y, -, h1, h2⟩ <;>
        rcases hv₂.2.1 with ⟨x', k', hk', h1', h2'⟩ | ⟨x', y', -, h1', h2'⟩
      · obtain ⟨rfl, rfl⟩ := UF.pk_inj (by omega) (by omega) (h1.symm.trans h1'); exact h2.trans h2'.symm
      · exfalso
        have hst : Y.st u = .g := hv₁.2.2.1
        have hbu : D.base u.1 ≠ none := hv₁.2.2.2
        have hx' : u.1 = x' := congrArg Sigma.fst h1'
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hx' ▸ hbu)
        have hst2 : Y.st u = .m c := by rw [h1']; unfold UF.lst; rw [Lay.st_pk (UF.lst_lt x')]; exact ok.lok.last hc
        rw [hst] at hst2; cases hst2
      · exfalso
        have hst : Y.st u = .g := hv₁.2.2.1
        have hbu : D.base u.1 ≠ none := hv₁.2.2.2
        have hx' : u.1 = x := congrArg Sigma.fst h1
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hx' ▸ hbu)
        have hst2 : Y.st u = .m c := by rw [h1]; unfold UF.lst; rw [Lay.st_pk (UF.lst_lt x)]; exact ok.lok.last hc
        rw [hst] at hst2; cases hst2
      · exfalso
        have hbu : D.base u.1 ≠ none := hv₁.2.2.2
        have hx' : u.1 = x := congrArg Sigma.fst h1
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hx' ▸ hbu)
        have hst : Y.st u = .m c := by rw [h1]; unfold UF.lst; rw [Lay.st_pk (UF.lst_lt x)]; exact ok.lok.last hc
        rw [hv₁.2.2.1] at hst; cases hst
    have c2 : B2.card ≤ Fintype.card Ix := by
      rw [← card_univ]
      refine card_le_card_of_forall_subsingleton (fun v i => ∃ u, F.Par u v ∧ ∃ c, Y.st u = .t c i true (D.n₁ - 1))
        (fun v hv => let ⟨u, i, h⟩ := (mem_filter.1 hv).2; ⟨i, mem_univ _, u, h⟩)
        fun i _ v₁ hv₁ v₂ hv₂ => by
          obtain ⟨u₁, hp₁, c₁, ht₁⟩ := hv₁.2
          obtain ⟨u₂, hp₂, c₂, ht₂⟩ := hv₂.2
          obtain ⟨hb₁, hz₁, hw₁, e₁⟩ := ok.lok.of_t ht₁
          obtain ⟨hb₂, hz₂, hw₂, e₂⟩ := ok.lok.of_t ht₂
          have hx : u₁.1 = u₂.1 := ok.zk2 u₁.1 u₂.1 i hz₁ hz₂
          have hu : u₁ = u₂ := by rw [← UF.pk_self u₁, ← UF.pk_self u₂, e₁, e₂, hx]
          subst hu
          have hlt := ok.lok.spl_lt hb₁ hz₁ hw₁ true
          have not_lst : ∀ x, u₁ = F.lst x → False := fun x hx' => by
            have hf : u₁.1 = x := congrArg Sigma.fst hx'
            have hs : u₁.2.1 = F.len x - 1 := by
              rw [hx']; unfold UF.lst; exact UF.pk_snd (UF.lst_lt x)
            rw [← hf] at hs; omega
          rcases hp₁ with ⟨x, k, hk, h1, h2⟩ | ⟨x, y, -, h1, h2⟩ <;>
            rcases hp₂ with ⟨x', k', hk', h1', h2'⟩ | ⟨x', y', -, h1', h2'⟩
          · obtain ⟨rfl, rfl⟩ := UF.pk_inj (by omega) (by omega) (h1.symm.trans h1'); exact h2.trans h2'.symm
          · exact (not_lst x' h1').elim
          · exact (not_lst x h1).elim
          · exact (not_lst x h1).elim
    have c3 : B3.card ≤ (univ.filter fun x : X => D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ D.base y = none).card := by
      refine card_le_card_of_injOn (fun v : F.P => v.1) (fun v hv => ?_) fun v₁ hv₁ v₂ hv₂ heq => ?_
      · obtain ⟨hvm, h0, y, hup, hby⟩ := mem_filter.1 hv
        obtain ⟨c, hvc⟩ := (mem_filter.1 (mem_filter.1 hvm).1).2
        have hbv : D.base v.1 = some c := by rcases hvc with h | ⟨γ, σ, h⟩; exacts [ok.lok.base_m h, ok.lok.base_s h]
        exact mem_filter.2 ⟨mem_univ _, by rw [hbv]; simp, y, hup, hby⟩
      · have h1 := (mem_filter.1 hv₁).2.1
        have h2 := (mem_filter.1 hv₂).2.1
        dsimp only at heq
        rw [← UF.pk_self v₁, ← UF.pk_self v₂, h1, h2, heq]
    have c4 : B4.card ≤ (univ.filter fun x : X => D.base x ≠ none ∧ ∃ a, F.up x = some (.inl a)).card := by
      refine card_le_card_of_injOn (fun v : F.P => v.1) (fun v hv => ?_) fun v₁ hv₁ v₂ hv₂ heq => ?_
      · obtain ⟨hvm, h0, a, hup⟩ := mem_filter.1 hv
        obtain ⟨c, hvc⟩ := (mem_filter.1 (mem_filter.1 hvm).1).2
        have hbv : D.base v.1 = some c := by rcases hvc with h | ⟨γ, σ, h⟩; exacts [ok.lok.base_m h, ok.lok.base_s h]
        exact mem_filter.2 ⟨mem_univ _, by rw [hbv]; simp, a, hup⟩
      · have h1 := (mem_filter.1 hv₁).2.1
        have h2 := (mem_filter.1 hv₂).2.1
        dsimp only at heq
        rw [← UF.pk_self v₁, ← UF.pk_self v₂, h1, h2, heq]
    have hcov_c := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
    omega

include ok hK hjv in
omit [Fintype Ix] [Fintype C] [Fintype E] [DecidableEq J₀] [Fintype St] [DecidableEq St] in
/-- Upper bound on `|Z.V 1|`: each `V 1` vertex owns a distinct `.sd` block in a long row unit. -/
theorem Dsg.Wk.card_V1_le :
    Fintype.card (((D.lay K s c₀ m').bulk D.tlt D.ctr jv sn q hL).V 1) ≤
      (univ.filter fun x : X => D.lg x ∧ D.base x ≠ none).card * D.Zb := by
  let Y := D.lay K s c₀ m'
  let Z := Y.bulk D.tlt D.ctr jv sn q hL
  let Cset := univ.filter fun γ : D.G => ∃ c, Y.st (D.ctr γ) = .m c
  have hv1 : Fintype.card (Z.V 1) = Cset.card := by
    rw [← card_univ]
    have h := Lay.V_card (T := D.tlt) (sn := sn) (q := q) (hL := hL) (J₀ := J₀) ok.lok hjv
      (fun γ c hm => by
        have hmg := ok.mg_of hm
        have h1 := ok.ho1 γ (hd_mg ok hmg)
        exact ⟨_, _, ok.main_ho hmg (ok.lok.base_m hm), by change (D.ho γ).2 < D.Zb; omega, ok.bk_sd hmg rfl⟩)
      1 (.inr rfl) (fun _ => True)
    have hv1' : (univ : Finset (Z.V 1)).card = (univ.filter fun v : F.P => (∃ c, Y.st v = .m c) ∧ ∃ γ, D.ctr γ = v).card := by
      convert h using 2
      · ext x; simp
      · ext v; simp; exact fun _ => Iff.rfl
    rw [hv1']
    symm
    refine card_nbij D.ctr (fun γ hγ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hγ).2, γ, rfl⟩)
      (fun γ _ γ' _ heq => (ok.gads (fun x y h => hK.gap x y (by omega) (by omega)) hK.flt).inj heq)
      fun v hv => by
        obtain ⟨-, h1, γ, rfl⟩ := mem_filter.1 (mem_coe.1 hv)
        exact ⟨γ, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1⟩), rfl⟩
  rw [hv1]
  let S := (univ.filter fun x : X => D.lg x ∧ D.base x ≠ none) ×ˢ range D.Zb
  have hS : S.card = (univ.filter fun x : X => D.lg x ∧ D.base x ≠ none).card * D.Zb := by
    rw [card_product, card_range]
  rw [← hS]
  refine card_le_card_of_injOn D.ho (fun γ hγ => ?_) fun γ hγ γ' hγ' heq => ?_
  · obtain ⟨c, hc⟩ := (mem_filter.1 hγ).2
    have hmg := ok.mg_of hc
    have h1 := ok.ho1 γ (hd_mg ok hmg)
    have h2 := ok.main_ho hmg (ok.lok.base_m hc)
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1.1, by simp [h2]⟩, mem_range.2 (by omega)⟩
  · have h1 := ok.mg_of (mem_filter.1 (mem_coe.1 hγ)).2.choose_spec
    have h2 := ok.mg_of (mem_filter.1 (mem_coe.1 hγ')).2.choose_spec
    exact ok.ho2 γ γ' (hd_mg ok h1) (hd_mg ok h2) heq

end DsgCounts
end LargeTrees.LongChains
