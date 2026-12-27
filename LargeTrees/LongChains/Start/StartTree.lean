import LargeTrees.LongChains.Deficits.PrescribedResidues
import LargeTrees.LongChains.Ports.Labels

/-!
# Classes 3/4: the start tree (Younso, `bounded_degree_arbitrary_chains.tex` §§2–3)

`Seed.extendIn`: the tail is continued by an even path whose labels go between the two old bands. `Presc.start`: a core with prescribed
contacts and tip, continued by a path with prescribed contacts at the positions `M` (forward start), or not continued (backward start).
`Seed.embed`: the labelling as a function on the vertices of the tree. `lift_labels`, `contact_rank`, `tip_rank`: translation into the start
data of `Lift`.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset
open scoped Classical

variable {V : Type*} {T : SimpleGraph V} {Mk : Set V} {D : ℕ}

theorem Seed.extendIn {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ} (S : Seed T C r f t ρ n a) {p z : ℕ} {v : ℕ → ℕ} (E : IsEO p 0 z v) (hp : z < p) (ht : ρ t < a) (hz : z = a - 1 - ρ t) :
    ∃ f' ρ', Seed T C r f' (t+2*p) ρ' (n+2*p) (p+a) ∧ (∀ u ∈ C, f' u = if f u < a then f u else f u + 2*p) ∧ (∀ k ≤ t, ρ' k = if ρ k < a then ρ k else ρ k + 2*p) ∧
      ∀ h < 2*p, ρ' (t+1+h) = if h % 2 = 0 then a + 2*p - 1 - v h else a + v h := by
  have hi : inv n a (ρ t) = z := by rw [inv, if_pos ht, hz]
  have ha := S.alpha.cut_le
  have key : ∀ x < n, inv (n+(2*p+0)) (p+a) (inv n a x + p) = if x < a then x else x + 2*p := fun x hx => by unfold inv; split_ifs <;> omega
  refine ⟨_, _, ((S.invert).extend (E.isAlpha (by omega)) (by omega) (by show inv n a (ρ t) < a; omega) (by rw [E.rank_first]; show _ = p + inv n a (ρ t); rw [hi])
    (by show p + inv n a (ρ t) < _; omega)).invert, fun u hu => key _ (S.f_lt hu), fun k hk => ?_, fun h hh => ?_⟩
  · show inv _ _ (tcat t _ _ _ k) = _
    rw [tcat_le hk]; exact key _ (S.ρ_lt hk)
  · have hv := E.bound (by omega) (show h < 2*p+0 from hh)
    show inv _ _ (tcat t _ _ _ (t+1+h)) = _
    rw [tcat_gt]
    unfold raise rank inv
    split_ifs at hv ⊢ <;> omega

/-- **START.** -/
theorem Presc.start {C : Finset V} {r : V} {K : ℕ} {side : V → Prop} {n₀ : ℕ} (h : Presc T Mk D C r K side (n₀ % 2)) (hD : D % 2 = 1) {x₀ : V} (hx : x₀ ∈ C) (hu : IsCoprime (cf T C r x₀) D)
    (hM0 : ∀ v ∈ C, v ∉ Mk → cf T C r v = 0) {k G X p : ℕ} (hn : (7*K+6*X+6)*(C.card + D) ≤ n₀) (hX : Kb k*(2*G+4+D) ≤ X*D) (M : Finset ℕ) (hMk : M.card ≤ k)
    (hend : ∀ h ∈ M, n₀ + 2 ≤ h/2 ∧ h/2 + 4*n₀ ≤ p) (gap : ∀ h ∈ M, ∀ h' ∈ M, h/2 ≤ h'/2 → h'/2 ≤ h/2 + G ∨ h/2 + 4*n₀ ≤ h'/2) (hp : p = 0 ∨ n₀ < p) (τ : V → ℤ) (σ : ℤ) (τ' : ℕ → ℤ) :
    ∃ f ρ a, Seed T C r f (n₀ + 2*p - C.card) ρ (n₀ + 2*p) a ∧ ρ (n₀ + 2*p - C.card) < a ∧ (∀ v ∈ C, f v < a ↔ side v) ∧ (∀ v ∈ C, v ∈ Mk → v ≠ x₀ → (D:ℤ) ∣ dz a (f v) - τ v) ∧
      (∀ v ∈ C, (X*D:ℤ) ≤ dz a (f v) ∧ X*D ≤ f v ∧ f v + X*D < n₀ + 2*p) ∧
      ((X*D:ℤ) ≤ dz a (ρ (n₀ + 2*p - C.card)) ∧ dz a (ρ (n₀ + 2*p - C.card)) < n₀ ∧ (D:ℤ) ∣ dz a (ρ (n₀ + 2*p - C.card)) - σ) ∧
      ∀ h ∈ M, (D:ℤ) ∣ dz a (ρ (n₀ - C.card + 1 + h)) - τ' h ∧ (ρ (n₀ - C.card + 1 + h) < a ↔ h % 2 = 1) ∧ X*D ≤ ρ (n₀ - C.card + 1 + h) ∧ ρ (n₀ - C.card + 1 + h) + X*D < n₀ + 2*p := by
  obtain ⟨f, t, ρ, a, S, h1, h2, h3, h4, h5, h6, h7⟩ := h.exact_tip (by omega) X (fun v => τ v - p) σ rfl hn hx hu hM0
  obtain ⟨g1, g2⟩ := cut_eq S h1
  have ha := S.alpha.cut_le
  have hcard : (C.filter fun v => f v < a).card ≤ C.card := card_filter_le _ _
  have hbig : 6*(X*D) + 6*(C.card + D) ≤ n₀ := le_trans (le_trans (by
    have : X*D ≤ X*(C.card+D) := Nat.mul_le_mul_left _ (by omega)
    calc 6*(X*D) + 6*(C.card + D) ≤ 6*(X*(C.card+D)) + 6*(C.card+D) := by omega
      _ = (6*X+6)*(C.card+D) := by ring) (Nat.mul_le_mul_right _ (show 6*X+6 ≤ 7*K+6*X+6 by omega))) hn
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X*D := ⟨_, rfl⟩
  have hYc : (X*D:ℤ) = Y := by rw [hY]; push_cast; ring
  rw [← hY] at h5 hbig hX ⊢
  rw [hYc] at h6 ⊢
  simp only [← hY, hYc] at h4
  have hzt : dz a (ρ t) = ((a - 1 - ρ t : ℕ) : ℤ) := by rw [dz, if_pos h1]; omega
  obtain ⟨z, hz⟩ : ∃ z, z = a - 1 - ρ t := ⟨_, rfl⟩
  rw [hzt, ← hz] at h6 h7
  have hn0p : 1 ≤ n₀ := by omega
  have hhigh : Y < n₀ - a := by omega
  rcases hp with rfl | hp
  · have hM : ∀ h ∉ (∅ : Finset ℕ), h ∉ M := fun h _ hh => by have := hend h hh; omega
    rw [show n₀ + 2*0 - C.card = t by omega, show n₀ + 2*0 = n₀ by omega]
    refine ⟨f, ρ, a, S, h1, h2, fun v hv hm hne => by have := h3 v hv hm hne; simpa using this, h4, ⟨by rw [hzt, ← hz]; exact h6, by rw [hzt, ← hz]; omega, by rw [hzt, ← hz]; exact h7⟩, fun h hh => absurd hh (hM h (not_mem_empty h))⟩
  · obtain ⟨v, E, hv⟩ := interp hD (k := k) (G := G) (t := z) (by omega) M.card hMk M p (fun h => p - 1 - τ' h) rfl (by omega) (fun h hh => by have := hend h hh; omega)
      (fun h hh h' hh' hle => by have := gap h hh h' hh' hle; omega)
    obtain ⟨f', ρ', S', e1, -, e3⟩ := Seed.extendIn S E (by omega) h1 hz
    have htip : ρ' (t+2*p) = a + p - 1 - z := by
      have h8 := e3 (2*p-1) (by omega)
      have h9 := E.stop
      rw [show 2*p+0-1 = 2*p-1 by omega] at h9
      rw [if_neg (by omega), h9, show t+1+(2*p-1) = t+2*p by omega] at h8
      omega
    have hdt : dz (p+a) (ρ' (t+2*p)) = z := by rw [htip, dz, if_pos (by omega)]; omega
    have hdf : ∀ u ∈ C, dz (p+a) (f' u) = dz a (f u) + p := fun u hu => by rw [e1 u hu]; unfold dz; split_ifs <;> omega
    rw [show n₀ + 2*p - C.card = t + 2*p by omega, show n₀ - C.card = t by omega]
    refine ⟨f', ρ', p+a, S', by omega, fun u hu => ?_, fun u hu hm hne => ?_, fun u hu => ?_, ⟨by rw [hdt]; exact h6, by rw [hdt]; omega, by rw [hdt]; exact h7⟩, fun h hh => ?_⟩
    · rw [← h2 u hu, e1 u hu]; split_ifs <;> omega
    · rw [hdf u hu]; have := h3 u hu hm hne; convert this using 1; ring
    · obtain ⟨i1, i2, i3⟩ := h4 u hu
      rw [hdf u hu, e1 u hu]
      refine ⟨by omega, ?_, ?_⟩ <;> split_ifs <;> omega
    · have hb := hend h hh
      have hvb := E.bound (by omega) (show h < 2*p+0 by omega)
      have h8 := hv h hh
      have hvp : v h < p := by split_ifs at hvb <;> omega
      rw [e3 h (by omega)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h9 : dz (p+a) (if h % 2 = 0 then a + 2*p - 1 - v h else a + v h) = p - 1 - v h := by unfold dz; split_ifs <;> omega
        rw [h9]; have := (dvd_neg.2 h8); convert this using 1; ring
      all_goals split_ifs <;> omega

/-- The labelling as a function on the tree. -/
theorem Seed.embed {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ} (S : Seed T C r f t ρ n a) {w : ℕ → V} (w0 : w 0 = r) (wadj : ∀ k < t, T.Adj (w k) (w (k+1))) (winj : Set.InjOn w (Set.Iic t))
    (wC : ∀ k, 1 ≤ k → k ≤ t → w k ∉ C) {A : Finset V} (hA : ∀ v, v ∈ A ↔ v ∈ C ∨ ∃ k < t, w (k+1) = v) : ∃ φ : V → ℕ, (∀ v ∈ C, φ v = f v) ∧ (∀ k ≤ t, φ (w k) = ρ k) ∧ A.val.map φ = Multiset.range n ∧
      ∃ EA : Multiset (V × V), (∀ y ∈ EA, y.1 ∈ A ∧ y.2 ∈ A ∧ T.Adj y.1 y.2 ∧ φ y.1 < a ∧ a ≤ φ y.2) ∧ EA.map (fun y => φ y.2 - φ y.1) = lens n := by
  obtain rfl : A = C ∪ (range t).image fun k => w (k+1) := by ext v; rw [hA, mem_union, mem_image]; simp only [mem_range]
  obtain ⟨φ, hφ⟩ : ∃ φ : V → ℕ, φ = fun v => if v ∈ C then f v else ρ (Function.invFunOn w (Set.Iic t) v) := ⟨_, rfl⟩
  have p1 : ∀ v ∈ C, φ v = f v := fun v hv => by rw [hφ]; exact if_pos hv
  have p2 : ∀ k ≤ t, φ (w k) = ρ k := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [w0, p1 r S.root, S.base]
    · rw [hφ]; simp only; rw [if_neg (wC k h0 hk), winj.leftInvOn_invFunOn (Set.mem_Iic.2 hk)]
  have hdis : Disjoint C ((range t).image fun k => w (k+1)) := disjoint_right.2 fun v hv => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hv; exact wC _ (by omega) (by have := mem_range.1 hk; omega)
  have hinj : Set.InjOn (fun k => w (k+1)) (range t : Set ℕ) := fun x hx y hy hxy => by
    have := winj (Set.mem_Iic.2 (by have := mem_range.1 (mem_coe.1 hx); omega)) (Set.mem_Iic.2 (by have := mem_range.1 (mem_coe.1 hy); omega)) hxy; omega
  refine ⟨φ, p1, p2, ?_, ?_⟩
  · rw [← disjUnion_eq_union _ _ hdis]
    show Multiset.map φ (C.val + ((range t).image fun k => w (k+1)).val) = _
    rw [Multiset.map_add, image_val_of_injOn hinj, Multiset.map_map, ← S.alpha.labels, seedL]
    congr 1
    · exact Multiset.map_congr rfl p1
    · exact Multiset.map_congr rfl fun k hk => p2 _ (by have := Multiset.mem_range.1 hk; omega)
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = (inner T C).val + (Multiset.range t).map fun k => s(w k, w (k+1)) := ⟨_, rfl⟩
  have hw : ∀ k ≤ t, w k ∈ C ∪ (range t).image (fun k => w (k+1)) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [w0]; exact mem_union_left _ S.root
    · exact mem_union_right _ (mem_image.2 ⟨k-1, mem_range.2 (by omega), by rw [show k-1+1 = k by omega]⟩)
  have hmap : E0.map (Sym2.map φ) = seedE T C f t ρ := by
    rw [hE0, Multiset.map_add, seedE, Multiset.map_map]
    congr 1
    · refine Multiset.map_congr rfl fun e he => ?_
      induction e using Sym2.inductionOn with
      | _ x y => obtain ⟨hx, hy, -⟩ := mem_inner.1 (mem_def.2 he); rw [Sym2.map_pair_eq, Sym2.map_pair_eq, p1 x hx, p1 y hy]
    · rw [pathE, Nat.add_sub_cancel]
      exact Multiset.map_congr rfl fun k hk => by have := Multiset.mem_range.1 hk; show s(φ (w k), φ (w (k+1))) = _; rw [p2 k (by omega), p2 (k+1) (by omega)]
  have hadj : ∀ e ∈ E0, ∀ x y, e = s(x, y) → x ∈ C ∪ (range t).image (fun k => w (k+1)) ∧ y ∈ C ∪ (range t).image (fun k => w (k+1)) ∧ T.Adj x y := fun e he x y hxy => by
    rw [hE0] at he
    rcases Multiset.mem_add.1 he with he | he
    · rw [hxy] at he; obtain ⟨hx, hy, h⟩ := mem_inner.1 (mem_def.2 he); exact ⟨mem_union_left _ hx, mem_union_left _ hy, h⟩
    · obtain ⟨k, hk, hk'⟩ := Multiset.mem_map.1 he
      have hk := Multiset.mem_range.1 hk
      rw [hxy] at hk'
      rcases Sym2.eq_iff.1 hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hw _ (by omega), hw _ (by omega), wadj k hk⟩
      · exact ⟨hw _ (by omega), hw _ (by omega), (wadj k hk).symm⟩
  have hor : ∀ e : Sym2 V, ∃ q : V × V, e ∈ E0 → s(q.1, q.2) = e ∧ φ q.1 < a ∧ a ≤ φ q.2 := fun e => by
    induction e using Sym2.inductionOn with
    | _ x y =>
      by_cases he : s(x, y) ∈ E0
      · obtain ⟨u, v, huv, hu, hv, -⟩ := S.alpha.cross (Sym2.map φ s(x, y)) (hmap ▸ Multiset.mem_map_of_mem _ he)
        rw [Sym2.map_pair_eq] at huv
        rcases Sym2.eq_iff.1 huv with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact ⟨(x, y), fun _ => ⟨rfl, by simp only; omega, by simp only; omega⟩⟩
        · exact ⟨(y, x), fun _ => ⟨Sym2.eq_swap, by simp only; omega, by simp only; omega⟩⟩
      · exact ⟨(x, y), fun h => absurd h he⟩
  choose o ho using hor
  refine ⟨E0.map o, fun y hy => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨q1, q2, q3⟩ := ho e he
    obtain ⟨q4, q5, q6⟩ := hadj e he _ _ q1.symm
    exact ⟨q4, q5, q6, q2, q3⟩
  · rw [Multiset.map_map, ← S.alpha.lengths, ← hmap, Multiset.map_map]
    refine Multiset.map_congr rfl fun e he => ?_
    obtain ⟨q1, q2, q3⟩ := ho e he
    show φ (o e).2 - φ (o e).1 = len (Sym2.map φ e)
    conv_rhs => rw [← q1]
    rw [Sym2.map_pair_eq, len_mk]; omega

/-! ### Translation into the start data of `Lift` -/

/-- Labels of the start: the upper band is raised by `S`. -/
def up (a : ℕ) (S : ℤ) (z : ℕ) : ℤ := if z < a then (z:ℤ) else z + S

theorem lift_labels {A : Finset V} {φ : V → ℕ} {EA : Multiset (V × V)} {m a n : ℕ} {S : ℤ} (hS : 0 ≤ S) (h1 : A.val.map φ = Multiset.range m) (ha : a ≤ m) (h2 : ∀ y ∈ EA, φ y.1 < a ∧ a ≤ φ y.2)
    (h3 : EA.map (fun y => φ y.2 - φ y.1) = lens m) (hn : (n:ℤ) = m + S) :
    A.val.map (fun v => up a S (φ v)) = (Ico (0:ℤ) a).val + (Ico (a + S) (n:ℤ)).val ∧ EA.map (fun y => |up a S (φ y.1) - up a S (φ y.2)|) = (Ico (S+1) (n:ℤ)).val := by
  constructor
  · rw [show A.val.map (fun v => up a S (φ v)) = (A.val.map φ).map (up a S) from (Multiset.map_map (up a S) φ A.val).symm, h1]
    refine Multiset.Nodup.ext ((Multiset.nodup_range m).map_on fun x _ y _ h => by unfold up at h; split_ifs at h <;> omega) (Multiset.nodup_add.2 ⟨nodup _, nodup _, Multiset.disjoint_left.2 fun hx hy => ?_⟩) |>.2 fun x => ?_
    · have h4 := mem_Ico.1 (mem_def.2 hx); have h5 := mem_Ico.1 (mem_def.2 hy); omega
    · rw [Multiset.mem_map, Multiset.mem_add, ← mem_def, ← mem_def, mem_Ico, mem_Ico]
      constructor
      · rintro ⟨z, hz, rfl⟩; have := Multiset.mem_range.1 hz; unfold up; split_ifs <;> omega
      · rintro (h | h)
        · exact ⟨x.toNat, Multiset.mem_range.2 (by omega), by unfold up; rw [if_pos (by omega)]; omega⟩
        · exact ⟨(x - S).toNat, Multiset.mem_range.2 (by omega), by unfold up; rw [if_neg (by omega)]; omega⟩
  · have h4 : EA.map (fun y => |up a S (φ y.1) - up a S (φ y.2)|) = (lens m).map fun d : ℕ => (d:ℤ) + S := by
      refine Eq.trans ?_ (congrArg (Multiset.map fun d : ℕ => (d:ℤ) + S) h3)
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun y hy => ?_
      obtain ⟨h5, h6⟩ := h2 y hy
      show |up a S (φ y.1) - up a S (φ y.2)| = ((φ y.2 - φ y.1 : ℕ):ℤ) + S
      unfold up; rw [if_pos h5, if_neg (by omega), abs_of_nonpos (by omega)]; omega
    rw [h4]
    refine Multiset.Nodup.ext ((nodup_lens m).map fun x y h => by have h : (x:ℤ) + S = y + S := h; omega) (nodup _) |>.2 fun x => ?_
    rw [Multiset.mem_map, ← mem_def, mem_Ico]
    constructor
    · rintro ⟨d, hd, rfl⟩; have := mem_lens.1 hd; omega
    · intro h; exact ⟨(x - S).toNat, mem_lens.2 (by omega), by omega⟩

/-- Residue of the deficit of a contact on each side. -/
noncomputable def cres (W e b : ℤ) (low : Prop) : ℤ := if low then -1 - e - W/2 - b else W/2 + b - e

/-- Quotient rank of a contact. -/
theorem contact_rank {H : ℕ} {W e b : ℤ} (he : 0 ≤ e) (hb : 0 ≤ b) (hW : 2*b + 2*e ≤ W) {a z : ℕ} (h : (2*W+1) ∣ dz a z - cres W e b (z < a)) :
    ∃ γ : ℤ, up a (H*(2*W+1) + 2*e) z = a + ((2*W+1)*γ + e + W/2 + b) ∧ (z < a → γ ≤ -1 ∧ dz a z = -1 - (2*W+1)*γ - e - W/2 - b) ∧ (a ≤ z → H ≤ γ ∧ dz a z = (2*W+1)*(γ - H) + W/2 + b - e) := by
  obtain ⟨m, hm⟩ := h
  have hd : 0 ≤ dz a z := by unfold dz; split_ifs <;> omega
  by_cases hz : z < a
  · rw [cres, if_pos hz] at hm
    have hm1 : 0 < m := (mul_pos_iff_of_pos_left (by omega : 0 < 2*W+1)).1 (by omega)
    refine ⟨-m, ?_, fun _ => ⟨by omega, by linear_combination hm⟩, fun h => absurd hz (by omega)⟩
    rw [dz, if_pos hz] at hm
    rw [up, if_pos hz]; linear_combination -hm
  · rw [cres, if_neg hz] at hm
    have hm1 : -1 < m := lt_of_not_le fun hc => by
      have : (2*W+1)*m ≤ (2*W+1)*(-1) := mul_le_mul_of_nonneg_left hc (by omega)
      omega
    refine ⟨H + m, ?_, fun h => absurd h hz, fun _ => ⟨by omega, by linear_combination hm⟩⟩
    rw [dz, if_neg hz] at hm
    rw [up, if_neg hz]; linear_combination hm

/-- Quotient depth of the exceptional singleton. -/
theorem tip_rank {W e b : ℤ} (he : 0 ≤ e) (hb : 0 ≤ b) (hW : 2*b + 2*e ≤ W) {a z : ℕ} (hz : z < a) (h : (2*W+1) ∣ dz a z - (-1 + e - W/2 - b)) :
    ∃ q : ℕ, 1 ≤ q ∧ dz a z = (2*W+1)*q - 1 + e - W/2 - b ∧ ∀ H : ℕ, 2*q ≤ H → |up a (H*(2*W+1) + 2*e) z - (a + port H W e (2*q-1) b)| = H*(2*W+1) + 2*e := by
  obtain ⟨m, hm⟩ := h
  have hd : 0 ≤ dz a z := by unfold dz; split_ifs; omega
  have hW1 : 0 ≤ W/2 := by omega
  have hm1 : 0 < m := (mul_pos_iff_of_pos_left (by omega : 0 < 2*W+1)).1 (by omega)
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = q := ⟨m.toNat, by omega⟩
  refine ⟨q, by omega, by linear_combination hm, fun H hH => ?_⟩
  rw [dz, if_pos hz] at hm
  have hr : ((rk H (2*q-1) : ℕ) : ℤ) = H - q := by unfold rk; rw [if_neg (by omega)]; omega
  have h0 : up a (H*(2*W+1) + 2*e) z - (a + port H W e (2*q-1) b) = -(H*(2*W+1) + 2*e) := by
    rw [up, if_pos hz, port, hr]; linear_combination -hm
  rw [h0, abs_neg, abs_of_nonneg]; have : 0 ≤ (H:ℤ)*(2*W+1) := mul_nonneg (by omega) (by omega)
  omega

end LargeTrees.LongChains
