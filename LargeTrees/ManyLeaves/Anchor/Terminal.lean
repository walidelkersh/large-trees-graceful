import LargeTrees.ManyLeaves.Anchor.Extend

/-!
# Anchor, module 4: terminal forests

At a labelled vertex `w` with label `p > 0`, children are labelled in pairs `y, p - y` with
`p/3 < y < 2p/3` (`Good.pair`) and at most one half `p/2` (`Good.half1`). Both gadgets are
locally balanced: labels `{y, p-y}` and lengths `{p-y, y}`; label `p/2` and length `p/2`.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

variable {s : ℕ} {par : ℕ → ℕ} {h : ℕ} {st : St}

/-- Current seeds: level-0 labels and pending `H`. -/
def seedSet (st : St) : Finset ℤ :=
  (st.Lb.filter fun v => v ≠ 0 ∧ st.lv v = 0).image st.f ∪ st.act.image fun k => (st.Q k).1

def nseeds (st : St) : ℕ := (st.Lb.filter fun v => v ≠ 0 ∧ st.lv v = 0).card + st.act.card

theorem card_seedSet (st : St) : (seedSet st).card ≤ nseeds st :=
  (card_union_le _ _).trans (add_le_add card_image_le card_image_le)

theorem mem_seedSet_v {v : ℕ} (hv : v ∈ st.Lb) (hv0 : v ≠ 0) (hl : st.lv v = 0) :
    st.f v ∈ seedSet st :=
  mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hv, hv0, hl⟩))

theorem mem_seedSet_q {k : ℕ} (hk : k ∈ st.act) : (st.Q k).1 ∈ seedSet st :=
  mem_union_right _ (mem_image_of_mem _ hk)

/-- Number of fresh-parameter constraints for `m` new forms against `X` old seeds. -/
def ncon (h m X : ℕ) : ℕ := 2 * (h + 1) * m * X + (h + 1) * m * m

theorem pair_bal (y p : ℤ) (hy : 0 < y) (hyp : y < p) :
    ({y, p - y} : Multiset ℤ) = {|y - p|, |p - y - p|} := by
  rw [abs_of_neg (by linarith), show p - y - p = -y by ring, abs_neg, abs_of_pos hy, neg_sub]
  exact Multiset.pair_comm _ _

/-- **Pair.** Two unlabelled children `u₁, u₂` of a labelled `w` (label `p`, `2^e ∣ p`) get labels
`y, p - y` with `p < 3y < 2p`, `2^e ∣ y`, fresh. -/
theorem Good.pair (hg : Good s par h st) {w u₁ u₂ : ℕ} (e : ℕ) (hw : w ∈ st.Lb) (hw0 : w ≠ 0)
    (hu : u₁ ≠ u₂) (hu₁ : u₁ ∉ st.Lb) (hu₂ : u₂ ∉ st.Lb) (hs₁ : u₁ < s) (hs₂ : u₂ < s)
    (hp₁ : par u₁ = w) (hp₂ : par u₂ = w) (hch : ∀ v ∈ st.Lb, v ≠ 0 → par v ≠ u₁ ∧ par v ≠ u₂)
    (hbig : 3 * (2 ^ e * ((ncon h 2 (nseeds st) : ℤ) + 2) + 2) ≤ st.f w) :
    ∃ st' : St, Good s par h st' ∧ st'.Lb = insert u₂ (insert u₁ st.Lb) ∧
      (∀ v ∈ st.Lb, st'.f v = st.f v ∧ st'.lv v = st.lv v) ∧ st'.act = st.act ∧ st'.Q = st.Q ∧
      st'.lv u₁ = 0 ∧ st'.lv u₂ = 0 ∧
      st.f w < 3 * st'.f u₁ ∧ 3 * st'.f u₁ < 2 * st.f w ∧ st'.f u₂ = st.f w - st'.f u₁ ∧
      (2 : ℤ) ^ e ∣ st'.f u₁ ∧ nseeds st' = nseeds st + 2 := by
  set p := st.f w with hp
  have hu₁0 : u₁ ≠ 0 := by rintro rfl; exact hu₁ hg.root
  have hu₂0 : u₂ ≠ 0 := by rintro rfl; exact hu₂ hg.root
  have hge : (0 : ℤ) < 2 ^ e := by positivity
  -- candidates
  set C := gridIn (p / 3) (2 * p / 3) (2 ^ e) 0 with hC
  have hcard : ncon h 2 (seedSet st).card < C.card := by
    have h1 : ncon h 2 (seedSet st).card ≤ ncon h 2 (nseeds st) := by
      unfold ncon; have := card_seedSet st; gcongr
    have h2 : ncon h 2 (nseeds st) + 1 ≤ C.card := by
      refine card_gridIn_ge hge _ ?_
      have a1 := Int.ediv_mul_le p (show (3 : ℤ) ≠ 0 by norm_num)
      have a2 := Int.lt_ediv_add_one_mul_self (2 * p) (show (0 : ℤ) < 3 by norm_num)
      push_cast
      nlinarith
    omega
  obtain ⟨y, hyC, hy1, hy2⟩ := fresh h (seedSet st) {0, 1} (fun k => if k = 0 then 1 else -1)
    (fun k => if k = 0 then 0 else p) (by intro k _; dsimp only; split_ifs <;> norm_num) (by
      intro k hk k' hk' hkk i _
      left
      have h2 : (0 : ℤ) < 2 ^ i := by positivity
      simp only [mem_insert, mem_singleton] at hk hk'
      rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;>
        first | exact absurd rfl hkk | (intro h'; simp at h'; try linarith)) C
    (by simpa [ncon] using hcard)
  obtain ⟨hlo, hhi, hdy⟩ := mem_gridIn hge hyC
  have hy3 : p < 3 * y := by
    have := Int.lt_ediv_add_one_mul_self p (show (0 : ℤ) < 3 by norm_num); omega
  have hy3' : 3 * y < 2 * p := by
    have := Int.ediv_mul_le (2 * p) (show (3 : ℤ) ≠ 0 by norm_num); omega
  have hpos : 0 < p := hg.pos w hw hw0
  have rf_y : ∀ x ∈ seedSet st, RF h y x := fun x hx => by
    have := hy1 0 (by simp) x hx; simpa using this
  have rf_py : ∀ x ∈ seedSet st, RF h (p - y) x := fun x hx => by
    have := hy1 1 (by simp) x hx
    norm_num at this
    convert this using 1; ring
  have rf_pair : RF h y (p - y) := by
    have := hy2 0 (by simp) 1 (by simp) (by decide)
    norm_num at this
    convert this using 1; ring
  let st' : St := { st with
    Lb := insert u₂ (insert u₁ st.Lb)
    f := Function.update (Function.update st.f u₁ y) u₂ (p - y)
    lv := Function.update (Function.update st.lv u₁ 0) u₂ 0 }
  have f1 : st'.f u₁ = y := by simp [st', Function.update_apply, hu]
  have f2 : st'.f u₂ = p - y := by simp [st']
  have l1 : st'.lv u₁ = 0 := by simp [st', Function.update_apply, hu]
  have l2 : st'.lv u₂ = 0 := by simp [st']
  have fo : ∀ v ∈ st.Lb, st'.f v = st.f v ∧ st'.lv v = st.lv v := fun v hv => by
    have h1 : v ≠ u₁ := by rintro rfl; exact hu₁ hv
    have h2 : v ≠ u₂ := by rintro rfl; exact hu₂ hv
    simp [st', Function.update_apply, h1, h2]
  have hN : ∀ v ∈ ({u₁, u₂} : Finset ℕ), v = u₁ ∨ v = u₂ := by
    intro v hv; simpa using hv
  have hnew : newAtt par st.Lb {u₁, u₂} = {u₁, u₂} := by
    ext v
    simp only [newAtt, mem_union, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro (⟨hv, -⟩ | ⟨hv, hv0, hpv⟩)
      · exact hv
      · exfalso
        rcases hpv with hpv | hpv
        · exact (hch v hv hv0).1 hpv
        · exact (hch v hv hv0).2 hpv
    · intro hv
      refine Or.inl ⟨hv, Or.inl ?_⟩
      rcases hv with rfl | rfl
      · rw [hp₁]; exact hw
      · rw [hp₂]; exact hw
  refine ⟨st', ?_, rfl, fo, rfl, rfl, l1, l2, by rw [f1]; exact hy3, by rw [f1]; exact hy3',
    f2.trans (by rw [f1]), by rw [f1]; simpa using hdy, ?_⟩
  · refine hg.extend st' {u₁, u₂} ∅ ∅ ?_ ?_ ?_ (fun v hv => (fo v hv).1) (fun v hv => (fo v hv).2)
      (by simp [st']) (empty_subset _) (disjoint_empty_right _) (fun k _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_
      (by simp) (by simp) ?_
    · ext v; simp [st', or_comm, or_left_comm]
    · rw [disjoint_left]; intro v hv hv'
      rcases hN v hv' with rfl | rfl
      · exact hu₁ hv
      · exact hu₂ hv
    · intro v hv
      rcases hN v hv with rfl | rfl
      · exact ⟨hu₁0, hs₁⟩
      · exact ⟨hu₂0, hs₂⟩
    · intro v hv
      rcases hN v hv with rfl | rfl
      · rw [f1]; omega
      · rw [f2]; omega
    · intro v hv
      rcases hN v hv with rfl | rfl
      · rw [l1]; omega
      · rw [l2]; omega
    · intro v hv hl
      rcases hN v hv with rfl | rfl
      · rw [l1] at hl; omega
      · rw [l2] at hl; omega
    · intro v hv _ _ hl
      rcases hN v hv with rfl | rfl
      · rw [l1] at hl; omega
      · rw [l2] at hl; omega
    · intro v hv w' hw' hw'0 _ hlw ne
      have hw'' : w' = u₂ ∨ w' = u₁ ∨ w' ∈ st.Lb := by simpa [st'] using hw'
      rcases hN v hv with rfl | rfl
      · rw [f1]
        rcases hw'' with rfl | rfl | hw''
        · rw [f2]; exact rf_pair
        · exact absurd rfl ne
        · rw [(fo w' hw'').1]
          exact rf_y _ (mem_seedSet_v hw'' hw'0 (by rw [← (fo w' hw'').2]; exact hlw))
      · rw [f2]
        rcases hw'' with rfl | rfl | hw''
        · exact absurd rfl ne
        · rw [f1]; exact rf_pair.symm
        · rw [(fo w' hw'').1]
          exact rf_py _ (mem_seedSet_v hw'' hw'0 (by rw [← (fo w' hw'').2]; exact hlw))
    · intro v hv _ k hk
      rcases hN v hv with rfl | rfl
      · rw [f1]; exact rf_y _ (mem_seedSet_q hk)
      · rw [f2]; exact rf_py _ (mem_seedSet_q hk)
    · rw [hnew]
      simp only [Finset.empty_val, Multiset.map_zero, add_zero]
      rw [show ({u₁, u₂} : Finset ℕ).val = {u₁, u₂} from by
        rw [insert_val_of_not_mem (by simpa using hu)]; rfl]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, f1, f2, hp₁,
        hp₂]
      rw [(fo w hw).1, ← hp]
      have := pair_bal y p (by omega) (by omega)
      simpa [Multiset.insert_eq_cons] using this
  · -- seed count
    unfold nseeds
    have : (st'.Lb.filter fun v => v ≠ 0 ∧ st'.lv v = 0) =
        insert u₂ (insert u₁ (st.Lb.filter fun v => v ≠ 0 ∧ st.lv v = 0)) := by
      ext v
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hv, hv0, hl⟩
        have hv' : v = u₂ ∨ v = u₁ ∨ v ∈ st.Lb := by simpa [st'] using hv
        rcases hv' with rfl | rfl | hv'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hv', hv0, by rw [← (fo v hv').2]; exact hl⟩)
      · rintro (rfl | rfl | ⟨hv, hv0, hl⟩)
        · exact ⟨by simp [st'], hu₂0, l2⟩
        · exact ⟨by simp [st'], hu₁0, l1⟩
        · exact ⟨by simp [st', hv], hv0, by rw [(fo v hv).2]; exact hl⟩
    rw [this, card_insert_of_not_mem, card_insert_of_not_mem, show st'.act = st.act from rfl]
    · omega
    · intro hm; exact hu₁ (mem_filter.1 hm).1
    · intro hm
      rcases mem_insert.1 hm with hm | hm
      · exact hu (hm.symm)
      · exact hu₂ (mem_filter.1 hm).1

theorem ncon_mono (h m : ℕ) {X Y : ℕ} (hXY : X ≤ Y) : ncon h m X ≤ ncon h m Y := by
  unfold ncon; gcongr

/-- **Half.** The only half child `u` of `w` gets label `f w / 2` and level `lv w + 1`. -/
theorem Good.half1 (hg : Good s par h st) {w u : ℕ} (hw : w ∈ st.Lb) (hw0 : w ≠ 0)
    (hu : u ∉ st.Lb) (hs : u < s) (hp : par u = w) (hch : ∀ v ∈ st.Lb, v ≠ 0 → par v ≠ u)
    (hnh : ∀ v ∈ st.Lb, 0 < st.lv v → par v ≠ w) (hdiv : (2 : ℤ) ∣ st.f w)
    (hlv : st.lv w + 1 ≤ h) :
    ∃ st' : St, Good s par h st' ∧ st'.Lb = insert u st.Lb ∧
      (∀ v ∈ st.Lb, st'.f v = st.f v ∧ st'.lv v = st.lv v) ∧ st'.act = st.act ∧ st'.Q = st.Q ∧
      st'.lv u = st.lv w + 1 ∧ st.f w = 2 * st'.f u ∧ nseeds st' = nseeds st := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu hg.root
  have hpos := hg.pos w hw hw0
  obtain ⟨q, hq⟩ := hdiv
  let st' : St := { st with
    Lb := insert u st.Lb
    f := Function.update st.f u q
    lv := Function.update st.lv u (st.lv w + 1) }
  have f1 : st'.f u = q := by simp [st']
  have l1 : st'.lv u = st.lv w + 1 := by simp [st']
  have fo : ∀ v ∈ st.Lb, st'.f v = st.f v ∧ st'.lv v = st.lv v := fun v hv => by
    have h1 : v ≠ u := by rintro rfl; exact hu hv
    simp [st', Function.update_apply, h1]
  have hnew : newAtt par st.Lb {u} = {u} := by
    ext v
    simp only [newAtt, mem_union, mem_filter, mem_singleton]
    constructor
    · rintro (⟨hv, -⟩ | ⟨hv, hv0, hpv⟩)
      · exact hv
      · exact absurd hpv (hch v hv hv0)
    · rintro rfl; exact Or.inl ⟨rfl, Or.inl (by rw [hp]; exact hw)⟩
  have hseed : (st'.Lb.filter fun v => v ≠ 0 ∧ st'.lv v = 0) =
      st.Lb.filter fun v => v ≠ 0 ∧ st.lv v = 0 := by
    ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨hv, hv0, hl⟩
      have hv' : v = u ∨ v ∈ st.Lb := by simpa [st'] using hv
      rcases hv' with rfl | hv'
      · rw [l1] at hl; omega
      · exact ⟨hv', hv0, by rw [← (fo v hv').2]; exact hl⟩
    · rintro ⟨hv, hv0, hl⟩
      exact ⟨by simp [st', hv], hv0, by rw [(fo v hv).2]; exact hl⟩
  refine ⟨st', ?_, rfl, fo, rfl, rfl, l1, by rw [f1, hq], ?_⟩
  · refine hg.extend st' {u} ∅ ∅ (by ext v; simp [st', or_comm]) (by simpa using hu)
      (by simpa using ⟨hu0, hs⟩) (fun v hv => (fo v hv).1) (fun v hv => (fo v hv).2)
      (by simp [st']) (empty_subset _) (disjoint_empty_right _) (fun k _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_
      (by simp) (by simp) ?_
    · intro v hv; rw [mem_singleton] at hv; subst hv; rw [f1]; omega
    · intro v hv; rw [mem_singleton] at hv; subst hv; rw [l1]; exact hlv
    · intro v hv _
      rw [mem_singleton] at hv; subst hv
      refine ⟨by rw [hp]; simp [st', hw], by rw [hp]; exact hw0, ?_, ?_⟩
      · rw [hp, (fo w hw).1, f1, hq]
      · rw [hp, (fo w hw).2, l1]
    · intro v hv w' hw' _ hlw' he
      rw [mem_singleton] at hv; subst hv
      have hw'' : w' = v ∨ w' ∈ st.Lb := by simpa [st'] using hw'
      rcases hw'' with rfl | hw''
      · rfl
      · rw [(fo w' hw'').2] at hlw'
        exact absurd (he.symm.trans hp) (hnh w' hw'' hlw')
    · intro v hv _ _ _ hl
      rw [mem_singleton] at hv; subst hv; rw [l1] at hl; omega
    · intro v hv hl
      rw [mem_singleton] at hv; subst hv; rw [l1] at hl; omega
    · rw [hnew]
      simp only [Finset.empty_val, Multiset.map_zero, add_zero, singleton_val,
        Multiset.map_singleton, f1, hp]
      rw [(fo w hw).1, hq, show q - 2 * q = -q by ring, abs_neg, abs_of_pos (by omega)]
  · unfold nseeds; rw [hseed]

/-- **Children step.** All given unlabelled children `Ch` of `w` are labelled: pairs and at most
one half. -/
theorem Good.children {w : ℕ} (e : ℕ) : ∀ (n : ℕ) (st : St) (Ch : Finset ℕ), Ch.card = n →
    Good s par h st → w ∈ st.Lb → w ≠ 0 →
    (∀ u ∈ Ch, u < s ∧ u ∉ st.Lb ∧ par u = w) → (∀ v ∈ st.Lb, v ≠ 0 → par v ∉ Ch) →
    (∀ v ∈ st.Lb, 0 < st.lv v → par v ≠ w) → (2 : ℤ) ^ (e + 1) ∣ st.f w → st.lv w + 1 ≤ h →
    3 * (2 ^ e * ((ncon h 2 (nseeds st + Ch.card) : ℤ) + 2) + 2) ≤ st.f w →
    ∃ st' : St, Good s par h st' ∧ st'.Lb = st.Lb ∪ Ch ∧
      (∀ v ∈ st.Lb, st'.f v = st.f v ∧ st'.lv v = st.lv v) ∧ st'.act = st.act ∧ st'.Q = st.Q ∧
      nseeds st' ≤ nseeds st + Ch.card ∧
      ∀ u ∈ Ch, st.f w < 3 * st'.f u ∧ 3 * st'.f u ≤ 2 * st.f w ∧ (2 : ℤ) ^ e ∣ st'.f u ∧
        st'.lv u ≤ st.lv w + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro st Ch hn hg hw hw0 hCh hch hnh hdiv hlv hbig
  have hpos := hg.pos w hw hw0
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · rw [card_eq_zero] at hn
      subst hn
      exact ⟨st, hg, by simp, fun v _ => ⟨rfl, rfl⟩, rfl, rfl, by simp, by simp⟩
    · obtain ⟨u, rfl⟩ := card_eq_one.1 hn
      obtain ⟨hus, huL, hup⟩ := hCh u (mem_singleton_self u)
      obtain ⟨st', hg', hL, hfo, ha, hQ, hl, hf, hns⟩ := hg.half1 hw hw0 huL hus hup
        (fun v hv hv0 he => hch v hv hv0 (by rw [he]; exact mem_singleton_self u)) hnh
        (dvd_trans (dvd_pow_self 2 (by omega)) hdiv) hlv
      refine ⟨st', hg', by rw [hL]; ext; simp [or_comm], hfo, ha, hQ, by omega, ?_⟩
      intro u' hu'
      rw [mem_singleton] at hu'; subst hu'
      obtain ⟨q, hq⟩ := hdiv
      refine ⟨by omega, by omega, ?_, by omega⟩
      refine ⟨q, ?_⟩
      have : (2 : ℤ) * st'.f u' = 2 * (2 ^ e * q) := by rw [← hf, hq]; ring
      linarith
  · -- take two children
    have hne : Ch.Nonempty := card_pos.1 (by omega)
    set u₁ := Ch.min' hne with hu₁
    have hu₁m : u₁ ∈ Ch := min'_mem _ _
    have hne2 : (Ch.erase u₁).Nonempty := card_pos.1 (by rw [card_erase_of_mem hu₁m]; omega)
    set u₂ := (Ch.erase u₁).min' hne2 with hu₂
    have hu₂m' : u₂ ∈ Ch.erase u₁ := min'_mem _ _
    have hu₂m : u₂ ∈ Ch := mem_of_mem_erase hu₂m'
    have h12 : u₁ ≠ u₂ := fun he => (mem_erase.1 hu₂m').1 he.symm
    obtain ⟨hs₁, hL₁, hp₁⟩ := hCh u₁ hu₁m
    obtain ⟨hs₂, hL₂, hp₂⟩ := hCh u₂ hu₂m
    have hbig2 : 3 * (2 ^ e * ((ncon h 2 (nseeds st) : ℤ) + 2) + 2) ≤ st.f w := by
      have := ncon_mono h 2 (show nseeds st ≤ nseeds st + Ch.card by omega)
      have h2 : (0 : ℤ) < 2 ^ e := by positivity
      have h3 : ((ncon h 2 (nseeds st) : ℕ) : ℤ) ≤ (ncon h 2 (nseeds st + Ch.card) : ℕ) := by
        exact_mod_cast this
      nlinarith
    obtain ⟨st1, hg1, hL1, hfo1, ha1, hQ1, hl1, hl2, hy1, hy2, hy3, hdy, hns1⟩ :=
      hg.pair e hw hw0 h12 hL₁ hL₂ hs₁ hs₂ hp₁ hp₂
        (fun v hv hv0 => ⟨fun he => hch v hv hv0 (by rw [he]; exact hu₁m),
          fun he => hch v hv hv0 (by rw [he]; exact hu₂m)⟩) hbig2
    set Ch' := (Ch.erase u₁).erase u₂ with hCh'
    have hcard' : Ch'.card = n - 2 := by
      rw [hCh', card_erase_of_mem hu₂m', card_erase_of_mem hu₁m]; omega
    have mCh' : ∀ {u}, u ∈ Ch' ↔ u ∈ Ch ∧ u ≠ u₁ ∧ u ≠ u₂ := by
      intro u; simp only [hCh', mem_erase]; tauto
    have hwL1 : w ∈ st1.Lb := by rw [hL1]; simp [hw]
    obtain ⟨st2, hg2, hL2, hfo2, ha2, hQ2, hns2, hprop⟩ := ih (n - 2) (by omega) st1 Ch' hcard' hg1
      hwL1 hw0
      (fun u hu => by
        obtain ⟨huC, hu1, hu2⟩ := mCh'.1 hu
        obtain ⟨a1, a2, a3⟩ := hCh u huC
        refine ⟨a1, ?_, a3⟩
        rw [hL1]; simp [hu1, hu2, a2])
      (fun v hv hv0 hpv => by
        rw [hL1] at hv
        rcases mem_insert.1 hv with he | hv
        · rw [he, hp₂] at hpv; exact (hCh _ (mCh'.1 hpv).1).2.1 hw
        rcases mem_insert.1 hv with he | hv
        · rw [he, hp₁] at hpv; exact (hCh _ (mCh'.1 hpv).1).2.1 hw
        · exact hch v hv hv0 (mCh'.1 hpv).1)
      (fun v hv hl => by
        rw [hL1] at hv
        rcases mem_insert.1 hv with rfl | hv
        · rw [hl2] at hl; omega
        rcases mem_insert.1 hv with rfl | hv
        · rw [hl1] at hl; omega
        · rw [(hfo1 v hv).2] at hl; exact hnh v hv hl)
      (by rw [(hfo1 w hw).1]; exact hdiv) (by rw [(hfo1 w hw).2]; exact hlv)
      (by rw [(hfo1 w hw).1, hns1, hcard']
          have : nseeds st + 2 + (n - 2) = nseeds st + Ch.card := by omega
          rw [this]; exact hbig)
    refine ⟨st2, hg2, ?_, ?_, by rw [ha2, ha1], by rw [hQ2, hQ1], by omega, ?_⟩
    · rw [hL2, hL1]; ext u
      simp only [mem_union, mem_insert, mCh']
      constructor
      · rintro ((rfl | rfl | hu) | ⟨hu, -, -⟩)
        · exact Or.inr hu₂m
        · exact Or.inr hu₁m
        · exact Or.inl hu
        · exact Or.inr hu
      · rintro (hu | hu)
        · exact Or.inl (Or.inr (Or.inr hu))
        · by_cases e1 : u = u₁
          · exact Or.inl (Or.inr (Or.inl e1))
          by_cases e2 : u = u₂
          · exact Or.inl (Or.inl e2)
          exact Or.inr ⟨hu, e1, e2⟩
    · intro v hv
      have hv1 : v ∈ st1.Lb := by rw [hL1]; simp [hv]
      rw [(hfo2 v hv1).1, (hfo2 v hv1).2]; exact hfo1 v hv
    · intro u hu
      have hfw : st1.f w = st.f w := (hfo1 w hw).1
      have hlw : st1.lv w = st.lv w := (hfo1 w hw).2
      by_cases e1 : u = u₁
      · rw [e1]
        have hv1 : u₁ ∈ st1.Lb := by rw [hL1]; simp
        rw [(hfo2 u₁ hv1).1, (hfo2 u₁ hv1).2, hl1]
        refine ⟨hy1, by omega, hdy, by omega⟩
      by_cases e2 : u = u₂
      · rw [e2]
        have hv1 : u₂ ∈ st1.Lb := by rw [hL1]; simp
        rw [(hfo2 u₂ hv1).1, (hfo2 u₂ hv1).2, hl2, hy3]
        refine ⟨by omega, by omega, ?_, by omega⟩
        exact dvd_sub (dvd_trans (pow_dvd_pow 2 (by omega)) hdiv) hdy
      · obtain ⟨a1, a2, a3, a4⟩ := hprop u (mCh'.2 ⟨hu, e1, e2⟩)
        rw [hfw] at a1 a2
        rw [hlw] at a4
        exact ⟨a1, a2, a3, a4⟩

end LargeTrees.ManyLeaves.Anchor
