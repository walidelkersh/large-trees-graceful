import LargeTrees.Rows.Medium.CopyCounts
import LargeTrees.Rows.Medium.Lists

/-!
# A typical draw has long lists
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour
open scoped Classical

variable {C I : Type} [Fintype C] [Fintype I] [DecidableEq I] {m J : ℕ} {σ : C → I} {T : Finset I}

/-- Number of copies of the sites in `T`. -/
def ks (σ : C → I) (T : Finset I) (i : I) : ℝ := if i ∈ T then ((univ.filter fun c => σ c = i).card : ℝ) else 0

omit [Fintype I] in
theorem ks_nonneg (i : I) : 0 ≤ ks σ T i := by unfold ks; split; exact Nat.cast_nonneg _; exact le_rfl

theorem ks_sum : ∑ i, ks σ T i = ((cps σ T).card : ℝ) := by
  unfold ks cps
  have h0 : (univ.filter fun c => σ c ∈ T).card = _ := card_eq_sum_card_fiberwise (f:=σ) (t:=T) fun c hc => mem_coe.2 (mem_filter.1 (mem_coe.1 hc)).2
  rw [← sum_filter, h0, Nat.cast_sum, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun i hi => ?_
  congr 2
  ext c
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hi, h⟩, fun h => h.2⟩

theorem occ_ks (a : I → Fin (m+1)) (w : Fin (m+1)) : occ (ks σ T) a w = (((cps σ T).filter fun c => a (σ c) = w).card : ℝ) := by
  have h := ks_sum (σ:=σ) (T:=T.filter fun i => a i = w)
  have h1 : cps σ (T.filter fun i => a i = w) = (cps σ T).filter fun c => a (σ c) = w := by
    ext c; simp only [cps, mem_filter, mem_univ, true_and]
  rw [← h1, ← h]
  refine sum_congr rfl fun i _ => ?_
  unfold ks
  by_cases h2 : a i = w <;> by_cases h3 : i ∈ T <;> simp [h2, h3]

theorem count_le {a : I → Fin (m+1)} {A : Finset (Fin (m+1))} {B Q : Fin (m+1) → Prop} [DecidablePred B] [DecidablePred Q] (h : ∀ w ∈ A, B w → Q w) :
    ∑ w ∈ A, (if B w then occ (ks σ T) a w else 0) ≤ (((cps σ T).filter fun c => Q (a (σ c))).card : ℝ) := by
  rw [← sum_filter]
  simp only [occ_ks]
  rw [← Nat.cast_sum]
  refine Nat.cast_le.2 (le_trans (le_of_eq ?_) (card_le_card (s:=(cps σ T).filter fun c => a (σ c) ∈ A.filter B) fun c hc => ?_))
  · have h0 : ((cps σ T).filter fun c => a (σ c) ∈ A.filter B).card = _ :=
      card_eq_sum_card_fiberwise (f:=fun c => a (σ c)) (t:=A.filter B) fun c hc => mem_coe.2 (mem_filter.1 (mem_coe.1 hc)).2
    rw [h0]
    refine sum_congr rfl fun w hw => ?_
    congr 1
    ext c
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2 ▸ mem_filter.1 hw⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hc
    obtain ⟨h3, h4⟩ := mem_filter.1 h2
    exact mem_filter.2 ⟨h1, h _ h3 h4⟩

/-- Count along a progression. -/
theorem card_ge {P : Fin (m+1) → Prop} [DecidablePred P] (f : ℕ → ℕ) (n : ℕ) (hf : Injective f) (h : ∀ i < n, ∃ hi : f i < m+1, P ⟨f i, hi⟩) :
    n ≤ (univ.filter P).card := by
  rw [← card_range n]
  refine card_le_card_of_injOn (fun i => if hi : f i < m+1 then ⟨f i, hi⟩ else 0) (fun i hi => ?_) fun i hi j hj he => ?_
  · obtain ⟨h1, h2⟩ := h i (mem_range.1 (mem_coe.1 hi))
    dsimp only
    rw [dif_pos h1]
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h2⟩)
  · obtain ⟨h1, -⟩ := h i (mem_range.1 (mem_coe.1 hi))
    obtain ⟨h2, -⟩ := h j (mem_range.1 (mem_coe.1 hj))
    dsimp only at he
    rw [dif_pos h1, dif_pos h2] at he
    exact hf (congrArg Fin.val he)

theorem apart_one (v : Nm m) : Apart ({v} : Finset (Nm m)) := fun _ hu _ hv h => absurd ((mem_singleton.1 hu).trans (mem_singleton.1 hv).symm) h
theorem apart_lab (x y : Fin (m+1)) : Apart ({((1 : Fin 3), x), ((1 : Fin 3), y)} : Finset (Nm m)) := by
  intro u hu v hv h h1
  have h2 : u.1 = 1 := by rcases mem_insert.1 hu with h | h; exact h ▸ rfl; exact (mem_singleton.1 h) ▸ rfl
  have h3 : v.1 = 1 := by rcases mem_insert.1 hv with h | h; exact h ▸ rfl; exact (mem_singleton.1 h) ▸ rfl
  exact h (Prod.ext (h2.trans h3.symm) h1)

theorem sub_two {a b : Nm m} {G : Finset (Nm m)} (h : ({a, b} : Finset (Nm m)) ⊆ G) : a ∈ G ∧ b ∈ G :=
  ⟨h (mem_insert_self _ _), h (mem_insert_of_mem (mem_singleton_self _))⟩

theorem card_two_of {A : Finset (Fin (m+1))} {v : Nm m} {S : Fin (m+1) → Finset (Nm m)} (x y : Fin (m+1)) (h : ∀ a ∈ A, v ∈ S a → a = x ∨ a = y) :
    (A.filter fun a => v ∈ S a).card ≤ 2 := by
  refine (card_le_card (t:=({x, y} : Finset (Fin (m+1)))) fun a ha => ?_).trans card_le_two
  obtain ⟨h1, h2⟩ := mem_filter.1 ha
  rcases h a h1 h2 with h3 | h3 <;> simp [h3]

/-! ### Position sets -/

def fd (m d : ℕ) : Fin (m+1) := (ob 2 d : Nm m).2
theorem fd_val {d : ℕ} (h : d ≤ m) : (fd m d).val = d := ob_val h
theorem fd_wd {d : ℕ} (h : d ≤ m) (h1 : m ≤ 10 * d ∧ 5 * d ≤ m) : fd m d ∈ wd m := mem_filter.2 ⟨mem_univ _, by rw [fd_val h]; exact h1⟩

def Pa₁ (m : ℕ) (b : Fin 2) : Finset (Fin (m+1)) := univ.filter fun a => a.val % 2 = b.val
def Pa₂ (y : Fin (m+1)) : Finset (Fin (m+1)) := univ.filter fun a => 1 ≤ (dst y a).val ∧ 5 * (dst y a).val ≤ 2 * m
def Pa₃ (i : Fin (m+1) × Fin (m+1)) : Finset (Fin (m+1)) := univ.filter fun a => 1 ≤ a.val ∧ a.val + i.1.val ≤ m ∧ a.val + i.2.val ≤ m
def Pa₄ (d : Fin (m+1)) : Finset (Fin (m+1)) := univ.filter fun a => 1 ≤ a.val ∧ a.val + d.val ≤ m ∧ Dp a d
def Pa₅ (i : Fin (m+1) × Fin (m+1)) : Finset (Fin (m+1)) :=
  univ.filter fun a => (9 * m ≤ 20 * a.val ∧ 20 * a.val ≤ 11 * m) ∧ 5 * i.1.val ≤ m ∧ 5 * i.2.val ≤ 2 * m
def Pa₆ (i : Fin (m+1) × Fin 2) : Finset ℕ := (range (m+1)).filter fun d => (m ≤ 10 * d ∧ 5 * d ≤ m) ∧ d % 2 = i.2.val ∧ 1 ≤ i.1.val
def Pt₂ (y a : Fin (m+1)) : Finset (Nm m) := {((2 : Fin 3), dst y a)}
def Pt₃ (i : Fin (m+1) × Fin (m+1)) (a : Fin (m+1)) : Finset (Nm m) := {((1 : Fin 3), pl a i.1), ((1 : Fin 3), pl a i.2)}
def Pt₄ (d a : Fin (m+1)) : Finset (Nm m) := {((1 : Fin 3), pl a d)}
def Pt₅ (i : Fin (m+1) × Fin (m+1)) (a : Fin (m+1)) : Finset (Nm m) := {((1 : Fin 3), pl a i.1), ((1 : Fin 3), mi a i.2)}
def Pt₆ (i : Fin (m+1) × Fin 2) (d : ℕ) : Finset (Nm m) := {((2 : Fin 3), fd m d), ((1 : Fin 3), xo i.1 (fd m d))}

theorem cPa₁ (hm : 100 ≤ m) (b : Fin 2) : m ≤ 20 * (Pa₁ m b).card := by
  have := card_ge (P:=fun a : Fin (m+1) => a.val % 2 = b.val) (fun i => b.val + 2*i) (m/2) (fun i j h => by simp only at h; omega)
    fun i hi => ⟨by beta_reduce; omega, by simp only; omega⟩
  unfold Pa₁; omega

theorem cPa₂ (hm : 100 ≤ m) (y : Fin (m+1)) : m ≤ 20 * (Pa₂ y).card := by
  have hy := y.2
  have : 2*m/5 ≤ (univ.filter fun a => 1 ≤ (dst y a).val ∧ 5 * (dst y a).val ≤ 2 * m).card := by
    by_cases h1 : 2 * y.val ≤ m
    · exact card_ge (fun i => y.val + 1 + i) _ (fun i j h => by simp only at h; omega) fun i hi => ⟨by beta_reduce; omega, by simp only [dst]; omega⟩
    · exact card_ge (fun i => if i < 2*m/5 then y.val - 1 - i else m + 1 + i) _ (fun i j h => by simp only at h; split at h <;> split at h <;> omega)
        fun i hi => ⟨by simp only [if_pos hi]; omega, by simp only [if_pos hi, dst]; omega⟩
  unfold Pa₂; omega

theorem cPa₃ (hm : 100 ≤ m) (i : Fin (m+1) × Fin (m+1)) (h1 : 10 * i.1.val ≤ 9 * m) (h2 : 10 * i.2.val ≤ 9 * m) : m ≤ 20 * (Pa₃ i).card := by
  have := card_ge (P:=fun a : Fin (m+1) => 1 ≤ a.val ∧ a.val + i.1.val ≤ m ∧ a.val + i.2.val ≤ m) (fun i => 1 + i) (m/10)
    (fun i j h => by simp only at h; omega) fun i hi => ⟨by beta_reduce; omega, by simp only; omega⟩
  unfold Pa₃; omega

theorem cPa₄ (d : Fin (m+1)) (h1 : 60 ≤ m - d.val) : m - d.val ≤ 6 * (Pa₄ d).card := by
  have := card_ge (P:=fun a : Fin (m+1) => 1 ≤ a.val ∧ a.val + d.val ≤ m ∧ Dp a d) (fun i => (m - d.val)/3 + 1 + i) ((m - d.val)/3)
    (fun i j h => by simp only at h; omega) fun i hi => ⟨by beta_reduce; omega, by simp only [Dp]; omega⟩
  unfold Pa₄; omega

theorem cPa₅ (hm : 100 ≤ m) (i : Fin (m+1) × Fin (m+1)) (h1 : 5 * i.1.val ≤ m) (h2 : 5 * i.2.val ≤ 2 * m) : m ≤ 20 * (Pa₅ i).card := by
  have := card_ge (P:=fun a : Fin (m+1) => (9 * m ≤ 20 * a.val ∧ 20 * a.val ≤ 11 * m) ∧ 5 * i.1.val ≤ m ∧ 5 * i.2.val ≤ 2 * m) (fun i => 9*m/20 + 1 + i) (m/10)
    (fun i j h => by simp only at h; omega) fun i hi => ⟨by beta_reduce; omega, by simp only; omega⟩
  unfold Pa₅; omega

theorem cPa₆ (hm : 100 ≤ m) (i : Fin (m+1) × Fin 2) (h : 1 ≤ i.1.val) : m ≤ 80 * (Pa₆ i).card := by
  have h1 : m/40 ≤ (Pa₆ i).card := by
    rw [← card_range (m/40)]
    refine card_le_card_of_injOn (fun j => 2*(m/20+1) + i.2.val + 2*j) (fun j hj => ?_) fun j _ j' _ h => by simp only at h; omega
    have := mem_range.1 (mem_coe.1 hj)
    beta_reduce
    exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega, h⟩)
  omega

/-- The counts give the lists. -/
theorem mlist_of {a : I → Fin (m+1)} {G : Finset (Nm m)} {gp ξ e : ℝ} (hgp : 0 ≤ gp) (hm : 100 ≤ m) (hJ : ξ * m ≤ J) (hJ' : 10 * J ≤ m) (hJ60 : 60 ≤ J)
    (he : e ≤ gp/50 * (ξ*m)) (a1 : ∀ b, gp * (Pa₁ m b).card - e ≤ ∑ w ∈ Pa₁ m b, if (∅ : Finset (Nm m)) ⊆ G then occ (ks σ T) a w else 0)
    (a2 : ∀ y, gp * (Pa₂ y).card - e ≤ ∑ w ∈ Pa₂ y, if Pt₂ y w ⊆ G then occ (ks σ T) a w else 0)
    (a3 : ∀ i, gp * (Pa₃ i).card - e ≤ ∑ w ∈ Pa₃ i, if Pt₃ i w ⊆ G then occ (ks σ T) a w else 0)
    (a4 : ∀ d, gp * (Pa₄ d).card - e ≤ ∑ w ∈ Pa₄ d, if Pt₄ d w ⊆ G then occ (ks σ T) a w else 0)
    (a5 : ∀ i, gp * (Pa₅ i).card - e ≤ ∑ w ∈ Pa₅ i, if Pt₅ i w ⊆ G then occ (ks σ T) a w else 0)
    (a6 : ∀ i, gp * (Pa₆ i).card - gp/400 * m ≤ (((Pa₆ i).filter fun d => Pt₆ i d ⊆ G).card : ℝ)) :
    MList (fun c => a (σ c)) J (cps σ T) (gp/100) univ G := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hJm : (10:ℝ) * J ≤ m := by exact_mod_cast hJ'
  have hξm : ξ * m ≤ m := by linarith only [hJ, hJm, hm0]
  have hem : e ≤ gp/50 * m := he.trans (mul_le_mul_of_nonneg_left hξm (by positivity))
  have hgm := mul_nonneg hgp hm0
  have fin {n : ℕ} (hn : m ≤ 20 * n) : gp/100 * m ≤ gp * n - e := by
    have h1 : (m:ℝ) ≤ 20 * n := by exact_mod_cast hn
    have h2 := mul_le_mul_of_nonneg_left h1 hgp
    linarith only [h2, hem, hgm]
  constructor
  · intro b hb
    exact (fin (cPa₁ hm ⟨b, hb⟩)).trans ((a1 ⟨b, hb⟩).trans (count_le (Q:=fun w => w.val % 2 = b) fun w hw _ => (mem_filter.1 hw).2))
  · intro y _
    exact (fin (cPa₂ hm y)).trans ((a2 y).trans (count_le (Q:=fun w => 5 * (dst y w).val ≤ 2 * m ∧ ((2 : Fin 3), dst y w) ∈ G) fun w hw h => ⟨(mem_filter.1 hw).2.2, h (mem_singleton_self _)⟩))
  · intro d d' hd hd' _ _
    refine (fin (cPa₃ hm (d, d') hd hd')).trans ((a3 (d, d')).trans (count_le (Q:=fun w => (w.val + d.val ≤ m ∧ ((1 : Fin 3), pl w d) ∈ G) ∧
      w.val + d'.val ≤ m ∧ ((1 : Fin 3), pl w d') ∈ G) fun w hw h => ?_))
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hw
    exact ⟨⟨h2, (sub_two h).1⟩, h3, (sub_two h).2⟩
  · intro d hd _
    refine le_trans ?_ ((a4 d).trans (count_le (Q:=fun w => w.val + d.val ≤ m ∧ Dp w d ∧ ((1 : Fin 3), pl w d) ∈ G) fun w hw h => ⟨(mem_filter.1 hw).2.2.1, (mem_filter.1 hw).2.2.2, h (mem_singleton_self _)⟩))
    have h3 : ((m - d.val : ℕ) : ℝ) ≤ 6 * ((Pa₄ d).card : ℝ) := by exact_mod_cast cPa₄ d (by omega)
    have h4 : (J:ℝ) ≤ ((m - d.val : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
    have h5 := mul_le_mul_of_nonneg_left h3 hgp
    have h6 := mul_le_mul_of_nonneg_left (hJ.trans h4) hgp
    have h7 := mul_nonneg hgp (Nat.cast_nonneg (α:=ℝ) (m - d.val))
    linarith only [h5, h6, h7, he]
  · intro d d₂ hd hd₂ _ _
    exact (fin (cPa₅ hm (d, d₂) hd hd₂)).trans ((a5 (d, d₂)).trans (count_le (Q:=fun w => (9 * m ≤ 20 * w.val ∧ 20 * w.val ≤ 11 * m) ∧
      ((1 : Fin 3), pl w d) ∈ G ∧ ((1 : Fin 3), mi w d₂) ∈ G) fun w hw h => ⟨(mem_filter.1 hw).2.1, sub_two h⟩))
  · intro a ha b hb
    have h3 : (m:ℝ) ≤ 80 * ((Pa₆ (a, (⟨b, hb⟩ : Fin 2))).card : ℝ) := by exact_mod_cast cPa₆ hm (a, (⟨b, hb⟩ : Fin 2)) ha
    have h4 := a6 (a, ⟨b, hb⟩)
    have h5 := mul_le_mul_of_nonneg_left h3 hgp
    have hle {d : ℕ} (hd : d ∈ Pa₆ (a, (⟨b, hb⟩ : Fin 2))) : d ≤ m := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hd).1)
    refine le_trans (by linarith only [h4, h5, hgm]) (h4.trans (Nat.cast_le.2 (card_le_card_of_injOn (fd m) (fun d hd => ?_) fun d hd d' hd' he => ?_)))
    · obtain ⟨h7, h8⟩ := mem_filter.1 (mem_coe.1 hd)
      obtain ⟨-, h10, h11, -⟩ := mem_filter.1 h7
      exact mem_coe.2 (mem_filter.2 ⟨fd_wd (hle h7) h10, (sub_two h8).1, (sub_two h8).2, by rw [fd_val (hle h7)]; exact h11⟩)
    · rw [← fd_val (hle (mem_filter.1 (mem_coe.1 hd)).1), ← fd_val (hle (mem_filter.1 (mem_coe.1 hd')).1), he]

/-! ### Patterns -/

variable {q τ K p₀ : ℝ} {pd : ℕ → ℝ} {p : Nm m → ℝ}

/-- Labels are present with probability at least `p₀`, and so are lengths. -/
structure Prs (J : ℕ) (p₀ : ℝ) (p : Nm m → ℝ) : Prop where
  lab : ∀ x : Fin (m+1), 1 ≤ x.val → p₀ ≤ p ((1 : Fin 3), x)
  len : ∀ d : Fin (m+1), 1 ≤ d.val → d.val + J ≤ m → p₀ ≤ p ((2 : Fin 3), d)

theorem ok₂ (h : Prs J p₀ p) (hJ : 10 * J ≤ m) (y a : Fin (m+1)) (ha : a ∈ Pa₂ y) : Apart (Pt₂ y a) ∧ (Pt₂ y a).card ≤ 5 ∧ ∀ v ∈ Pt₂ y a, p₀ ≤ p v := by
  obtain ⟨-, h1, h2⟩ := mem_filter.1 ha
  exact ⟨apart_one _, by simp [Pt₂], fun v hv => by rw [mem_singleton.1 hv]; exact h.len _ h1 (by omega)⟩
theorem few₂ (y : Fin (m+1)) (v : Nm m) : ((Pa₂ y).filter fun a => v ∈ Pt₂ y a).card ≤ 2 := card_two_of (pl y v.2) (mi y v.2) fun a _ hv => by
  have h2 := congrArg Fin.val (Prod.ext_iff.1 (mem_singleton.1 hv)).2
  simp only [dst] at h2
  have := a.2
  by_cases h3 : a.val < y.val
  · right; exact Fin.ext (by simp only [mi]; omega)
  · left; exact Fin.ext (by simp only [pl]; omega)

theorem ok₃ (h : Prs J p₀ p) (i : Fin (m+1) × Fin (m+1)) (a : Fin (m+1)) (ha : a ∈ Pa₃ i) : Apart (Pt₃ i a) ∧ (Pt₃ i a).card ≤ 5 ∧ ∀ v ∈ Pt₃ i a, p₀ ≤ p v := by
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 ha
  refine ⟨apart_lab _ _, card_le_two.trans (by norm_num), fun v hv => ?_⟩
  rcases mem_insert.1 hv with rfl | hv
  · exact h.lab _ (by simp only [pl]; omega)
  · rw [mem_singleton.1 hv]; exact h.lab _ (by simp only [pl]; omega)
theorem few₃ (i : Fin (m+1) × Fin (m+1)) (v : Nm m) : ((Pa₃ i).filter fun a => v ∈ Pt₃ i a).card ≤ 2 := card_two_of (mi v.2 i.1) (mi v.2 i.2) fun a ha hv => by
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 ha
  rcases mem_insert.1 hv with hv | hv
  · left; have h4 := congrArg Fin.val (Prod.ext_iff.1 hv).2; simp only [pl] at h4; exact Fin.ext (by simp only [mi]; omega)
  · right; have h4 := congrArg Fin.val (Prod.ext_iff.1 (mem_singleton.1 hv)).2; simp only [pl] at h4; exact Fin.ext (by simp only [mi]; omega)

theorem ok₄ (h : Prs J p₀ p) (d a : Fin (m+1)) (ha : a ∈ Pa₄ d) : Apart (Pt₄ d a) ∧ (Pt₄ d a).card ≤ 5 ∧ ∀ v ∈ Pt₄ d a, p₀ ≤ p v := by
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 ha
  exact ⟨apart_one _, by simp [Pt₄], fun v hv => by rw [mem_singleton.1 hv]; exact h.lab _ (by simp only [pl]; omega)⟩
theorem few₄ (d : Fin (m+1)) (v : Nm m) : ((Pa₄ d).filter fun a => v ∈ Pt₄ d a).card ≤ 2 := card_two_of (mi v.2 d) (mi v.2 d) fun a ha hv => by
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 ha
  left; have h4 := congrArg Fin.val (Prod.ext_iff.1 (mem_singleton.1 hv)).2; simp only [pl] at h4; exact Fin.ext (by simp only [mi]; omega)

theorem ok₅ (h : Prs J p₀ p) (hm : 100 ≤ m) (i : Fin (m+1) × Fin (m+1)) (a : Fin (m+1)) (ha : a ∈ Pa₅ i) :
    Apart (Pt₅ i a) ∧ (Pt₅ i a).card ≤ 5 ∧ ∀ v ∈ Pt₅ i a, p₀ ≤ p v := by
  obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := mem_filter.1 ha
  refine ⟨apart_lab _ _, card_le_two.trans (by norm_num), fun v hv => ?_⟩
  rcases mem_insert.1 hv with rfl | hv
  · exact h.lab _ (by simp only [pl]; omega)
  · rw [mem_singleton.1 hv]; exact h.lab _ (by simp only [mi]; omega)
theorem few₅ (i : Fin (m+1) × Fin (m+1)) (v : Nm m) : ((Pa₅ i).filter fun a => v ∈ Pt₅ i a).card ≤ 2 := card_two_of (mi v.2 i.1) (pl v.2 i.2) fun a ha hv => by
  obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := mem_filter.1 ha
  have h6 := a.2
  rcases mem_insert.1 hv with hv | hv
  · left; have h5 := congrArg Fin.val (Prod.ext_iff.1 hv).2; simp only [pl] at h5; exact Fin.ext (by simp only [mi]; omega)
  · right; have h5 := congrArg Fin.val (Prod.ext_iff.1 (mem_singleton.1 hv)).2; simp only [mi] at h5; exact Fin.ext (by simp only [pl]; omega)

theorem ok₆ (h : Prs J p₀ p) (hJ : 10 * J ≤ m) (hm : 100 ≤ m) (i : Fin (m+1) × Fin 2) (d : ℕ) (hd : d ∈ Pa₆ i) :
    Apart (Pt₆ i d) ∧ (Pt₆ i d).card ≤ 5 ∧ ∀ v ∈ Pt₆ i d, p₀ ≤ p v := by
  obtain ⟨h0, h1, h2, h3⟩ := mem_filter.1 hd
  have h4 := Nat.lt_succ_iff.1 (mem_range.1 h0)
  have h5 := fd_val h4
  have h6 := i.1.2
  have h7 : (xo i.1 (fd m d)).val ≠ (fd m d).val ∧ 1 ≤ (xo i.1 (fd m d)).val := by
    unfold xo; split
    · simp only [pl]; omega
    · simp only [mi]; omega
  refine ⟨?_, card_le_two.trans (by norm_num), fun v hv => ?_⟩
  · intro u hu v hv huv h8
    rcases mem_insert.1 hu with rfl | hu <;> rcases mem_insert.1 hv with rfl | hv
    · exact huv rfl
    · rw [mem_singleton.1 hv] at h8; exact h7.1 (congrArg Fin.val h8).symm
    · rw [mem_singleton.1 hu] at h8; exact h7.1 (congrArg Fin.val h8)
    · exact huv ((mem_singleton.1 hu).trans (mem_singleton.1 hv).symm)
  · rcases mem_insert.1 hv with rfl | hv
    · exact h.len _ (by omega) (by omega)
    · rw [mem_singleton.1 hv]; exact h.lab _ h7.2
theorem few₆ (i : Fin (m+1) × Fin 2) (v : Nm m) (A' : Finset ℕ) (hA' : A' ⊆ Pa₆ i) (hv : ∀ d ∈ A', v ∈ Pt₆ i d) : A'.card ≤ 2 := by
  have h1 : A' ⊆ (A'.filter fun d => fd m d = v.2) ∪ A'.filter fun d => xo i.1 (fd m d) = v.2 := fun d hd => by
    rcases mem_insert.1 (hv d hd) with h2 | h2
    · exact mem_union_left _ (mem_filter.2 ⟨hd, (Prod.ext_iff.1 h2).2.symm⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hd, (Prod.ext_iff.1 (mem_singleton.1 h2)).2.symm⟩)
  have hA {d : ℕ} (hd : d ∈ A') : d ≤ m ∧ m ≤ 10 * d ∧ 5 * d ≤ m := by
    obtain ⟨h0, h2, -⟩ := mem_filter.1 (hA' hd)
    exact ⟨Nat.lt_succ_iff.1 (mem_range.1 h0), h2⟩
  refine (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add (b:=1) (d:=1) (card_le_one.2 fun d hd d' hd' => ?_) (card_le_one.2 fun d hd d' hd' => ?_)))
  · obtain ⟨h2, h3⟩ := mem_filter.1 hd
    obtain ⟨h4, h5⟩ := mem_filter.1 hd'
    rw [← fd_val (hA h2).1, ← fd_val (hA h4).1, h3, h5]
  · obtain ⟨h2, h3⟩ := mem_filter.1 hd
    obtain ⟨h4, h5⟩ := mem_filter.1 hd'
    rw [← fd_val (hA h2).1, ← fd_val (hA h4).1, xo_inj i.1 (fd_wd (hA h2).1 (hA h2).2) (fd_wd (hA h4).1 (hA h4).2) (h3.trans h5.symm)]

theorem Marks.prs {𝒜 : Type} [Fintype 𝒜] {P : Fin (m+1) → Law 𝒜} {sel : 𝒜 → Fin 3 → Prop} (hM : Marks m J q τ K pd P sel) (hq : 0 ≤ q)
    (hpd : ∀ d, 1 ≤ d → d + J ≤ m → q/2 ≤ pd d) : Prs J (q/2) (pr P sel) where
  lab x hx := by
    have h1 := hM.lab 1 (by decide) x.val hx (Nat.lt_succ_iff.1 x.2)
    rw [show (ob 1 x.val : Nm m) = (1, x) from ob_eta ((1 : Fin 3), x)] at h1
    rw [h1]; linarith only [hq]
  len d hd hd' := by
    have h1 := hM.len d.val hd hd'
    rw [show (ob 2 d.val : Nm m) = (2, d) from ob_eta ((2 : Fin 3), d)] at h1
    rw [h1]; exact hpd _ hd hd'

set_option maxHeartbeats 1000000 in
/-- **Lists of a typical draw.** -/
theorem mlist_likely {κ g₀ ξ ε₀ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) (hg : 0 < g₀) (hg1 : g₀ ≤ 1) (hξ : 0 < ξ) (hε : 0 < ε₀) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (J : ℕ) (τ K : ℝ) (pd : ℕ → ℝ) (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop), Marks m J q τ K pd P sel →
      (∀ d, 1 ≤ d → d + J ≤ m → q/2 ≤ pd d) → ξ * m ≤ J → 10 * J ≤ m → ∀ (I C : Type) [Fintype I] [DecidableEq I] [Fintype C] (σ : C → I) (T : Finset I),
      (∀ i, ((univ.filter fun c => σ c = i).card : ℝ) ≤ ((m+1 : ℕ) : ℝ)^(1-κ)) → ((cps σ T).card : ℝ) ≤ ((m+1 : ℕ) : ℝ) → g₀ * ((m+1 : ℕ) : ℝ) ≤ ((cps σ T).card : ℝ) →
      prob (Place.both (product fun _ : I => unif m) (product P)) (fun z => ¬ MList (fun c => z.1 (σ c)) J (cps σ T) (g₀ * (q/2)^5 / 100) univ (drawn sel z.2)) ≤ ε₀ := by
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = q/2 := ⟨_, rfl⟩
  rw [← hp₀]
  have hp : 0 < p₀ := by rw [hp₀]; positivity
  have hp1 : p₀ ≤ 1 := by linarith only [hp₀, hq1]
  obtain ⟨gp, hgp⟩ : ∃ gp, gp = g₀ * p₀^5 := ⟨_, rfl⟩
  have hgp0 : 0 < gp := by rw [hgp]; positivity
  have hgp1 : gp ≤ p₀^5 := by rw [hgp]; exact mul_le_of_le_one_left (by positivity) hg1
  obtain ⟨m₁, h₁⟩ := copies_count (κ:=κ) (g₀:=g₀) (p₀:=p₀) (η:=gp*ξ/100) (ε₀:=ε₀/6) 2 hκ hκ1 hg.le hp hp1 (by positivity) (by positivity)
  obtain ⟨m₂, -, h₂⟩ := counts (p₀:=p₀) (η:=gp/400) (ε:=ε₀/6) 2 hp hp1 (by positivity) (by positivity)
  obtain ⟨m₃, h₃⟩ := exists_nat_ge (60/ξ + 100)
  refine ⟨max m₁ (max m₂ m₃), fun m hm J τ K pd 𝒜 _ P sel hM hpd hJ hJ' I C _ _ _ σ T hσ hT hT' => ?_⟩
  rw [← hgp]
  have hm3 : 60/ξ + 100 ≤ m := h₃.trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hx : 0 < 60/ξ := by positivity
  have hm100 : 100 ≤ m := by exact_mod_cast (show (100:ℝ) ≤ m by linarith only [hm3, hx])
  have hmr : (100:ℝ) ≤ m := by exact_mod_cast hm100
  have hJ60 : 60 ≤ J := by
    have h1 : 60/ξ * ξ ≤ m * ξ := mul_le_mul_of_nonneg_right (by linarith only [hm3]) hξ.le
    rw [div_mul_cancel₀ _ hξ.ne'] at h1
    exact_mod_cast (show (60:ℝ) ≤ J by linarith only [h1, hJ])
  have hN : ((m+1 : ℕ) : ℝ) ≤ 2 * m := by push_cast; linarith only [hmr]
  have hN1 : (1:ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hηN : gp*ξ/100 * ((m+1 : ℕ) : ℝ) ≤ gp/50 * (ξ*m) := by
    have := mul_le_mul_of_nonneg_left hN (show 0 ≤ gp*ξ/100 by positivity); linarith only [this]
  have hks (i) : ks σ T i ≤ ((m+1 : ℕ) : ℝ)^(1-κ) := by
    unfold ks; split; exact hσ i; exact rpow_nonneg (by positivity) _
  have hPr := hM.prs hq.le (by rw [← hp₀]; exact hpd)
  rw [← hp₀] at hPr
  have cq := fun (ι : Type) [Fintype ι] => h₁ m ((le_max_left _ _).trans hm) 𝒜 P sel I (ks σ T) ks_nonneg hks (by rw [ks_sum]; exact hT) (by rw [ks_sum]; exact hT') ι
  rw [← hgp] at cq
  have hpow : ((m+1 : ℕ) : ℝ) ≤ ((m+1 : ℕ) : ℝ)^2 := by rw [sq]; exact le_mul_of_one_le_left (by positivity) hN1
  have hpow2 : ((m+1 : ℕ) : ℝ)^2 ≤ ((m+1 : ℕ) : ℝ)^4 := pow_le_pow_right₀ hN1 (by norm_num)
  have i1 : (Fintype.card (Fin (m+1)) : ℝ) ≤ 100 * ((m+1 : ℕ) : ℝ)^4 := by rw [Fintype.card_fin]; linarith only [hpow, hpow2, hN1]
  have i2 : (Fintype.card (Fin (m+1) × Fin (m+1)) : ℝ) ≤ 100 * ((m+1 : ℕ) : ℝ)^4 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq]; linarith only [hpow, hpow2, hN1]
  have t1 := cq (Fin 2) (by rw [Fintype.card_fin, Nat.cast_ofNat]; linarith only [hpow, hpow2, hN1]) (Pa₁ m) (fun _ _ => ∅)
    (fun b a _ => ⟨fun u hu => absurd hu (not_mem_empty u), by simp, fun v hv => absurd hv (not_mem_empty v)⟩) (fun b v => by simp)
  have t2 := cq (Fin (m+1)) i1 Pa₂ Pt₂ (ok₂ hPr hJ') few₂
  have t3 := cq (Fin (m+1) × Fin (m+1)) i2 Pa₃ Pt₃ (ok₃ hPr) few₃
  have t4 := cq (Fin (m+1)) i1 Pa₄ Pt₄ (ok₄ hPr) few₄
  have t5 := cq (Fin (m+1) × Fin (m+1)) i2 Pa₅ Pt₅ (ok₅ hPr hm100) few₅
  have t6 := h₂ m ((le_max_left _ _).trans ((le_max_right _ _).trans hm)) 𝒜 P sel (Fin (m+1) × Fin 2) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have h2 : (m:ℝ) ≤ (m:ℝ)^4 := by
        have := pow_le_pow_right₀ (show (1:ℝ) ≤ m by linarith only [hmr]) (show 1 ≤ 4 by norm_num); rwa [pow_one] at this
      push_cast; linarith only [hmr, h2])
    Pa₆ Pt₆ (fun i d hd => Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hd).1)) (ok₆ hPr hJ' hm100) few₆
  have t6' : prob (Place.both (product fun _ : I => unif m) (product P)) (fun z => ¬ ∀ i : Fin (m+1) × Fin 2, p₀^5 * ((Pa₆ i).card : ℝ) - gp/400 * m ≤
      (((Pa₆ i).filter fun d => Pt₆ i d ⊆ drawn sel z.2).card : ℝ)) ≤ 0 + ε₀/6 :=
    prob_both _ _ (V:=fun _ => True) (by positivity) (by rw [Place.prob_eq]; simp only [not_true_eq_false, if_false]; exact (constant _ 0).le) fun x _ => t6
  have all := and_prob t1 (and_prob t2 (and_prob t3 (and_prob t4 (and_prob t5 t6'))))
  refine (prob_sub _ fun z hz => ?_).trans (all.trans (by linarith only))
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hz
  exact mlist_of hgp0.le hm100 hJ hJ' hJ60 hηN a1 a2 a3 a4 a5 fun i =>
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hgp1 (Nat.cast_nonneg _)) _).trans (a6 i)

end LargeTrees.Rows
