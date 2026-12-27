import LargeTrees.Completion.Pinned

/-! D.3 §2, restoration of forced tests. The full weight is normalized
by the number of tuples with repetitions. A pinned boundary label forces
two coordinates of the product. Adapted from Graceful/Trials, where
removing the prescribed position also uses the product over its complement. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def allSites (p : Pair n) (x : Inside n) := univ.image (site p x)
def initialWeight (q : ℝ) (z : Row n) :=
  invWeight q (allSites z.1 z.2) / (Omega n).card
def realized (q : ℝ) (ω : Colouring n) (p : Pair n) (x : Inside n) :=
  if Clean p x then sampleWeight q ω (allSites p x) / (Omega n).card else 0
def loadAt (q : ℝ) (ω : Colouring n) (p : Pair n) (f : Focus) (a : Fin n) :=
  ∑ x ∈ choices f a, realized q ω p x

def labelFactor (q : ℝ) (ω : Colouring n) (a : Fin n) := factor q ω (false,a)
def lengthFactor (q : ℝ) (ω : Colouring n) (d : Fin n) := factor q ω (true,d)
def restored (q : ℝ) (ω : Colouring n) (p : Pair n) (a : Fin n) : Focus → ℝ
  | .all => 1
  | .inner _ => lengthFactor q ω a
  | .label i => labelFactor q ω a *
      (if i = 0 then lengthFactor q ω (gap p.1 a)
       else if i = 5 then lengthFactor q ω (gap p.2 a) else 1)

variable {q δ : ℝ} {p : Pair n} {a : Fin n} {x : Inside n}
  {f : Focus} {ω : Colouring n}

theorem forced_product (q : ℝ) (ω : Colouring n) (p : Pair n) (hx : window f a x) :
    (∏ r ∈ forced f, factor q ω (site p x r)) = restored q ω p a f := by
  cases f with
  | all => simp [forced,restored]
  | inner e =>
    have he : gap (x e.castSucc) (x e.succ) = a := hx.resolve_left (by simp)
    simp [forced,site,inner_edge,he,restored,lengthFactor]
  | label i =>
    have he : x i = a := hx.resolve_left (by simp)
    subst a
    by_cases h₀ : i = 0
    · subst i
      simp [forced,site,restored,labelFactor,lengthFactor]
      exact Or.inl rfl
    by_cases h₅ : i = 5
    · subst i
      have h₆ : edge p x 6 = gap p.2 (x 5) := gap_symm _ _
      simp [forced,site,h₆,restored,labelFactor,lengthFactor]
    simp [forced,site,h₀,h₅,restored,labelFactor]

theorem split_product (q : ℝ) (ω : Colouring n) (hx : window f a x) (hc : Clean p x) :
    sampleWeight q ω (allSites p x) =
      restored q ω p a f * sampleWeight q ω ((pinned p f a).need x) := by
  rw [← forced_product q ω p hx]
  unfold sampleWeight allSites
  simp only [pinned,prod_image hc.1.injOn]
  exact (prod_mul_prod_compl (forced f) (fun r => factor q ω (site p x r))).symm

theorem load_restored (q : ℝ) (ω : Colouring n) (p : Pair n) (f : Focus) (a : Fin n) :
    loadAt q ω p f a =
      restored q ω p a f * observed q ω (pinned p f a) / (Omega n).card := by
  unfold loadAt realized observed
  rw [← sum_filter,mul_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  rw [split_product q ω (mem_filter.mp hx).2 hc,div_eq_mul_inv]

theorem restored_bounds (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) (ω : Colouring n)
    (p : Pair n) (a : Fin n) (f : Focus) :
    0 ≤ restored q ω p a f ∧ restored q ω p a f ≤ cap q ^ 2 := by
  have hu := one_le_cap hq hq'
  have hv : cap q ≤ cap q^2 := by nlinarith
  have hd (d) : 0 ≤ lengthFactor q ω d ∧ lengthFactor q ω d ≤ cap q :=
    factor_bounds hn hq hq'
  cases f with
  | all => exact ⟨zero_le_one,hu.trans hv⟩
  | inner _ => exact ⟨(hd a).1,(hd a).2.trans hv⟩
  | label i =>
    have hx : 0 ≤ labelFactor q ω a ∧ labelFactor q ω a ≤ cap q :=
      factor_bounds hn hq hq'
    simp only [restored]
    rw [pow_two]
    split_ifs
    · exact ⟨mul_nonneg hx.1 (hd _).1,mul_le_mul hx.2 (hd _).2 (hd _).1 (cap_pos hq).le⟩
    · exact ⟨mul_nonneg hx.1 (hd _).1,mul_le_mul hx.2 (hd _).2 (hd _).1 (cap_pos hq).le⟩
    exact ⟨mul_nonneg hx.1 zero_le_one,mul_le_mul hx.2 hu zero_le_one (cap_pos hq).le⟩

theorem labelFactor_zero (h : a ∉ initP ω) : labelFactor q ω a = 0 := by
  simp [initP] at h
  simp [labelFactor,factor,h]

theorem lengthFactor_zero (h : a ∉ initD ω) : lengthFactor q ω a = 0 := by
  by_cases ha : a ∈ lengthSet n
  · simp [initD,ha] at h
    simp [lengthFactor,factor,h]
  exact factor_unsupported (true,a) (fun hh => ha (hh rfl)) _ _

theorem initial_bounds (p : Pair n) (x : Inside n) (hp : Central p) (hx : x ∈ Omega n)
    (hc : Clean p x) (hq : 0 < q) (hq' : q < 1/10000) (hn : 20 ≤ n) :
    1/(n:ℝ)^6 ≤ initialWeight q (p,x) ∧
      initialWeight q (p,x) + 1/(n:ℝ)^6 ≤ (64*weightCap q+1)/(n:ℝ)^6 := by
  have hs : (allSites p x).card ≤ 16 :=
    card_image_le.trans ((card_le_univ _).trans (show Fintype.card Pin ≤ 16 by decide))
  have ha : ∀ i ∈ allSites p x, admissible i := by
    intro i hi
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    exact site_admissible hp hx hc r
  obtain ⟨hl,hu⟩ := invWeight_bounds hn hq hq' ha hs
  have ho := omega_pos hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : ((Omega n).card:ℝ) ≤ (n:ℝ)^6 := by
    have he := card_le_univ (Omega n)
    simp only [Inside,Fintype.card_fun,Fintype.card_fin] at he
    exact_mod_cast he
  change 1/(n:ℝ)^6 ≤ invWeight q (allSites p x)/(Omega n).card ∧
    invWeight q (allSites p x)/(Omega n).card + _ ≤ _
  constructor
  · exact div_le_div₀ (zero_le_one.trans hl) hl ho hm
  rw [add_div]
  refine add_le_add ?_ le_rfl
  rw [div_le_div_iff₀ ho (by positivity)]
  apply (mul_le_mul_of_nonneg_right hu (by positivity)).trans
  rw [mul_assoc 64,mul_left_comm 64]
  exact mul_le_mul_of_nonneg_left (n_le_omega hn) (weightCap_pos hq).le

end LargeTrees.Completion
