import LargeTrees.Completion.LabelLists
import LargeTrees.Completion.LengthHalves
import LargeTrees.Completion.PivotScan

/-! D.3 §3. Use one successful length pivot and both half-distance
requests simultaneously. They must avoid the two terminals even
when choosing the very first half. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
variable {a c : ℝ} {U : Finset (Slot n)} {s t v : Fin n}
  {ω : Colouring n} {A : Finset (Pair n)}

theorem allowed_diff (h : diff s ∈ poolSlots ω A) : s ∈ lengthSet n := (mem_filter.mp ((diff_in_pool _ _ _).mp h)).1

theorem pivot_requests (hn : 200 ≤ n) (hs : s ∈ lengthSet n) (ht : t ∈ lengthSet n)
    (hne : s ≠ t) (he : oddLen s = oddLen t) (hv : v ∈ pivotBand s)
    (hm : v ≠ halfway s t) (hh : unitSlot (diff s) + unitSlot (diff t) ≤ bag U)
    (hr : ∀ i ∈ (pivotScan n s t).asks v, InRange i →
      FreeAt U (unitSlot (diff s) + unitSlot (diff t)) (drawSlot i)) :
    s ≠ v ∧ t ≠ v ∧ halfSlot s v + halfSlot t v + unitSlot (diff s) +
      unitSlot (diff t) + unitSlot (diff v) ≤ bag U := by
  let H := unitSlot (diff s) + unitSlot (diff t)
  have h₁ := halfGap_lt_pivot hn hv hs
  have h₂ := halfGap_lt_pivot hn hv ht
  have hb := (mem_filter.mp (pivot_allowed hn hv)).2.2
  have hi (i : Fin 3) := hr _ (scan_mem (D:=pivotBand s) (pivotAsk s t) v (mem_univ i))
  have hx : FreeAt U H (diff v) := hi 0 (fun _ => hb)
  have hy : FreeAt U H (diff (halfGap s v)) := hi 1
    (fun _ => show 5*(halfGap s v).val ≤ 4*n by omega)
  have hz : FreeAt U H (diff (halfGap t v)) := hi 2
    (fun _ => show 5*(halfGap t v).val ≤ 4*n by omega)
  have hxy : diff (halfGap s v) ≠ diff v := fun e =>
    h₁.ne (congrArg Fin.val (Slot.diff.inj e))
  have hxz : diff (halfGap t v) ≠ diff v := fun e =>
    h₂.ne (congrArg Fin.val (Slot.diff.inj e))
  have hyz : diff (halfGap s v) ≠ diff (halfGap t v) :=
    fun e => halves_apart hne he hv hm (Slot.diff.inj e)
  have hj := ((hx.after hxy).after hxz).push ((hz.after hyz).push (hy.push hh))
  obtain ⟨hx₁,hx₂⟩ := hx.ne_two
  refine ⟨fun e => hx₁ (congrArg diff e),fun e => hx₂ (congrArg diff e),?_⟩
  unfold H at hj
  unfold halfSlot
  convert hj using 1
  ac_rfl

theorem Fans.length_pivots (hf : Fans (poolSlots ω A) a) (ha : 0 < a) (hn : 200 ≤ n)
    (hA : IsPairing (initE ω) A) (hp : PairSupply (poolSlots ω A) a)
    (ho : PairTests offsetScan a n ω) (ht : PairTests pivotScan a n ω)
    (h₁ : diff s ∈ poolSlots ω A) (h₂ : diff t ∈ poolSlots ω A)
    (he : oddLen s = oddLen t) (hne : diff s ≠ diff t) :
    Many (a*n) (PivotPlan (poolSlots ω A) 1 lengthTag otherLength (diff s) (diff t) a) := by
  have hh := two_units h₁ h₂ hne
  have hs := allowed_diff h₁
  have ht' := allowed_diff h₂
  have hst : s ≠ t := fun h => hne (congrArg diff h)
  apply (ht s t (pivot_wide hn he) A _ {halfway s t} hh
    (by simp [amount_add,amount_unit]) (by simp)).map diff
  · exact fun _ _ _ _ e => Slot.diff.inj e
  rintro v ⟨hv,hm,hr⟩
  have hv' : v ∈ pivotBand s := hv
  obtain ⟨hsv,htv,hj⟩ := pivot_requests hn hs ht' hst he hv'
    (fun e => hm (mem_singleton.mpr e)) hh hr
  have hm' := pivot_allowed hn hv'
  have he' := pivot_parity hv'
  exact ⟨halfSlot s v,halfSlot t v,by simp [halfSlot,amount_unit],hj,
    hf.length_half ha hn hA hp ho hs hm' hsv he',
    hf.length_half ha hn hA hp ho ht' hm' htv (he.symm.trans he')⟩

theorem Fans.length_lists (hf : Fans (poolSlots ω A) a) (ha : 0 < a) (hn : 200 ≤ n)
    (hA : IsPairing (initE ω) A) (hp : PairSupply (poolSlots ω A) a)
    (ho : PairTests offsetScan a n ω) (ht : PairTests pivotScan a n ω)
    (h₁ : c ≤ a) (h₅ : c ≤ a^5) :
    HalfLists (poolSlots ω A) 1 1 lengthTag otherLength c := by
  intro i hi j hj he hk hne
  obtain ⟨s,rfl⟩ := diff_of_grade hk
  obtain ⟨t,rfl⟩ := diff_of_grade (he ▸ hk : grade (part j) = 1)
  exact pivot_lists (hf.length_pivots ha hn hA hp ho ht hi hj
    (diff_parity_of_part he) hne) (by decide) ha (by omega) h₁ h₅

end LargeTrees.Completion
