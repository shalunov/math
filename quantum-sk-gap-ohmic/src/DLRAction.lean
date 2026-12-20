module
public import DLRExchange


/-! Slices -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}

def squareP : Measure (ℝ × ℝ) := volume.prod volume
def localFieldP (T h : ℝ) (p : PathP) (t : ℝ) :=
  if |t| ≤ T then signP p t * h else 0
open scoped Classical
def sectionP (T : ℝ) (K : ℝ → ℝ) (p : PathP) (U : Set ℝ) (x : ℝ × ℝ) :=
  if |x.1| ≤ T then signP p x.1 * K (x.1-x.2) * (if x.2 ∈ U then signP p x.2 else 0) else 0
def touchingP (T : ℝ) (K : ℝ → ℝ) (p : PathP) (x : ℝ × ℝ) :=
  if |x.1| ≤ T ∨ |x.2| ≤ T then signP p x.1 * K (x.1-x.2) * signP p x.2 else 0
def configP (T h : ℝ) (K : ℝ → ℝ) (p : PathP) :=
  (∫ t, localFieldP T h p t) + (∫ x, touchingP T K p x ∂squareP)/2

theorem fieldIntP (T h : ℝ) (p : PathP) : Integrable (localFieldP T h p) := by
  apply (boxInt T |h|).mono'
  · exact (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      ((signMeasP p).mul_const h) measurable_const).aestronglyMeasurable
  filter_upwards with t
  rw [localFieldP,boxP,Set.indicator_apply]
  split
  · next u =>
    rw [if_pos (show t ∈ Set.Icc (-T-1) (T+1) from
      ⟨by linarith [(abs_le.mp u).1],by linarith [(abs_le.mp u).2]⟩),
      Real.norm_eq_abs,abs_mul,signUnitP,one_mul]
  · split <;> simp

theorem sliceIntP (sk : Spectral K) (hi : Integrable K) (T : ℝ) (p : PathP)
    {U : Set ℝ} (u : MeasurableSet U) : Integrable (sectionP T K p U) squareP := by
  have k := bath_profile sk hi
  let d := fun x : ℝ × ℝ => if |x.1| ≤ T then K (x.1-x.2) else 0
  have b : Measurable (fun x : ℝ × ℝ => K (x.1-x.2)) :=
    (specContinuous sk).measurable.comp (measurable_fst.sub measurable_snd)
  have c : MeasurableSet {x : ℝ × ℝ | |x.1| ≤ T} :=
    measurableSet_le (by fun_prop) measurable_const
  have j : Integrable d (volume.prod volume) := by
    rw [integrable_prod_iff ((Measurable.ite c b measurable_const).aestronglyMeasurable)]
    constructor
    · filter_upwards with x
      by_cases y : |x| ≤ T
      · simpa [d,y] using hi.comp_sub_left x
      · simp [y]
    · have e : (fun x => ∫ y, ‖d (x,y)‖) =
          (Set.Icc (-T) T).indicator (fun _ => ∫ s, ‖K s‖) := by
        funext t
        by_cases r : |t| ≤ T
        · simp only [d,if_pos r,Set.indicator_of_mem (show t ∈ Set.Icc (-T) T from abs_le.mp r)]
          exact integral_sub_left_eq_self (fun s => ‖K s‖) volume t
        · simp [d,r,Set.indicator_of_notMem (show t ∉ Set.Icc (-T) T from mt abs_le.mpr r)]
      rw [e]
      exact (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  apply j.mono'
  · exact (Measurable.ite c ((((signMeasP p).comp measurable_fst).mul b).mul
      (Measurable.ite (measurable_snd u) ((signMeasP p).comp measurable_snd) measurable_const))
        measurable_const).aestronglyMeasurable
  filter_upwards with x
  unfold sectionP d
  split
  · split <;> simp [Real.norm_eq_abs,signUnitP,abs_of_nonneg (k.nn _),k.nn]
  · simp

end Marked
end
end

/-! Touch -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}

def coreP (T : ℝ) := {u : ℝ | |u| ≤ T}
theorem coreMeasP (T : ℝ) : MeasurableSet (coreP T) :=
  measurableSet_le (by fun_prop) measurable_const

theorem kFlipP (p : Profile K) (x y : ℝ) : K (x-y) = K (y-x) :=
  le_antisymm (p.dec (abs_sub_comm _ _).le) (p.dec (abs_sub_comm _ _).le)

theorem touchingEqP (k : Profile K) (T : ℝ) (p : PathP) :
    touchingP T K p =
      (sectionP T K p (coreP T) + sectionP T K p (coreP T)ᶜ) +
        sectionP T K p (coreP T)ᶜ ∘ Prod.swap := by
  funext x
  simp only [touchingP,Pi.add_apply,sectionP,coreP,Set.mem_compl_iff,Set.mem_ofPred_eq,
    Function.comp_apply,Prod.fst_swap,Prod.snd_swap]
  rw [kFlipP k x.2 x.1]
  by_cases a : |x.1| ≤ T <;> by_cases b : |x.2| ≤ T <;> simp [a,b]
  ring

theorem touchingIntP (sk : Spectral K) (hi : Integrable K) (T : ℝ) (p : PathP) :
    Integrable (touchingP T K p) squareP := by
  have x := sliceIntP sk hi T p (coreMeasP T)
  have y := sliceIntP sk hi T p (coreMeasP T).compl
  rw [touchingEqP (bath_profile sk hi)]
  exact (x.add y).add y.swap

theorem touchingIntegralP (sk : Spectral K) (hi : Integrable K) (T : ℝ) (p : PathP) :
    (∫ x, touchingP T K p x ∂squareP) =
      (∫ x, sectionP T K p (coreP T) x ∂squareP) +
      2 * (∫ x, sectionP T K p (coreP T)ᶜ x ∂squareP) := by
  have x := sliceIntP sk hi T p (coreMeasP T)
  have y := sliceIntP sk hi T p (coreMeasP T).compl
  rw [touchingEqP (bath_profile sk hi)]
  erw [integral_add (x.add y) y.swap,integral_add x y]
  unfold squareP
  simp only [Function.comp_apply,integral_prod_swap]
  ring

theorem extRowP (T : ℝ) (K : ℝ → ℝ) (p : PathP) (t : ℝ) :
    (∫ v, sectionP T K p (coreP T)ᶜ (t,v)) =
      meshFn T (fun s => signP p s * exteriorP K T p s) t := by
  rw [meshFn,exteriorP,← integral_const_mul]
  rw [← integral_sub_left_eq_self (fun u => signP p t * (K u * outsideP T p (t-u))) volume t]
  by_cases e : |t| ≤ T
  · simp [sectionP,coreP,e,outsideP,not_le,mul_assoc]
  · simp [sectionP,e]

theorem configActP (sk : Spectral K) (hi : Integrable K) (T h : ℝ) (p : PathP) :
    configP T h K p = lineActP T h K p p := by
  have x := sliceIntP sk hi T p (coreMeasP T)
  have y := sliceIntP sk hi T p (coreMeasP T).compl
  have j : (fun t => meshFn T (fun u => signP p u * (h+exteriorP K T p u)) t) =
      fun t => localFieldP T h p t + ∫ v, sectionP T K p (coreP T)ᶜ (t,v) := by
    funext t
    rw [extRowP,localFieldP,meshFn,meshFn]
    split <;> ring
  have w (t : ℝ) : (∫ v, sectionP T K p (coreP T) (t,v)) =
      meshFn T (fun u => ∫ v, meshFn T (fun s => signP p u * K (u-s)*signP p s) v) t := by
    by_cases r : |t| ≤ T
    · simp [sectionP,coreP,meshFn,r]
      apply integral_congr_ae
      filter_upwards with v
      by_cases k : |v| ≤ T <;> simp [k]
    · simp [sectionP,meshFn,r]
  rw [configP,touchingIntegralP sk hi,lineActP,j]
  unfold squareP at *
  rw [integral_prod _ x,integral_prod _ y,integral_add (fieldIntP T h p) y.integral_prod_left]
  simp_rw [w]
  ring

end Marked
end
end

/-! Cancel -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}

theorem configOutsideP (sk : Spectral K) (hi : Integrable K) (h : ℝ) (st : S ≤ T) :
    OutsideP S (fun p => configP T h K p - configP S h K p) := by
  intro p q e
  have v (u : ℝ) (k : ¬ |u| ≤ S) : signP p u = signP q u := by
    rw [signP,signP,e u (lt_of_not_ge k).le]
  have j (u) : localFieldP T h p u - localFieldP S h p u =
      localFieldP T h q u - localFieldP S h q u := by
    by_cases l : |u| ≤ S
    · simp [localFieldP,l,l.trans st]
    · simp only [localFieldP,v _ l]
  have w (x) : touchingP T K p x - touchingP S K p x =
      touchingP T K q x - touchingP S K q x := by
    by_cases l : |x.1| ≤ S ∨ |x.2| ≤ S
    · have b : |x.1| ≤ T ∨ |x.2| ≤ T := l.imp (fun u => u.trans st) (fun u => u.trans st)
      simp only [touchingP,if_pos l,if_pos b,sub_self]
    · rw [not_or] at l
      simp only [touchingP,v _ l.1,v _ l.2]
  have a := integral_congr_ae (μ:=volume) (ae_of_all _ j)
  have b := integral_congr_ae (μ:=squareP) (ae_of_all _ w)
  rw [integral_sub (fieldIntP T h p) (fieldIntP S h p),
    integral_sub (fieldIntP T h q) (fieldIntP S h q)] at a
  rw [integral_sub (touchingIntP sk hi T p) (touchingIntP sk hi S p),
    integral_sub (touchingIntP sk hi T q) (touchingIntP sk hi S q)] at b
  unfold configP;linarith only [a,b]

theorem glueClosedP (T : ℝ) (z y : PathP) (p : y ∈ pinSetP T z) (u : ℝ) (e : |u| ≤ T) :
    bitP (glueP T z y) u = bitP y u := by
  change stitchP T z y u = _
  rw [stitchP]
  split
  · rfl
  · next k =>
    have w := abs_le.mp e
    have d : u = T := le_antisymm w.2 (le_of_not_gt fun v => k ⟨w.1,v⟩)
    rw [d];exact p.2.symm

theorem configGluedP (sk : Spectral K) (hi : Integrable K) (h : ℝ)
    (z y : PathP) (p : y ∈ pinSetP T z) :
    configP T h K (glueP T z y) = lineActP T h K z y := by
  rw [configActP sk hi,lineActP,lineActP,extLocalP K T (glueOutside T z y p)]
  have d (t : ℝ) (a : |t| ≤ T) : signP (glueP T z y) t = signP y t := by
    rw [signP,signP,glueClosedP T z y p t a]
  congr 1
  · apply integral_congr_ae
    filter_upwards with t
    unfold meshFn;split
    · next a => simp only [d _ a]
    · rfl
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [meshFn,meshFn]
  split
  · next a =>
    rw [d _ a]
    apply integral_congr_ae
    filter_upwards with v
    unfold meshFn;split
    · next b => simp only [d _ b]
    · rfl
  · rfl

end Marked
end
end


#check Marked.fieldIntP
#print axioms Marked.fieldIntP
#check Marked.sliceIntP
#print axioms Marked.sliceIntP
#check Marked.coreMeasP
#print axioms Marked.coreMeasP
#check Marked.kFlipP
#print axioms Marked.kFlipP
#check Marked.touchingEqP
#print axioms Marked.touchingEqP
#check Marked.touchingIntP
#print axioms Marked.touchingIntP
#check Marked.touchingIntegralP
#print axioms Marked.touchingIntegralP
#check Marked.extRowP
#print axioms Marked.extRowP
#check Marked.configActP
#print axioms Marked.configActP
#check Marked.configOutsideP
#print axioms Marked.configOutsideP
#check Marked.glueClosedP
#print axioms Marked.glueClosedP
#check Marked.configGluedP
#print axioms Marked.configGluedP
