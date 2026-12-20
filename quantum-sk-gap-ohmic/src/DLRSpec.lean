module
public import DLRMoving


/-! Moments -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}

def yesP (t : ℝ) (y : PathP) : ℝ := if bitP y t then 1 else 0
def bothP (s t : ℝ) (y : PathP) := yesP s y * yesP t y
def meanP (ν : Measure PathP) (t : ℝ) := ∫ y, yesP t y ∂ν
def jointP (ν : Measure PathP) (s t : ℝ) := ∫ y, bothP s t y ∂ν
def spinCovP (ν : Measure PathP) (s t : ℝ) :=
  (∫ y, signP y s * signP y t ∂ν) - (∫ y, signP y s ∂ν) * (∫ y, signP y t ∂ν)

theorem yesMeasP (t : ℝ) : Measurable (yesP t) :=
  Measurable.ite (measurableSet_eq_fun (bitMeas t) measurable_const) measurable_const measurable_const
theorem bothMeasP (s t : ℝ) : Measurable (bothP s t) := (yesMeasP s).mul (yesMeasP t)
theorem yesRangeP (t : ℝ) (y : PathP) : yesP t y ∈ Set.Icc (0:ℝ) 1 := by
  unfold yesP;split <;> simp
theorem yesBoundP (t : ℝ) (y : PathP) : |yesP t y| ≤ 1 := by
  rw [abs_of_nonneg (yesRangeP _ _).1];exact (yesRangeP _ _).2
theorem bothBoundP (s t : ℝ) (y : PathP) : |bothP s t y| ≤ 1 := by
  rw [bothP,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (yesBoundP _ _)).trans (yesBoundP _ _)
theorem signYesP (y : PathP) (t : ℝ) : signP y t = 2*yesP t y - 1 := by
  simp only [signP,sg,yesP];split <;> norm_num

variable [IsProbabilityMeasure ν]
theorem intBddP {f : PathP → ℝ} (m : Measurable f) {c : ℝ} (b : ∀ y, |f y| ≤ c) :
    Integrable f ν :=
  (integrable_const c).mono' m.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs];exact b y)

theorem meanRangeP (t : ℝ) : meanP ν t ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun y => (yesRangeP t y).1),?_⟩
  have e := integral_mono (μ:=ν) (intBddP (yesMeasP t) (yesBoundP t))
    (integrable_const 1) (fun y => (yesRangeP t y).2)
  simpa [meanP] using e

theorem signMeanP (t : ℝ) : (∫ y, signP y t ∂ν) = 2*meanP ν t - 1 := by
  simp_rw [signYesP]
  rw [integral_sub ((intBddP (yesMeasP t) (yesBoundP t)).const_mul _) (integrable_const _),
    integral_const_mul]
  simp [meanP]

theorem covIdentityP (s t : ℝ) : spinCovP ν s t = 4*(jointP ν s t - meanP ν s * meanP ν t) := by
  have i := intBddP (ν:=ν) (bothMeasP s t) (bothBoundP s t)
  have j := intBddP (ν:=ν) (yesMeasP s) (yesBoundP s)
  have k := intBddP (ν:=ν) (yesMeasP t) (yesBoundP t)
  have e (y) : signP y s * signP y t = 4*bothP s t y-2*yesP s y-2*yesP t y + 1 := by
    rw [signYesP,signYesP,bothP];ring
  rw [spinCovP,signMeanP,signMeanP]
  simp_rw [e]
  erw [integral_add (((i.const_mul 4).sub (j.const_mul 2)).sub (k.const_mul 2))
    (integrable_const _),integral_sub ((i.const_mul 4).sub (j.const_mul 2)) (k.const_mul 2),
    integral_sub (i.const_mul 4) (j.const_mul 2)]
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul,meanP,jointP]
  ring

end Marked
end
end

/-! Observe -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}

theorem ratioLocalP (T h : ℝ) (K : ℝ → ℝ) (z : PathP) (f : PathP → ℝ)
    (i : ∀ y, f (glueP T z y) = f y) :
    ratioP μ (lineWtP T h K z) f = condP μ T h K f z := by
  simp only [ratioP,condP,normP,i]

variable [IsProbabilityMeasure μ]
theorem movingMeanP (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (p : RateP Γ μ) (t : 0 < T) (h : ℝ) (z : PathP) (i : ∀ m, SiteAt g m)
    (u : ∀ m, |site g m (i m)| < T) :
    Tendsto (fun m => probP (pinLawP g m T Γ h K z) (i m) -
      condP μ T h K (yesP (site g m (i m))) z) atTop (𝓝 0) := by
  apply (movingRatio g a sk hi p t h z (fun m => yesP (site g m (i m)))
    (fun _ => yesMeasP _) (fun _ => yesBoundP _)).congr
  intro m
  have r := meshRatio p g m T h K z (seeP (i m))
  rw [probMass] at r
  exact congrArg₂ (· - ·) r (ratioLocalP _ _ _ _ _ fun y => by
    simp only [yesP,glueInside _ _ _ (u m)])

theorem movingPairP (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (p : RateP Γ μ) (t : 0 < T) (h : ℝ) (z : PathP) (i j : ∀ m, SiteAt g m)
    (u : ∀ m, |site g m (i m)| < T) (v : ∀ m, |site g m (j m)| < T) :
    Tendsto (fun m => pairP (pinLawP g m T Γ h K z) (i m) (j m) -
      condP μ T h K (bothP (site g m (i m)) (site g m (j m))) z) atTop (𝓝 0) := by
  apply (movingRatio g a sk hi p t h z (fun m => bothP (site g m (i m)) (site g m (j m)))
    (fun _ => bothMeasP _ _) (fun _ => bothBoundP _ _)).congr
  intro m
  have r := meshRatio p g m T h K z (fun x => seeP (i m) x * seeP (j m) x)
  rw [pairMass] at r
  exact congrArg₂ (· - ·) r (ratioLocalP _ _ _ _ _ fun y => by
    simp only [bothP,yesP,glueInside _ _ _ (u m),glueInside _ _ _ (v m)])

end Marked
end
end

/-! Spec -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}

/-- DLR invariance on centered intervals. The operator is the concrete pinned
    free-path integral, including the interaction with the entire exterior. -/
structure DLRP (Γ h : ℝ) (K : ℝ → ℝ) (μ ν : Measure PathP) : Prop where
  rate : RateP Γ μ
  resample : ∀ T : ℝ, 0 < T → ∀ f : PathP → ℝ, Measurable f → (∀ y, |f y| ≤ 1) →
    (∫ z, f z ∂ν) = ∫ z, condP μ T h K f z ∂ν

/-- The physical line input does not refer to any grids or approximations. -/
def TelegraphP (Γ h : ℝ) (K G : ℝ → ℝ) :=
  ∃ μ ν : Measure PathP, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    DLRP Γ h K μ ν ∧ ∀ t, G t = spinCovP ν 0 t

def OutsideP (T : ℝ) (b : PathP → ℝ) :=
  ∀ y z : PathP, (∀ u, T ≤ |u| → bitP y u = bitP z u) → b y = b z

theorem extLocalP (K : ℝ → ℝ) (T : ℝ) {y z : PathP}
    (e : ∀ u, T ≤ |u| → bitP y u = bitP z u) : exteriorP K T y = exteriorP K T z := by
  have eq : outsideP T y = outsideP T z := by
    funext t
    unfold outsideP
    split
    · next a => rw [signP,signP,e t a.le]
    · rfl
  funext u
  simp only [exteriorP,eq]

theorem condLocalP (μ : Measure PathP) (T h : ℝ) (K : ℝ → ℝ) (f : PathP → ℝ) :
    OutsideP T (condP μ T h K f) := by
  intro y z e
  have w : lineWtP T h K y = lineWtP T h K z := by
    funext x
    simp only [lineWtP,lineActP,extLocalP K T e,e (-T) (by rw [abs_neg];exact le_abs_self _),
      e T (le_abs_self _)]
  have j (x : PathP) : glueP T y x = glueP T z x := by
    apply Subtype.ext
    funext u
    change stitchP T y x u = stitchP T z x u
    unfold stitchP
    split
    · rfl
    · next q =>
      apply e
      by_contra! k
      exact q ⟨(abs_lt.mp k).1.le,(abs_lt.mp k).2⟩
  simp only [condP,w,normP,j]

theorem dlrOutsideP (law : DLRP Γ h K μ ν) (t : 0 < T)
    {b f : PathP → ℝ} (o : OutsideP T b)
    (bm : Measurable b) (bb : ∀ y, |b y| ≤ 1) (fm : Measurable f) (fb : ∀ y, |f y| ≤ 1) :
    (∫ z, b z * f z ∂ν) = ∫ z, b z * condP μ T h K f z ∂ν := by
  rw [law.resample T t (fun y => b y * f y) (bm.mul fm) (fun y => by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (fb y)).trans (bb y))]
  exact integral_congr_ae (ae_of_all _ fun z => condExteriorP T h K z f b (fun y => o y z))

end Marked
end
end

/-! Nested -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem nestedSpecP (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (law : DLRP Γ h K μ ν) {S : ℝ} (s : 0 < S) (st : S ≤ T)
    {f : PathP → ℝ} (fm : Measurable f) (fb : ∀ y, |f y| ≤ 1) :
    condP μ T h K (condP μ S h K f) =ᵐ[ν] condP μ T h K f := by
  have t := s.trans_le st
  let A := condP μ T h K (condP μ S h K f)
  let B := condP μ T h K f
  have sm := condMeasP (μ:=μ) g sk hi S h fm
  have sb := fun y => condBoundP g a sk hi law.rate s h y fb
  have am : Measurable A := condMeasP g sk hi T h sm
  have bm : Measurable B := condMeasP g sk hi T h fm
  have ab (y) : |A y| ≤ 1 := condBoundP g a sk hi law.rate t h y sb
  have bb (y) : |B y| ≤ 1 := condBoundP g a sk hi law.rate t h y fb
  let d := fun y => (A y-B y)/2
  have dm : Measurable d := (am.sub bm).div_const _
  have db (y) : |d y| ≤ 1 := by
    unfold d
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num),div_le_iff₀ zero_lt_two]
    linarith [abs_sub (A y) (B y),ab y,bb y]
  have o : OutsideP T d := by
    intro y z q
    unfold d A B
    rw [condLocalP _ _ _ _ _ y z q,condLocalP _ _ _ _ _ y z q]
  have u : OutsideP S d := fun y z q => o y z (fun r v => q r (st.trans v))
  have eq : (∫ y, d y * A y ∂ν) = ∫ y, d y * B y ∂ν := by
    rw [← dlrOutsideP law t o dm db sm sb,← dlrOutsideP law s u dm db fm fb,
      dlrOutsideP law t o dm db fm fb]
  have da := (intBddP (ν:=ν) am ab).bdd_mul dm.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs];exact db y)
  have dc := (intBddP (ν:=ν) bm bb).bdd_mul dm.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs];exact db y)
  have j : ∀ᵐ y ∂ν, d y * A y - d y * B y = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (da.sub dc)).mp ?_
    · filter_upwards with y
      change (0:ℝ) ≤ d y * A y - d y * B y
      unfold d
      nlinarith [sq_nonneg (A y - B y)]
    · exact (integral_sub da dc).trans (sub_eq_zero.mpr eq)
  filter_upwards [j] with y e
  change A y = B y
  unfold d at e
  nlinarith [sq_nonneg (A y-B y)]

end Marked
end
end

#print Marked.DLRP
#check Marked.yesMeasP
#print axioms Marked.yesMeasP
#check Marked.bothMeasP
#print axioms Marked.bothMeasP
#check Marked.yesRangeP
#print axioms Marked.yesRangeP
#check Marked.yesBoundP
#print axioms Marked.yesBoundP
#check Marked.bothBoundP
#print axioms Marked.bothBoundP
#check Marked.signYesP
#print axioms Marked.signYesP
#check Marked.intBddP
#print axioms Marked.intBddP
#check Marked.meanRangeP
#print axioms Marked.meanRangeP
#check Marked.signMeanP
#print axioms Marked.signMeanP
#check Marked.covIdentityP
#print axioms Marked.covIdentityP
#check Marked.ratioLocalP
#print axioms Marked.ratioLocalP
#check Marked.movingMeanP
#print axioms Marked.movingMeanP
#check Marked.movingPairP
#print axioms Marked.movingPairP
#check Marked.extLocalP
#print axioms Marked.extLocalP
#check Marked.condLocalP
#print axioms Marked.condLocalP
#check Marked.dlrOutsideP
#print axioms Marked.dlrOutsideP
#check Marked.nestedSpecP
#print axioms Marked.nestedSpecP
