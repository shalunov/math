module
public import WeightedShellCoercive15
public import Mathlib.MeasureTheory.Function.Jacobian
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Function ENNReal NNReal
namespace EAC.ResultI.Weighted15

/-- On a disjoint sheet partition, the number of images containing a target
point is bounded by the number of source points above it. No measurable enumeration
of the finite fiber is assumed. -/
theorem disjoint_sheet_multiplicity {X Y:Type*} (f:X→Y) (s:Set X) (p:ℕ→Set X)
    (sub:∀i,p i⊆s) (sep:Pairwise (Disjoint on p)) (y:Y) :
    (∑'i,((f '' p i).indicator (fun _=>1: Y→ℝ≥0∞)) y)≤((s∩f ⁻¹' {y}).encard:ℝ≥0∞):=by
  classical
  let J:Set ℕ:={i|y∈f '' p i}
  let K:Set X:=s∩f ⁻¹' {y}
  have ex (i:J):∃x:K,x.val∈p i:=by
    obtain ⟨x,hx,eq⟩:=i.property
    refine ⟨⟨x,sub i hx,?_⟩,hx⟩;exact eq
  let g:J→K:=fun i=>(ex i).choose
  have mem (i:J):(g i).val∈p i:=(ex i).choose_spec
  have inj:Function.Injective g:=by
    intro i j eq;apply Subtype.ext;by_contra ne
    apply Set.disjoint_left.mp (sep ne) (mem i);rw [eq];exact mem j
  have card:J.encard≤K.encard:=ENat.card_le_card_of_injective inj
  calc
    _ = ∑'i,J.indicator (fun _=>1:ℕ→ℝ≥0∞) i:=by rfl
    _= (J.encard:ℝ≥0∞):=by rw [←tsum_subtype,ENNReal.tsum_set_one]
    _ ≤ _:=ENat.toENNReal_le.mpr card

/-- Finite sheet area bound in an arbitrary real finite dimensional projection
chart, with only an a.e. fiber bound on target (allowing exceptional algebraic fibers). -/
theorem area_of_sheet_partition {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ:Measure X) [μ.IsAddHaarMeasure]
    (f:X→X) (df:X→X→L[ℝ]X) (s b:Set X) (mb:MeasurableSet b)
    (der:∀x∈s,HasFDerivWithinAt f (df x) s x) (fb:MapsTo f s b)
    (p:ℕ→Set X) (cov:s=⋃i,p i) (sep:Pairwise (Disjoint on p))
    (ms:∀i,MeasurableSet (p i)) (inj:∀i,InjOn f (p i))
    (D:ℕ) (fib:∀ᵐ y ∂μ,(s∩f ⁻¹' {y}).encard≤D):
    (∫⁻x in s,ENNReal.ofReal |(df x).det| ∂μ) ≤ D*μ b:=by
  classical
  have sub (i):p i⊆s:=by rw [cov];exact Set.subset_iUnion .. 
  have dr (i) (x) (h:x∈p i):HasFDerivWithinAt f (df x) (p i) x:=(der x (sub i h)).mono (sub i)
  have me (i):MeasurableSet (f '' p i):=measurable_image_of_fderivWithin (ms i) (dr i) (inj i)
  let u:ℕ→X→ℝ≥0∞:=fun i=>(f '' p i).indicator (fun _=>1)
  have ui (i):AEMeasurable (u i) μ:=(measurable_const.indicator (me i)).aemeasurable
  have one (i):μ (f '' p i) = ∫⁻y,u i y ∂μ:=by
    change _ = ∫⁻y,(f '' p i).indicator (fun _=>1) y ∂μ
    simp [lintegral_indicator (me i)]
  calc
    _ = ∑' i,∫⁻x in p i, ENNReal.ofReal |(df x).det| ∂μ:=by conv_lhs=>rw [cov];exact lintegral_iUnion ms sep _
    _ = ∑'i,μ (f '' p i):=tsum_congr fun i=>lintegral_abs_det_fderiv_eq_addHaar_image μ (ms i) (dr i) (inj i)
    _ = ∫⁻y,∑'i,u i y ∂μ:=by simp_rw [one];exact (lintegral_tsum ui).symm
    _ ≤ ∫⁻y,b.indicator (fun _=>(D:ℝ≥0∞)) y ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [fib] with y hy
      by_cases hyb:y∈b
      · rw [Set.indicator_of_mem hyb]
        exact (disjoint_sheet_multiplicity f s p sub sep y).trans (ENat.toENNReal_le_natCast.mpr hy)
      · rw [Set.indicator_of_notMem hyb];apply le_of_eq
        apply ENNReal.tsum_eq_zero.mpr;intro i
        apply Set.indicator_of_notMem;exact fun ⟨x,hx,e⟩=>hyb (e ▸ fb (sub i hx))
    _ = _:=by rw [lintegral_indicator mb,lintegral_const,Measure.restrict_apply_univ]
end EAC.ResultI.Weighted15
end
