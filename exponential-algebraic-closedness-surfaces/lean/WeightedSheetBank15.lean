module
public import WeightedJacobianSheets15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15
theorem countable_sheet_multiplicity {I X Y:Type*} (f:X→Y) (s:Set X) (p:I→Set X)
    (sub:∀i,p i⊆s) (sep:Pairwise (Disjoint on p)) (y:Y) :
    (∑'i,((f '' p i).indicator (fun _=>1: Y→ℝ≥0∞)) y)≤((s∩f ⁻¹' {y}).encard:ℝ≥0∞):=by
  classical
  let J:Set I:={i|y∈f '' p i}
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
    _ = ∑'i,J.indicator (fun _=>1:I→ℝ≥0∞) i:=by rfl
    _= (J.encard:ℝ≥0∞):=by rw [←tsum_subtype,ENNReal.tsum_set_one]
    _ ≤ _:=ENat.toENNReal_le.mpr card


theorem sheet_volume_bank {I X Y:Type*} [Countable I] [MeasurableSpace Y]
    (μ:Measure Y) (f:X→Y) (S:Set X) (b:Set Y) (p:I→Set X)
    (sub:∀i,p i⊆S) (sep:Pairwise (Disjoint on p)) (images:∀i,MeasurableSet (f '' p i))
    (target:∀i,MapsTo f (p i) b) (mb:MeasurableSet b)
    (D:ℕ) (fib:∀ᵐ y ∂μ,(S∩f ⁻¹' {y}).encard≤D):
    (∑'i,μ (f '' p i))≤D*μ b:=by
  classical
  let u:I→Y→ℝ≥0∞:=fun i=>(f '' p i).indicator (fun _=>1)
  have one (i): μ (f '' p i)=∫⁻y,u i y ∂μ:=by
    change _=∫⁻y,(f '' p i).indicator (fun _=>1) y ∂μ;simp [lintegral_indicator (images i)]
  simp_rw [one]
  rw [←lintegral_tsum (f:=u) (fun i=>(measurable_const.indicator (images i)).aemeasurable)]
  rw [←show (∫⁻y,b.indicator (fun _=>(D:ℝ≥0∞)) y ∂μ)=D*μ b from
    (by rw [lintegral_indicator mb,lintegral_const,Measure.restrict_apply_univ])]
  apply lintegral_mono_ae
  filter_upwards [fib] with y hy
  by_cases mem:y∈b
  · rw [Set.indicator_of_mem mem]
    exact (countable_sheet_multiplicity f S p sub sep y).trans (ENat.toENNReal_le_natCast.mpr hy)
  · rw [Set.indicator_of_notMem mem];apply le_of_eq
    apply ENNReal.tsum_eq_zero.mpr;intro i
    apply Set.indicator_of_notMem;exact fun ⟨x,hx,e⟩=>mem (e ▸ target i hx)

end EAC.ResultI.Weighted15
end
