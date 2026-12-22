module
public import WeightedPhysicalContractions16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ComplexConjugate CompactlySupported ENNReal ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
theorem posMeasure_congr {μ:Measure (Vec n)} {f g:Vec n→ℝ} (h:f=ᵐ[μ]g):posMeasure μ f=posMeasure μ g:=
  withDensity_congr_ae (h.mono fun _ hx=>congrArg ENNReal.ofReal hx)

theorem bothSigns_congr {μ:Measure (Vec n)} (D:Vec n ≃ₜ Vec n) {f g:Vec n→ℝ} (h:f=ᵐ[μ]g) (q:ℝ):
    BothSigns μ D f q ↔BothSigns μ D g q:=by
  unfold BothSigns;rw [posMeasure_congr h,posMeasure_congr h.neg]

/-- Complex matrix densities need only be locally integrable, as in both
actual weak-limit constructions; a global Borel choice is not assumed. -/
theorem measurable_current_version {μ:Measure (Vec n)} {M:Fin n→Fin n→Vec n→ℂ}
    (li:∀i j,LocallyIntegrable (M i j) μ):
    ∃M':Fin n→Fin n→Vec n→ℂ,(∀i j,Measurable (M' i j)) ∧ (∀i j,LocallyIntegrable (M' i j) μ) ∧
    (∀ᵐx ∂μ,∀i j,M i j x=M' i j x):=by
  let h i j:=(li i j).aestronglyMeasurable
  refine ⟨fun i j=>(h i j).mk _,fun i j=>(h i j).stronglyMeasurable_mk.measurable,fun i j=>(li i j).congr (h i j).ae_eq_mk,?_⟩
  exact ae_all_iff.mpr fun i=>ae_all_iff.mpr fun j=>(h i j).ae_eq_mk

variable {μ:Measure (Vec n)} [IsFiniteMeasure μ] {M:Fin n→Fin n→Vec n→ℂ} {U:Set (Vec n)}
def AffineCurrent.congr (A:AffineCurrent μ M U) {M':Fin n→Fin n→Vec n→ℂ}
    (e:∀ᵐ x ∂μ,∀i j,M i j x=M' i j x):AffineCurrent μ M' U:=by
    refine { A with law := ?_ }
    intro i j g
    have v (f:Vec n→ℂ):(∫x,f x*M' i j x ∂μ)=∫x,f x*M i j x ∂μ:=by
      apply integral_congr_ae;filter_upwards [e] with x hx;rw [hx]
    rw [v,v,A.law]

theorem realContract_congr {M':Fin n→Fin n→Vec n→ℂ} (e:∀ᵐ x ∂μ,∀i j,M i j x=M' i j x) (G:Fin n→Fin n→Vec n→ℂ):
    realContract G M=ᵐ[μ]realContract G M':=by
  filter_upwards [e] with x hx;simp only [realContract,hx]

theorem AffineCurrent.pair_law (A:AffineCurrent μ M U) (li:∀i j,LocallyIntegrable (M i j) μ)
    {f g:Vec n→ℂ} {k l:ℝ} (kp:0<k) (lp:0<l) (sf:AffineEigen (U:=U) A.D f k) (sg:AffineEigen (U:=U) A.D g l):
    BothSigns μ A.D (realContract (pairJet f g) M) (A.H*k*l)⁻¹:=by
  obtain ⟨N,mn,ln,eq⟩:=measurable_current_version li
  apply (bothSigns_congr A.D (realContract_congr eq _) _).mpr
  exact (A.congr eq).pair_transport mn ln kp lp sf sg

theorem AffineCurrent.levi_law (A:AffineCurrent μ M U) (li:∀i j,LocallyIntegrable (M i j) μ)
    {f:Vec n→ℂ} {k:ℝ} (kp:0<k) (sf:AffineEigen (U:=U) A.D f k):
    BothSigns μ A.D (realContract (leviJet f) M) (A.H*k)⁻¹:=by
  obtain ⟨N,mn,ln,eq⟩:=measurable_current_version li
  apply (bothSigns_congr A.D (realContract_congr eq _) _).mpr
  exact (A.congr eq).levi_transport mn ln kp sf
end EAC.ResultI.Weighted15
end
