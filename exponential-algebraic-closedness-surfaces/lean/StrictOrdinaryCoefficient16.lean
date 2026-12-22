module
public import StrictStandardDensity16
public import StrictOccupiedFlatContact16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Toric16.General16 Ordinary16 Weighted15 Density
variable {d n e:ℕ} {W:Set (Point n)} {L:Layout W d} {X:Set (Vec n)} {π:Vec n→Vec 2}

def Catalogue.coefficient (C:Catalogue L)(i:Occupied C.occ)(Q:Rate n→L[ℝ]ℝ×ℝ)(ε:ℝ)(z:Rate n):ℝ:=
  coeff (realRows L.frame).toContinuousLinearMap Q (patch C.walls i.val.1.val) normal.f (standard n).f
    (C.occ i.val.1 i.val.2) ε z

theorem Catalogue.coefficient_bounds (C:Catalogue L)(i:Occupied C.occ)(Q:Rate n→L[ℝ]ℝ×ℝ)(ε:ℝ)(z:Rate n):
    0≤C.coefficient i Q ε z ∧ C.coefficient i Q ε z ≤ ((C.occ i.val.1 i.val.2:ℝ)*normal.upper)/ε^2:=by
  have h:=Density.bounds (realRows L.frame).toContinuousLinearMap Q (patch_open C.walls i.val.1.val).measurableSet normal.smooth.continuous.measurable (standard n).integrable
    (fun u=>((standard n).bounds u).1) (standard n).unit (m:=(C.occ i.val.1 i.val.2:ℝ)) (ε:=ε) (by positivity) normal.upper_pos.le normal.bounds z
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

theorem Catalogue.coefficient_support (C:Catalogue L)(i:Occupied C.occ)(Q:Rate n→L[ℝ]ℝ×ℝ)(ker:Q.toLinearMap.ker ≤ i.val.2.val.range):
    ∃r:ℝ,0<r ∧ ∀ε:ℝ,0<ε→∀z:Rate n,z∉thickening (r*ε) (C.bank i).carrier→C.coefficient i Q ε z=0:=by
  obtain ⟨r,rp,h⟩:=coeff_support (realRows L.frame).toContinuousLinearMap i.val.2.val Q (patch C.walls i.val.1.val) ker (L.onto _ i.val.2.property)
    zero_le_one zero_le_one normal.support (standard n).support
  refine ⟨r,rp,fun ε ep z hz=>h _ _ ep _ ?_⟩
  rwa [←C.bank_carrier i]

theorem Catalogue.coefficient_interior (C:Catalogue L)(i:Occupied C.occ)(Q:Rate n→L[ℝ]ℝ×ℝ){z₀:Rate n}
    (inPatch:realRows L.frame z₀∈patch C.walls i.val.1.val):
    ∃η h c:ℝ,0<η ∧ 0<h ∧ 0<c ∧ ∀ε,0<ε→ε<η→∀z∈ball z₀ η,‖Q z‖<h*ε→c/ε^2≤C.coefficient i Q ε z:=by
  exact Density.interior (realRows L.frame).toContinuousLinearMap Q (patch_open C.walls i.val.1.val)
    normal.smooth.continuous normal.positive (standard n).integrable (standard n).positive (standard n).smooth.continuous.continuousAt
    (fun u=>((standard n).bounds u).1) (Nat.cast_pos.mpr i.property) normal.upper_pos.le normal.bounds inPatch

/-- No assumed analytic estimate: precisely the scalar coefficient from the
ambient convolution of the occupied graph and its transverse two-window. -/
theorem Catalogue.actual_undisplaced (C:Catalogue L)(M:Model W e)(ih:Fin d)(i:Occupied C.occ)
    (hx:ClosedPrime X)(dim:¬AtLeast X id 3)(conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X)(no:¬OrdinarySheet W X)
    (A:Rows 2 n)(hi:Indep A)(plane:i.val.2.val.range=(realRows A).ker)
    (K:Set (Vec n))(kc:IsCompact K)(kx:K⊆X)(B:TraceBank X π)(T:Vec 2→L[ℂ]Vec 2)
    (Q:Rate n→L[ℝ]ℝ×ℝ)(ker:Q.toLinearMap.ker ≤ i.val.2.val.range):
    Tendsto (fun ε=>B.graphMeasure (fun χ t=>ENNReal.ofReal (C.coefficient i Q ε (realVector (χ t)))*detDensity (T∘addMap A∘χ) t^2) K) (𝓝[>]0) (𝓝 0):=by
  obtain ⟨r,rp,supp⟩:=C.coefficient_support i Q ker
  apply C.undisplaced_mollifier M ih i hx dim conic no A hi plane K kc kx B T ((C.occ i.val.1 i.val.2:ℝ)*normal.upper) r (mul_nonneg (Nat.cast_nonneg _) normal.upper_pos.le) rp (fun ε x=>ENNReal.ofReal (C.coefficient i Q ε (realVector x)))
  · exact Eventually.of_forall (fun ε x _=>ENNReal.ofReal_le_ofReal (C.coefficient_bounds i Q ε _).2)
  · filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε) x _ off
    rw [supp ε ep _ off,ENNReal.ofReal_zero]
end EAC.ResultI.StrictCone.Newton16
end
