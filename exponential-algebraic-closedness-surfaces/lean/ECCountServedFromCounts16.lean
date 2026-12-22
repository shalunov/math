module
public import ECCountWeightedPacking16
@[expose] public section
noncomputable section
open Set Algebra Matrix AddMonoidAlgebra MvPolynomial MeasureTheory Filter
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type}[Field K][Algebra ℂ K]{n k m r:ℕ}{V W:Set (Point n)}{R:Point n→Prop}{X:Set (Vec n)}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
/-- The remaining analytic specification: true two-equation roots, exact
divisor orders on common slices, incidence restrictions, and a strict mass
gap. No original graph inclusion or successful graph point is a premise. -/
def CountEvidence {n:ℕ}(V:Set (Point n))(P Q:Point n→Prop)(h:(Coord n→ℂ)→ℂ):Prop:=
  ∃(I:Type)(ms:MeasurableSpace I)(μ:@Measure I ms)(mass residual:I→ℕ)(N B:ℕ),
  (∀ᵐ a ∂μ,∃s t:ℕ,∃x:Fin s→Vec n,∃m:Fin s→ℕ,∃d:Fin t→ℕ,∃charge:Fin s→Fin t→Bool,
    ∃δ:ℝ,0≤δ ∧mass a=∑j,m j ∧residual a=∑i,d i ∧(∀j,x j∈addClosure V ∧P (graph (x j)) ∧Q (graph (x j))) ∧
    (∀j,‖h (coords (graph (x j)))‖≤δ→N≤∑i,if charge j i then d i else 0) ∧
    ∀i,(∑j,if charge j i then m j else 0)≤B) ∧
    (B:ℝ≥0∞)*(∫⁻z,(residual z:ℝ≥0∞) ∂μ)<(N:ℝ≥0∞)*(∫⁻z,(mass z:ℝ≥0∞) ∂μ)
theorem original_count_caller (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (U H:Rows n n)(rt:U*H=1)(lt:H*U=1)(η:(Fin k⊕Fin m)≃Fin n)(kp:0<k)(kn:k<n)(b:Fin r↪Fin k)
    (fd:DefRows W X (selectRows (b.trans (leftPick η))*U))(minim:∀i,i<r→∀C:Rows i n,¬DefRows W X C)
    {f:(Coord n→ℂ)→ℂ}(hp:Principal V R f):
    let s:=leftPick η;let g:=rightPick η;let A:=selectRows s*U;let C:=selectRows g*U
    ∃F:LaurentRing (slowField q (noneRows n)) r,Prime F ∧FullQ (supportDirections F) ∧
    ∃G:LaurentRing (slowField q A) m,Prime G ∧FullQ (supportDirections G) ∧
    ∃P:PhysicalGenerator hq sf.1.1 (noneRows n) A (inflate b F),∃Q:PhysicalGenerator hq sf.1.1 A C G,
    ∃h:(Coord n→ℂ)→ℂ,Poly h ∧(∃v∈V,h (coords v)≠0) ∧(CountEvidence V P.vanishes Q.vanishes h→Served V R):=by
  intro s g A C
  obtain ⟨F,pf,fs,G,pg,gs,P,Q,h,ph,nh,_,read⟩:=original_certificate hq sf st M U H rt lt η kp kn b fd minim hp
  refine ⟨F,pf,fs,G,pg,gs,P,Q,h,ph,nh,?_⟩
  rintro ⟨I,ms,μ,mass,resid,N,B,bank,gap⟩
  exact packing_serves μ mass resid N B h P.vanishes Q.vanishes read bank gap
end EAC.ResultI.Weighted15.Block16
end
