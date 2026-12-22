module
public import ECCountOriginalThickening16
public import ECCountPhysicalBoxReadout16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone.OrdLift16.OrdinaryPath
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14 Phase15
open EAC.ResultI.StrictCone.Freeze15 EAC.ResultI.StrictCone.Freeze15.Rows
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}(T:OrdinaryPath C Γ)
variable {τ:Vec 3→CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ}
def graphValue (t:ℝ)(x:Vec n):Vec (n-B.h):=T.diagonal t*expo (addMap F.S x)
theorem residual_value (t:ℝ)(p:Point n):rowR F (T.diagonal t) p=observed F (T.diagonal t) p-T.graphValue t p.1:=mul_sub ..
set_option backward.isDefEq.respectTransparency false in
theorem compact_slice_at (cv:ClosedG V)(iv:Irred V)(R:ℕ→ℝ)(j:ℕ)(Q:Set (Vec 2))(Y:Set (Vec (n-B.h)))
    (qc:IsCompact Q)(yc:IsCompact Y)(yt:∀y∈Y,Torus y)(δ ε:ℝ)(z₀:Vec 2)(zq:z₀∈Q)
    (chart:∀z∈Q,AnalyticAt ℂ (T.sourceX R j) z ∧T.sourceX R j z∈addClosure V ∧T.sourceRead R j (T.sourceX R j z)=z ∧
      ∀ᶠx in 𝓝 (T.sourceX R j z),x∈addClosure V→T.sourceX R j (T.sourceRead R j x)=x)
    (slot:∀z∈Q,baseSlot _ (τ (T.perturb R j z))=Fin.append (T.sourceX R j z) (hVal (B:=B) (T.sourceX R j z)))
    {f:(Coord n→ℂ)→ℂ}
    (clean:∀p∈V,∀z∈Q,p.1=T.sourceX R j z→monMap B.L p.2=hVal (B:=B) p.1→ observed F (T.diagonal (R j)) p∈Y→f (coords p)≠0)
    (gap:∀z∈Q,∀y∈Y,y∈T.shiftedFiber (τ:=τ) (residualTotal V B.L F.S) R j z→
      ‖y-T.graphValue (R j) (T.sourceX R j z)‖≤δ→z∈interior Q ∧ y∈interior Y)
    (near:∃y∈T.shiftedFiber (τ:=τ) (residualTotal V B.L F.S) R j z₀,y∈Y∧‖y-T.graphValue (R j) (T.sourceX R j z₀)‖<ε):
    ∃K:Set (Point n),IsCompact K∧K⊆fixedSlice (B:=B) ∧(∀p∈K,f (coords p)≠0)∧
      (∀p∈K,‖rowR F (T.diagonal (R j)) p‖≤δ→K∈𝓝[fixedSlice (B:=B)] p)∧∃p∈K,‖rowR F (T.diagonal (R j)) p‖<ε:=by
  let c:=T.diagonal (R j)
  let g:=T.sourceX R j
  let read:=T.sourceRead R j
  have ct:Torus c:=T.diagonal_live _
  let K:=originalBox F c g read Q Y
  refine ⟨K,originalBox_compact F cv iv c ct g read Q Y qc yc yt
    (fun z h=>(chart z h).1.continuousAt.continuousWithinAt) (fun z h=>(chart z h).2.2.1),fun _ h=>h.1,?_,?_,?_⟩
  · rintro p ⟨⟨pv,h⟩,rq,oy,gx⟩;exact clean p pv _ rq gx.symm h oy
  · rintro p ⟨ps,rq,oy,gx⟩ low
    have rv:=point_to_param F cv c ct ps.1 ps.2
    have raw:rawSlot (B:=B) c (g (read p.1)) (observed F c p)∈residualTotal V B.L F.S:=by
      rw [gx,rv.1];exact fun _ _ van=>van _ ⟨p,ps.1,rfl⟩
    have hit:=(T.actual_fiber_equation _ R j _ (slot _ rq) _).mpr raw
    have l:‖observed F c p-T.graphValue (R j) (g (read p.1))‖≤δ:=by rw [gx,←T.residual_value];exact low
    obtain ⟨iz,iy⟩:=gap _ rq _ oy hit l
    apply originalBox_relative F cv c g read (T.sourceRead_cont R j) Q Y ps iz iy
    exact gx ▸ (chart _ rq).2.2.2
  · obtain ⟨y,hit,ym,low⟩:=near
    have raw:=(T.actual_fiber_equation _ R j _ (slot _ zq) y).mp hit
    let p:=scaledBack F c (g z₀) y
    obtain ⟨pv,ph,oy⟩:=scaled_true F cv c ct _ y (yt _ ym) raw
    have root:read p.1=z₀:=(chart _ zq).2.2.1
    refine ⟨p,⟨⟨pv,ph⟩,root ▸ zq,?_,by rw [root];rfl⟩,?_⟩
    · change observed F c (scaledBack F c (g z₀) y)∈Y;rw [oy];exact ym
    · rw [T.residual_value];change ‖observed F c (scaledBack F c (g z₀) y)-T.graphValue (R j) (g z₀)‖<ε;rw [oy];exact low
end EAC.ResultI.StrictCone.OrdLift16.OrdinaryPath
end

