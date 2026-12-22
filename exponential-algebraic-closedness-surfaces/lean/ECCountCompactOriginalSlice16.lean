module
public import ECCountOriginalCoordinates16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.OrdLift16 StrictCone.Freeze15 StrictCone.Freeze15.Rows Return14
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}
variable (F:ResidualFrame L B)
def fixedSlice:Set (Point n):={p|p∈V ∧monMap B.L p.2=hVal (B:=B) p.1}
def originalBox (c:Vec (n-B.h))(g:Vec 2→Vec n)(read:Vec n→Vec 2)(Q:Set (Vec 2))(Y:Set (Vec (n-B.h))):Set (Point n):=
  {p|p∈fixedSlice (B:=B) ∧read p.1∈Q ∧observed F c p∈Y ∧g (read p.1)=p.1}
set_option backward.isDefEq.respectTransparency false in
theorem originalBox_compact (cv:ClosedG V)(iv:Irred V)
    (c:Vec (n-B.h))(ct:Torus c)(g:Vec 2→Vec n)(read:Vec n→Vec 2)(Q:Set (Vec 2))(Y:Set (Vec (n-B.h)))
    (qc:IsCompact Q)(yc:IsCompact Y)(yt:∀y∈Y,Torus y)
    (cg:ContinuousOn g Q)(right:∀z∈Q,read (g z)=z):
    IsCompact (originalBox F c g read Q Y):=by
  let P:=Q×ˢY
  let inputs (v:Vec 2×Vec (n-B.h)):Vec n×Vec (n-B.h):=(g v.1,v.2)
  have cp:IsCompact P:=qc.prod yc
  have cin:ContinuousOn inputs P:=(cg.comp continuous_fst.continuousOn (fun _ h=>h.1)).prodMk continuous_snd.continuousOn
  let Z:=residualTotal V B.L F.S
  let r:=fun v:Vec 2×Vec (n-B.h)=>rawSlot (B:=B) c (g v.1) v.2
  let K:=P∩r ⁻¹' Z
  have cr:ContinuousOn r P:=(raw_continuous (B:=B) c).comp_continuousOn cin
  have kc:IsCompact K:=cp.of_isClosed_subset (cr.preimage_isClosed_of_isClosed cp.isClosed (prime_usual_closed (residual_prime cv iv _ _))) inter_subset_left
  let f:=fun v:Vec 2×Vec (n-B.h)=>scaledBack F c (g v.1) v.2
  have cf:ContinuousOn f K:=fun v hv=>(scaledBack_cont F c ct (g v.1) v.2 (yt _ hv.1.2)).comp_continuousWithinAt (f:=inputs) ((cin v hv.1).mono inter_subset_left)
  suffices eq:f '' K=originalBox F c g read Q Y by rw [←eq];exact kc.image_of_continuousOn cf
  ext p;constructor
  · rintro ⟨⟨z,y⟩,⟨⟨zq,yY⟩,hit⟩,rfl⟩
    obtain ⟨pv,ph,py⟩:=scaled_true F cv c ct (g z) y (yt _ yY) hit
    have gx:(f (z,y)).1=g z:=rfl
    have id:=right z zq
    refine ⟨⟨pv,ph⟩,?_,?_,?_⟩
    · change read (g z)∈Q;rw [id];exact zq
    · change observed F c (scaledBack F c (g z) y)∈Y;rw [py];exact yY
    · rw [gx,id]
  · rintro ⟨⟨pv,ph⟩,pq,py,gx⟩
    obtain ⟨raw,bk⟩:=point_to_param F cv c ct pv ph
    refine ⟨(read p.1,observed F c p),⟨⟨pq,py⟩,?_⟩,?_⟩
    · change rawSlot (B:=B) c (g (read p.1)) (observed F c p)∈Z
      rw [gx,raw];exact fun f pf van=>van _ ⟨p,pv,rfl⟩
    · change scaledBack F c (g (read p.1)) (observed F c p)=p;rw [gx,bk]
theorem originalBox_relative (cv:ClosedG V)(c:Vec (n-B.h))(g:Vec 2→Vec n)(read:Vec n→Vec 2)(cr:Continuous read)
    (Q:Set (Vec 2))(Y:Set (Vec (n-B.h))) {p:Point n}(ps:p∈fixedSlice (B:=B))
    (interiorZ:read p.1∈interior Q)(interiorY:observed F c p∈interior Y)
    (full:∀ᶠx in 𝓝 p.1,x∈addClosure V→g (read x)=x):
    originalBox F c g read Q Y∈𝓝[fixedSlice (B:=B)] p:=by
  have e₁:=((cr.comp continuous_fst).continuousAt (x:=p)).tendsto.eventually (mem_interior_iff_mem_nhds.mp interiorZ)
  have e₂:∀ᶠa in 𝓝 p,observed F c a∈Y:=(torus_observed_cont F c (cv.1 _ ps.1)).tendsto.eventually (mem_interior_iff_mem_nhds.mp interiorY)
  have e₃:=continuous_fst.continuousAt.tendsto (x:=p) |>.eventually full
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨_,e₁.and (e₂.and e₃),?_⟩
  rintro q ⟨⟨zq,yq,fg⟩,qs⟩
  exact ⟨qs,zq,yq,fg (fun _ _ van=>van _ qs.1)⟩
end EAC.ResultI.Phase15
end


