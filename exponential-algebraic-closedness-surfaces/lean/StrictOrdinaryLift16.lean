module
public import StrictOrdinaryPhysical16
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 StrictInitial Toric16.FiniteAtlas
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}

theorem meets_imaginary {A:Rows 2 n} {O:Set (Vec 2)} {s:Vec 2→Vec n}
    (pr:ClosedPrime X) (br:BranchOver X A O s) (P:BP n) (pn:∃x∈X,eval x P≠0)
    (v:Fin 2→ℝ) (op:imagCenter v∈O):
    ∃ᶠw in 𝓝 v,eval (s (imagCenter w)) P≠0:=by
  let b:=imagCenter v
  let p:=s b
  letI :(coordIdeal X).IsPrime:=coordPrime X pr
  let q:=Ideal.Quotient.mk (coordIdeal X) P
  have nz:q≠0:=by intro z;obtain ⟨x,xm,ne⟩:=pn;exact ne (Ideal.Quotient.eq_zero_iff_mem.mp z x xm)
  have h:=br b op
  obtain ⟨ω,live,lim⟩:=affine_dense (atPoint X p h.2.1) q nz
  let μ:Filter ℕ:=Ultrafilter.of (atTop:Filter ℕ)
  let x (k:ℕ) (i:Fin n):=ω k (variableAt X i)
  have xc:Tendsto x μ (𝓝 p):=tendsto_pi_nhds.mpr fun j=>atPoint_var X p h.2.1 j ▸ lim (variableAt X j)
  have xx:Tendsto x μ (𝓝[X] p):=tendsto_nhdsWithin_iff.mpr ⟨xc,.of_forall fun j=>coord_place_actual _ pr _⟩
  have proj:Tendsto (fun k=>addMap A (x k)) μ (𝓝 b):=by
    rw [←h.2.2.1];have ct:Continuous (addMap A):=by
      convert (integralRows A).toContinuousLinearMap.continuous using 1;exact funext (fun x=>(integralRows_apply A x).symm)
    exact ct.continuousAt.tendsto.comp xc
  intro van
  have zero:=imaginary_germ v (f:=fun u=>eval (s u) P) ((polynomial_analytic P _).comp h.1)
    (by filter_upwards [van] with w no;exact not_not.mp no)
  have miss:∀ᶠj in μ,False:=by
    filter_upwards [proj.eventually zero,xx.eventually h.2.2.2] with k r eq
    apply live k;change ω k (Ideal.Quotient.mk _ P)=0
    rw [eval_place];change eval (x k) P=0;simpa only [eq] using r
  exact miss.exists.elim fun _ contra=>contra

/-- The actual fixed-parameter meromorphic patch delivered by the ordinary
contact theorem. Radius shrinking preserves its original real imaginary
contact box, and full-block surjectivity/dominance holds for that same patch. -/
structure OrdinaryLift (V W:Set (Point n)) (X:Set (Vec n)) where
  A:Rows 2 n
  rank:Indep A
  dom:Dominant X (addMap A)
  v:Fin 2→ℝ
  m:ℕ
  pos:0<m
  S:Vec 3→Vec n
  hol:AnalyticAt ℂ S (center v)
  coord:∀ᶠu in 𝓝 (center v),addMap A (S u)=Fin.tail u
  actual:∀ᶠu in 𝓝 (center v),u 0≠0→(u 0^m)⁻¹ • S u∈addClosure V
  face:∀ᶠb in 𝓝 (imagCenter v),S (boundaryInclusion 2 b)∈X
  contact:∀ᶠw in 𝓝 v,realVector (S (center w))∈closure (RegularFlat W A)

def OrdinaryLift.physical (L:OrdinaryLift V W X) (u:Vec 3):Vec n:=(u 0^L.m)⁻¹ • L.S u

theorem ordinary_lift (surf:Surface V) (ic:InitialComponent V X) (sheet:OrdinarySheet W X):
    Nonempty (OrdinaryLift V W X):=by
  obtain ⟨A,rank,dom,O,op,s,br,B,Bn,Bo,con⟩:=sheet
  obtain ⟨P,pn,m,mp,valid⟩:=physical_bank surf ic A dom
  obtain ⟨v0,vB⟩:=Bn
  obtain ⟨v,live,vin⟩:=((meets_imaginary ic.2.1 br P pn v0 (con v0 vB).1).and_eventually (Bo.mem_nhds vB)).exists
  let b:=imagCenter v
  let hb:=br b (con v vin).1
  obtain ⟨S,an,sx,good⟩:=valid _ hb.2.1 live
  rw [hb.2.2.1] at an sx good
  let head:=boundaryInclusion 2
  have fc:Tendsto head (𝓝 b) (𝓝 (center v)):=head.continuous.continuousAt
  have central:∀ᶠ z in 𝓝 b,S (head z)∈X ∧ addMap A (S (head z))=z:=by
    filter_upwards [fc.eventually good] with z ok
    exact ⟨ok.2.1 (boundaryInclusion_head z),ok.1.trans (funext (boundaryInclusion_tail z))⟩
  have top:Tendsto (S∘head) (𝓝 b) (𝓝[X] (s b)):=tendsto_nhdsWithin_iff.mpr
    ⟨sx ▸ an.continuousAt.tendsto.comp fc,central.mono fun _ h=>h.1⟩
  have branch:∀ᶠ z in 𝓝 b,s z=S (head z):=by
    filter_upwards [central,top.eventually hb.2.2.2] with z ok eg
    simpa only [Function.comp_apply,ok.2] using eg
  have icont:Tendsto (imagCenter (d:=2)) (𝓝 v) (𝓝 b):=(continuous_pi fun i=>by unfold imagCenter imagScalar;fun_prop).continuousAt
  refine ⟨⟨A,rank,dom,v,m,mp,S,an,good.mono (fun _ h=>h.1),good.mono (fun _ h=>h.2.2),central.mono (fun _ h=>h.1),?_⟩⟩
  filter_upwards [Bo.mem_nhds vin,icont.eventually branch] with u ub eu
  change realVector (S (head (imagCenter u)))∈_;rw [←eu];exact (con u ub).2

theorem OrdinaryLift.chow_base {R} (L:OrdinaryLift V W X) (surf:Surface V) (model:FiberModel V R W)
    (B:Rows.FullBlock L.physical (center L.v)):
    actualBase V B.L=productBase (addClosure V) B.h:=by
  have active:(RegularFlat W L.A).Nonempty:=by
    by_contra no
    have bad:=L.contact.self_of_nhds
    rw [Set.not_nonempty_iff_eq_empty.mp no,closure_empty] at bad;exact bad
  apply exact_product_of_ordinary surf model L.A active L.physical L.S (imagCenter L.v) L.m L.pos L.hol _ _ B
  · exact .of_forall fun z nz=>by simp [OrdinaryLift.physical,smul_smul,pow_ne_zero _ nz]
  · filter_upwards [((boundaryInclusion 2).continuous.continuousAt.tendsto (x:=imagCenter L.v)).eventually L.coord] with b h
    exact h.trans (funext (boundaryInclusion_tail b))

end EAC.ResultI.StrictCone.OrdLift16
end
