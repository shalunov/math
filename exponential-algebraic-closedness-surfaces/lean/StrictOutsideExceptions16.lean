module
public import StrictComponentWedge16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n s:ℕ} {J:Type} [Fintype J]
theorem small_separator {W E:Set (Point n)} (cl:ClosedG W) (fix:∀p∈W,p.1=0) (ec:ClosedG E)
    (lo:AtLeast W Prod.snd s) (up:¬AtLeast E Prod.snd s):
    ∃f:Vec n→ℂ,Poly f ∧(∃p∈W,f p.2≠0) ∧ ∀y,(0,y)∈E→f y=0:=by
  classical
  have miss:¬W⊆E:=by
    intro sub;apply up;obtain ⟨u,du⟩:=lo
    exact ⟨u,fun g pg van=>du g pg (fun z hz=>van z (sub hz))⟩
  obtain ⟨p,pw,pe⟩:=not_subset.mp miss
  have nz:=mt (ec.2 p (cl.1 _ pw)) pe
  push Not at nz;obtain ⟨h,ph,hz,hn⟩:=nz
  let f:Vec n→ℂ:=fun y=>h (Sum.elim (0:Vec n) y)
  have pf:Poly f:=ph.comp _ (fun j=>by cases j with | inl i=>exact .c 0 | inr i=>exact .x i)
  refine ⟨f,pf,⟨p,pw,?_⟩,fun y hy=>hz _ hy⟩
  simpa only [f,coords,fix p pw] using hn

/-- A full projected tropical patch in a possibly reducible fixed-additive
locus of dimension at most s supplies an ACTUAL holomorphic toric graph
with nonzero logarithmic wedge, disjoint from ALL lower-dimensional
algebraic exceptional loci. No equidimensionality or chosen components. -/
theorem outside_exceptions (W:Set (Point n)) (cl:ClosedG W) (fix:∀p∈W,p.1=0)
    (upper:¬AtLeast W Prod.snd (s+1))
    (E:J→Set (Point n)) (closed:∀j,ClosedG (E j)) (small:∀j,¬AtLeast (E j) Prod.snd s)
    (N:Matrix (Fin s) (Fin n) ℝ) (U:Set (Space s)) (op:IsOpen U) (ne:U.Nonempty)
    (sp:U⊆N.mulVec '' Trop W):
    ∃A:Set (Point n),A⊆W ∧Model A s ∧∃g:Vec s→Vec n,∃t:Vec s,AnalyticAt ℂ g t ∧Torus (g t) ∧
      (∀ᶠ z in 𝓝 t,(0,g z)∈A ∧∀j,(0,g z)∉E j) ∧
      invariantForm (N.map (algebraMap ℝ ℂ)) (fun j z=>g z j) t axis≠0:=by
  classical
  obtain ⟨C,cp,cover⟩:=finite_closed_components W cl
  let I:Type:={A:Set (Point n)//A∈C}
  have sub (i:I):i.val⊆W:=fun p hp=>cover ▸ mem_iUnion₂.mpr ⟨_,i.2,hp⟩
  have fx(i:I)(p)(hp:p∈i.val):p.1=0:=fix _ (sub i hp)
  have upper'(i:I):¬AtLeast i.val Prod.snd (s+1):=by
    rintro ⟨a,da⟩;apply upper;exact ⟨a,fun h ph van=>da h ph (fun z hz=>van z (sub i hz))⟩
  choose d cap model using fun i:I=>intrinsic_model (cp _ i.2).1 (cp _ i.2).2 ⟨0,fx i⟩ (upper' i)
  have mk(i:I)(j:J):∃f:Vec n→ℂ,Poly f ∧(∃p∈i.val,f p.2≠0) ∧ (d i=s→∀y,(0,y)∈E j→f y=0):=by
    by_cases eq:d i=s
    · obtain ⟨f,hf,fn,hz⟩:=small_separator (model i).closed (fx i) (closed j) (eq ▸ (model i).codim.1) (small j)
      exact ⟨f,hf,fn,fun _=>hz⟩
    · obtain ⟨p,mem⟩:=(model i).irred.1
      exact ⟨fun _=>1,Poly.c _,⟨p,mem,one_ne_zero⟩,fun e=>(eq e).elim⟩
  choose f poly live away using mk
  have sp':U⊆⋃i:I,N.mulVec '' Trop i.val:=by
    intro y hy
    obtain ⟨z,tz,ey⟩:=sp hy
    rw [cover,trop_finite_union C (fun A=>A) (fun A mem=>(cp _ mem).1.1)] at tz
    obtain ⟨A,ha,zA⟩:=mem_iUnion₂.mp tz
    exact mem_iUnion.mpr ⟨⟨A,ha⟩,z,zA,ey⟩
  obtain ⟨i,eq,g,t,an,tor,mh,det⟩:=finite_chart_wedge (fun i:I=>i.val) d model cap N U op ne sp' f poly live
  refine ⟨i.val,sub i,eq ▸ model i,g,t,an,tor,?_,det⟩
  filter_upwards [mh] with z hz
  obtain ⟨p,pA,ep⟩:=hz.1
  exact ⟨(show p=(0,g z) from Prod.ext (fx i p pA) ep) ▸ pA,fun j e=>hz.2 j (away i j eq _ e)⟩
end EAC.ResultI.Phase15
end
