module
public import StrictOrdinaryTotal16
public import StrictOrdinaryRamification16
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Weighted15 Normal14 StrictInitial Toric16.FiniteAtlas
variable {n d:ℕ} {V:Set (Point n)} {X:Set (Vec n)}
set_option maxHeartbeats 850000
set_option linter.style.haveILetI false

theorem place_in_hull (Y:Set (Vec n)) (ω:CoordRing Y→ₐ[ℂ]ℂ):
    (fun i=>ω (variableAt Y i))∈hull Y:=by
  intro f pf van
  obtain ⟨p,e⟩:=as_polynomial pf
  have v:p∈coordIdeal Y:=fun a ha=>(e _).symm.trans (van a ha)
  rw [e,←eval_place ω p,Ideal.Quotient.eq_zero_iff_mem.mpr v,map_zero]

theorem physical_at_nonzero (Y:Set (Vec n)) (pr:ClosedPrime Y) (x:Vec (n+1))
    (hx:x∈hull (samples Y)) (nz:x 0≠0): (x 0)⁻¹ • Fin.tail x∈Y:=by
  apply pr.2.1;intro f pf vanish
  obtain ⟨k,g,pg,clear⟩:=clear_scaled (fun _:Fin n=>1) pf
  have q:=hx (g∘Pivot15.unpack) (pg.comp _ (fun i=>Pivot15.unpack_poly i)) (by
    rintro _ ⟨t,nt,y,hy,rfl⟩
    change g (deform t (t • y))=0
    rw [clear t nt];have e:(fun i:Fin n=>(t • y) i/t^1)=y:=by funext i;change t*y i/t^1=y i;rw [pow_one,mul_div_cancel_left₀ _ nt]
    rw [e,vanish y hy,mul_zero])
  change g (deform (x 0) (Fin.tail x))=0 at q
  rw [clear _ nz] at q
  have eq:(fun i:Fin n=>Fin.tail x i/x 0^1)=(x 0)⁻¹ • Fin.tail x:=by ext i;simp [mul_comm,div_eq_mul_inv]
  exact eq ▸ (mul_eq_zero.mp q).resolve_left (pow_ne_zero _ nz)

def rowValue {R:Type} [CommRing R] (A:Rows d n) (z:Fin n→R) (j:Fin d):R:=∑i,(A j i:R)*z i
theorem transport_rows {R S:Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (η:R→ₐ[ℂ]S) (A:Rows d n) (z:Fin n→R) (j:Fin d):
    η (rowValue A z j)=rowValue A (η∘z) j:=by simp [rowValue]
theorem row_indep (X:Set (Vec n)) (A:Rows d n) (dom:Dominant X (addMap A)):
    AlgebraicIndependent ℂ (rowValue A (variableAt X)):=by
  apply algebraicIndependent_iff.mpr;intro P zero
  apply MvPolynomial.funext;intro v;rw [map_zero]
  apply dom _ (poly_eval P) _ v
  intro u hu
  let σ:=atPoint X u hu
  have ζ:(fun j=>σ (rowValue A (variableAt X) j))=addMap A u:=by
    funext j;rw [transport_rows];simp [σ,rowValue,addMap,lin,atPoint_var]
  have eq:=MvPolynomial.comp_aeval_apply (rowValue A (variableAt X)) σ P
  rw [zero,map_zero,ζ,aeval_eq_eval] at eq;exact eq.symm

/-- Each point of one nonempty principal open of the selected ordinary
initial component has an ACTUAL scalar-scaled analytic germ, with the
specified projected coordinates fixed, all nearby central points remaining
on X and all punctured points lying on the original additive variety. -/
theorem physical_bank (surf:Surface V) (ic:InitialComponent V X) (A:Rows 2 n) (dom:Dominant X (addMap A)):
    ∃P:BP n,(∃x∈X,eval x P≠0) ∧ ∃m:ℕ,0<m ∧ ∀x∈X,eval x P≠0→
      let b:=addMap A x
      ∃S:Vec 3→Vec n,AnalyticAt ℂ S (boundaryInclusion 2 b) ∧ S (boundaryInclusion 2 b)=x ∧
      ∀ᶠu in 𝓝 (boundaryInclusion 2 b), addMap A (S u)=Fin.tail u ∧
        (u 0=0→S u∈X) ∧ (u 0≠0→(u 0^m)⁻¹ • S u∈addClosure V):=by
  let Y:=addClosure V
  let T:=samples Y
  let hX:=ic.2.1
  let hY:=Pivot15.additive_prime surf.1.2.1
  letI :(coordIdeal X).IsPrime:=coordPrime X hX
  letI :(coordIdeal T).IsPrime:=total_prime Y hY
  letI : Algebra.FiniteType ℂ (CoordRing T):=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal T)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  let θ:=toFace V X ic.1
  let t:=variableAt T 0
  let Z (i:Fin n):=variableAt T i.succ
  let rows:=rowValue A Z
  have time:θ t=0:=face_vars V X ic.1 0
  have ze (i):θ (Z i)=variableAt X i:=face_vars V X ic.1 i.succ
  have rz:θ∘rows=rowValue A (variableAt X):=by
    funext j;change θ (rowValue A Z j)=_;rw [transport_rows,show θ∘Z=variableAt X from funext ze]
  obtain ⟨q,nq,m,mp,bank⟩:=ramified_bank θ t (by
    obtain ⟨y,hy⟩:=hY.1
    let p:=pack 1 ((1:ℂ) • y)
    have pt:p∈T:=⟨1,one_ne_zero,y,hy,rfl⟩
    intro z;exact one_ne_zero ((atPoint_var T p pt 0).symm.trans ((congrArg (atPoint T p pt) z).trans (map_zero _))))
    time rows (rz ▸ row_indep X A dom) (total_bound Y hY (Pivot15.additive_upper surf.2.2.2))
  obtain ⟨P,ep⟩:=Ideal.Quotient.mk_surjective q
  have Q (x:Vec n) (hx:x∈X):atPoint X x hx q=eval x P:=by
    rw [←ep];change aeval x P=eval x P;rw [aeval_eq_eval]
  refine ⟨P,?_,m,mp,fun x hx xp=>?_⟩
  · by_contra! fail;exact nq (points_separate X q fun x hx=>(Q x hx).trans (fail x hx))
  let σ:=atPoint X x hx
  obtain ⟨s,an,center,valid⟩:=bank σ ((Q x hx).trans_ne xp)
  have co:σ∘θ∘rows=addMap A x:=by rw [rz];funext j;change σ (rowValue A (variableAt X) j)=_;rw [transport_rows];simp [σ,rowValue,addMap,lin,atPoint_var]
  rw [co] at an center valid
  let S (u:Vec 3) (i:Fin n):=s u (Z i)
  refine ⟨S,AnalyticAt.pi fun i=>an (Z i),funext fun i=>(center _).trans ((congrArg σ (ze i)).trans (atPoint_var X x hx i)),?_⟩
  filter_upwards [valid] with u ok
  obtain ⟨ω,all,ot,br,cz⟩:=ok
  have tail:(fun i=>ω (Z i))=S u:=funext (fun i=>all _)
  refine ⟨funext (fun i=>?_),fun zz=>?_,fun nt=>?_⟩
  · have e:=br i;change ω (rowValue A Z i)=_ at e
    rw [transport_rows,show ω∘Z=S u from tail] at e;exact e
  · let η:=θ.liftOfSurjective (face_onto V X ic.1) ω (cz zz)
    have ev (i):η (variableAt X i)=ω (Z i):=by rw [←ze i];exact AlgHom.liftOfSurjective_apply ..
    exact (funext ev).trans tail ▸ coord_place_actual _ hX η
  · let a (j:Fin (n+1)):=ω (variableAt T j)
    have hit:=physical_at_nonzero Y hY a (place_in_hull T ω) (ot.trans_ne (pow_ne_zero _ nt))
    have tv:Fin.tail a=S u:=tail
    have at':a 0=u 0^m:=ot
    simpa only [at',tv] using hit
end EAC.ResultI.StrictCone.OrdLift16
end
