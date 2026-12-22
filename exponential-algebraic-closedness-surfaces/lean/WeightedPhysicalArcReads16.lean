module
public import WeightedMovingJetRows16
public import WeightedInverseCut16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
structure OldArc {k:ℕ}(x y:Fin k→R) where
  η:ℂ→(R→ₐ[ℂ]ℂ)
  hol:∀z,AnalyticAt ℂ (fun s=>η s z) 0
  clock:ℂ
  log:∀j,Mero.D (arcHom η hol (y j))=arcHom η hol (y j)*Mero.D (arcHom η hol (x j))

namespace OldArc
variable {k:ℕ}{x y:Fin k→R}(p:OldArc x y)
def poly (h:R[X])(s:ℂ):ℂ:=h.eval₂ (p.η s).toRingHom p.clock
def readM:R[X]→+*Mero.M:=Polynomial.eval₂RingHom (arcHom p.η p.hol).toRingHom (algebraMap ℂ Mero.M p.clock)
def readC:R[X]→+*ℂ:=Polynomial.eval₂RingHom (p.η 0).toRingHom p.clock

theorem poly_hol (h:R[X]):AnalyticAt ℂ (p.poly h) 0:=by
  induction h using Polynomial.induction_on' with
  | add u v hu hv=>
    have e:p.poly (u+v)=p.poly u+p.poly v:=by funext s;exact Polynomial.eval₂_add _ _
    rw [e];exact hu.add hv
  | monomial n c=>
    have eq:p.poly (monomial n c)=fun s=>p.η s c*p.clock^n:=by funext s;exact Polynomial.eval₂_monomial ..
    rw [eq];exact (p.hol c).mul analyticAt_const
theorem poly_read (h:R[X]):(p.readM h).val=Mero.raw (p.poly h):=by
  induction h using Polynomial.induction_on' with
  | add u v hu hv=>
    rw [map_add];change (p.readM u).val+(p.readM v).val=_
    rw [hu,hv];exact Mero.eq_germ.mpr (.of_forall fun s=>(Polynomial.eval₂_add (p.η s).toRingHom p.clock).symm)
  | monomial n c=>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow]
    have c':p.readM (C c)=arcHom p.η p.hol c:=Polynomial.eval₂_C ..
    have x':p.readM X=algebraMap ℂ Mero.M p.clock:=Polynomial.eval₂_X ..
    rw [c',x',←map_pow]
    apply Mero.eq_germ.mpr;apply Filter.Eventually.of_forall;intro s
    change p.η s c*p.clock^n=_
    simp [poly]
theorem nz_germ (h:R[X])(nz:p.readC h≠0):p.readM h≠0:=by
  intro z;have eq:=p.poly_read h;rw [z] at eq
  have ev:p.poly h=ᶠ[𝓝[≠] (0:ℂ)] (fun _=>0):=Mero.eq_germ.mp eq.symm
  exact nz ((((p.poly_hol h).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp ev).self_of_nhds)
def scalar {K:Type}[Field K]{g:R[X]→+*K}{v:K}(q:Display g v)(s:ℂ):ℂ:=p.poly q.num s/p.poly q.den s
theorem scalar_hol {K:Type}[Field K]{g:R[X]→+*K}{v:K}(q:Display g v)(nz:p.readC q.den≠0):
    AnalyticAt ℂ (p.scalar q) 0:=(p.poly_hol _).div (p.poly_hol _) nz
theorem scalar_read {K:Type}[Field K]{g:R[X]→+*K}{v:K}(q:Display g v):
    (q.read p.readM).val=Mero.raw (p.scalar q):=by
  rw [Display.read,div_eq_mul_inv];change (p.readM q.num).val*(p.readM q.den).val⁻¹=_
  rw [p.poly_read,p.poly_read];apply Mero.eq_germ.mpr;exact .of_forall (fun _=>(div_eq_mul_inv ..).symm)
end OldArc
end EAC.ResultI.Weighted15.Leaf16.Spread
end
