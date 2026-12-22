module
public import WeightedOriginalSpatialBank16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock
variable {S K E:Type}[CommRing S][IsDomain S][Field K][Field E]
structure Display (g:S→+*K)(v:K) where
  num:S
  den:S
  den_ne:den≠0
  eq:g num=v*g den
namespace Display
variable {g:S→+*K}{v w:K}
def read (p:Display g v)(σ:S→+*E):E:=σ p.num/σ p.den
def good (p:Display g v)(σ:S→+*E):Prop:=σ p.den≠0
theorem same (inj:Function.Injective g)(P Q:Display g v)(σ:S→+*E)(bp:P.good σ)(bq:Q.good σ):
    P.read σ=Q.read σ:=by
  have eq:P.num*Q.den=Q.num*P.den:=by apply inj;rw [map_mul,map_mul,P.eq,Q.eq];ring
  exact (div_eq_div_iff bp bq).mpr (by simpa only [map_mul] using congrArg σ eq)
def reg (g:S→+*K)(s:S):Display g (g s):=⟨s,1,one_ne_zero,by simp⟩
def add (p:Display g v)(q:Display g w):Display g (v+w):=⟨p.num*q.den+q.num*p.den,p.den*q.den,mul_ne_zero p.den_ne q.den_ne,
  by rw [map_add,map_mul,map_mul,map_mul,p.eq,q.eq];ring⟩
def mul (p:Display g v)(q:Display g w):Display g (v*w):=⟨p.num*q.num,p.den*q.den,mul_ne_zero p.den_ne q.den_ne,
  by rw [map_mul,map_mul,p.eq,q.eq];ring⟩
def neg (p:Display g v):Display g (-v):=⟨-p.num,p.den,p.den_ne,by rw [map_neg,p.eq,neg_mul]⟩
def inv (inj:Function.Injective g)(p:Display g v)(vz:v≠0):Display g v⁻¹:=by
  have nz:g p.den≠0:=fun h=>p.den_ne (inj (h.trans (map_zero g).symm))
  have nn:g p.num≠0:=p.eq ▸ mul_ne_zero vz nz
  exact ⟨p.den,p.num,fun h=>nn (h ▸ map_zero g),by rw [p.eq,inv_mul_cancel_left₀ vz]⟩
theorem read_add (p:Display g v)(q:Display g w)(σ:S→+*E)(bp:p.good σ)(bq:q.good σ):(p.add q).read σ=p.read σ+q.read σ:=by
  unfold good at bp bq
  simp only [add,read,map_add,map_mul];field_simp
theorem read_mul (p:Display g v)(q:Display g w)(σ:S→+*E):(p.mul q).read σ=p.read σ*q.read σ:=by
  simp only [mul,read,map_mul];ring
theorem read_neg (p:Display g v)(σ:S→+*E):(p.neg).read σ= -p.read σ:=by simp [neg,read,neg_div]
theorem read_inv (inj:Function.Injective g)(p:Display g v)(vz:v≠0)(σ:S→+*E):(p.inv inj vz).read σ=(p.read σ)⁻¹:=by simp [inv,read]
end Display

variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R] (B:DifferentialLeaf R)
def embedOld:R→ₐ[ℂ]B.L:=B.coeff.toAlgHom.comp (IsScalarTower.toAlgHom ℂ R (Kf R))
theorem embedOld_inj:Function.Injective (embedOld B):=B.coeff.injective.comp (IsFractionRing.injective R _)
def embedTime:R[X]→+*T B.L:=(algebraMap B.L[X] _).comp (Polynomial.mapRingHom (embedOld B).toRingHom)
theorem embedTime_inj:Function.Injective (embedTime B):=inc_inj.comp (Polynomial.map_injective _ (embedOld_inj B))

theorem old_display (v:B.L):Nonempty (Display (embedOld B).toRingHom v):=by
  obtain ⟨p,q,qn,eq⟩:=IsFractionRing.div_surjective R (B.coeff.symm v)
  have ne:=mem_nonZeroDivisors_iff_ne_zero.mp qn
  have ev:=congrArg B.coeff eq
  have gv:embedOld B p /embedOld B q = v:=by simpa [embedOld] using ev
  exact ⟨p,q,ne,(div_eq_iff (by simpa using (embedOld_inj B).ne ne)).mp gv⟩

end EAC.ResultI.Weighted15.Leaf16.Spread
end
