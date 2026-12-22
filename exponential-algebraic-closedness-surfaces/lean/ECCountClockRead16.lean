module
public import ECCountClockFactors16
public import WeightedResidualGerms16
@[expose] public section
noncomputable section
open Set Polynomial Algebra AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock Leaf16.Spread
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{k m:ℕ}{x y:Fin k→R}
def integralClock (B:DifferentialLeaf R):AddMonoidAlgebra R (Row m)→+*LaurentRing (T B.L) m:=
  mapRingHom _ ((emb B.L).comp (embedOld B).toRingHom)
theorem integral_support (B:DifferentialLeaf R)(f:AddMonoidAlgebra R (Row m)):
    (integralClock B f).coeff.support=f.coeff.support:=by
  ext i;simp only [Finsupp.mem_support_iff,integralClock,coeff_mapRingHom,RingHom.comp_apply]
  apply not_congr
  rw [map_eq_zero_iff _ (emb B.L).injective]
  exact map_eq_zero_iff (embedOld B).toRingHom (embedOld_inj B)
theorem scalar_integral (B:DifferentialLeaf R)(p:OldArc x y)(s:ℂ)(a:R){v:T B.L}(hv:v=emb B.L (embedOld B a))
    (active:p.poly (displayTime B v).den s≠0):p.scalar (displayTime B v) s=p.η s a:=by
  let d:=displayTime B v
  have eq:embedTime B (C a)=v:=by rw [hv];change inc ((C a).map (embedOld B).toRingHom)=_;rw [Polynomial.map_C];rfl
  have same:d.num=C a*d.den:=by apply embedTime_inj B;rw [map_mul,eq,d.eq]
  let ψ:=Polynomial.eval₂RingHom (p.η s).toRingHom p.clock
  change ψ d.num / ψ d.den=_
  have nz:ψ d.den≠0:=active
  rw [same,map_mul,mul_div_cancel_right₀ _ nz]
  exact Polynomial.eval₂_C ..
theorem integral_read (B:DifferentialLeaf R)(z:Fin m→R)(f:AddMonoidAlgebra R (Row m)):
    ∃d:R[X],d≠0 ∧∀(p:OldArc x y)(s:ℂ),p.poly d s≠0→
    OldArc.valF B z (integralClock B f) p s=
    ∑a∈f.coeff.support,p.η s (f.coeff a)*chi a (expo (fun j=>p.η s (z j))):=by
  let Z:=integralClock B f
  let den(a:Row m):R[X]:=(displayTime B (Z.coeff a)).den
  let d:=∏a∈f.coeff.support,den a
  refine ⟨d,Finset.prod_ne_zero_iff.mpr (fun i hi=>(displayTime B _).den_ne),?_⟩
  intro p s live
  let ψ:=Polynomial.eval₂RingHom (p.η s).toRingHom p.clock
  have hd:ψ d≠0:=live
  dsimp only [d] at hd
  rw [map_prod] at hd
  unfold OldArc.valF;rw [integral_support]
  apply Finset.sum_congr rfl;intro a ha
  rw [scalar_integral B p s (f.coeff a) (v:=((integralClock B) f).coeff a) rfl (Finset.prod_ne_zero_iff.mp hd _ ha),chi_expo]
  congr 2
  unfold weightArg lin
  simp only [map_sum,zsmul_eq_mul,map_mul,map_intCast]
end EAC.ResultI.Weighted15.Block16
end
