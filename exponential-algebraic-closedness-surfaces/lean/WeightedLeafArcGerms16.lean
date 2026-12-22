module
public import WeightedLeafHolArc16
public import StrictArcFields15
@[expose] public section
noncomputable section
open Set Filter Topology Algebra
namespace EAC.ResultI.Weighted15.Leaf16
open StrictCone
variable {S:Type}[CommRing S][Algebra ℂ S]
def arcHom (η:ℂ→(S→ₐ[ℂ]ℂ))(hol:∀a:S,AnalyticAt ℂ (fun t=>η t a) 0):S→ₐ[ℂ]Mero.M where
  toFun a:=Mero.germ _ (hol a).meromorphicAt
  map_one':=Subtype.ext (Mero.eq_germ.mpr (.of_forall (fun t=>(η t).map_one)))
  map_zero':=Subtype.ext (Mero.eq_germ.mpr (.of_forall (fun t=>(η t).map_zero)))
  map_add' a b:=Subtype.ext (Mero.eq_germ.mpr (.of_forall (fun t=>(η t).map_add a b)))
  map_mul' a b:=Subtype.ext (Mero.eq_germ.mpr (.of_forall (fun t=>(η t).map_mul a b)))
  commutes' c:=Subtype.ext (Mero.eq_germ.mpr (.of_forall (fun t=>(η t).commutes c)))
theorem arc_center (η:ℂ→(S→ₐ[ℂ]ℂ))(hol:∀a:S,AnalyticAt ℂ (fun t=>η t a) 0)
    {a:S}{c:ℂ}(e:arcHom η hol a=algebraMap ℂ Mero.M c):η 0 a=c:=by
  have eq:(fun t=>η t a)=ᶠ[𝓝[≠] (0:ℂ)] fun _=>c:=Mero.eq_germ.mp (congrArg Subtype.val e)
  exact (((hol a).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp eq).self_of_nhds
theorem arc_moves (η:ℂ→(S→ₐ[ℂ]ℂ))(hol:∀a:S,AnalyticAt ℂ (fun t=>η t a) 0)
    (c:S)(mv:deriv (fun t=>η t c) 0≠0):Mero.D (arcHom η hol c)≠0:=by
  intro zero
  have e:=Mero.constant_of_deriv_germ (hol c) zero
  exact mv (e.deriv_eq.trans (deriv_const _ _))
theorem arc_log (η:ℂ→(S→ₐ[ℂ]ℂ))(hol:∀a:S,AnalyticAt ℂ (fun t=>η t a) 0)(x y:S)
    (e:∀ᶠ t in 𝓝 (0:ℂ),η t y*Complex.exp (-(η t x))=η 0 y*Complex.exp (-(η 0 x))):
    Mero.D (arcHom η hol y)=arcHom η hol y*Mero.D (arcHom η hol x):=by
  apply Subtype.ext;apply Mero.eq_germ.mpr
  have ee:(fun t=>η t y*Complex.exp (-(η t x)))=ᶠ[𝓝 (0:ℂ)] (fun _=>η 0 y*Complex.exp (-(η 0 x))):=e
  have ed:=ee.deriv
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [ed,(hol x).eventually_analyticAt,(hol y).eventually_analyticAt] with t eq ax ay
  change deriv (fun t=>η t y) t=η t y*deriv (fun t=>η t x) t
  have d:=ay.differentiableAt.hasDerivAt.mul ax.differentiableAt.hasDerivAt.neg.cexp
  have de:deriv (fun t=>η t y*Complex.exp (-(η t x))) t=_:=d.deriv
  rw [de,deriv_const] at eq
  have prod:(deriv (fun t=>η t y) t-η t y*deriv (fun t=>η t x) t)*Complex.exp (-(η t x))=0:=by
    change deriv (fun t=>η t y) t*Complex.exp (-(η t x))+η t y*(Complex.exp (-(η t x))*(-deriv (fun t=>η t x) t))=0 at eq
    linear_combination eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (Complex.exp_ne_zero _))
end EAC.ResultI.Weighted15.Leaf16
end
