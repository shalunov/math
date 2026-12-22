module
public import StrictFiniteKummer16
public import StrictLocalResolution16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.FiniteAtlas
open Kummer Normal14 StrictCone Newton Cauchy Blow
variable {d:ℕ} {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S]
  [Algebra (BP d) S] [IsScalarTower ℂ (BP d) S] [FaithfulSMul (BP d) S]
  [Module.Finite (BP d) S] [Algebra.FiniteType ℂ S]

/-- On any analytic primitive sheet over a resolving base chart, each integral
coordinate extends jointly at the boundary. Its value agrees with EVERY
genuine place with the same primitive root whenever the original denominator
is nonzero, including on partial source coordinate faces. -/
theorem integral_value (b:Vec d→Vec d) (s:Vec d→ℂ) (ab:AnalyticAt ℂ b 0) (as':AnalyticAt ℂ s 0)
    (w z:S) (c:BP d) (Q:Eqn d) (rel:algebraMap (BP d) S c*z=Q.aeval w)
    (mc:IsMonomial (fun t=>MvPolynomial.eval (b t) c))
    (actual:∀ᶠt in 𝓝 0,∃ω:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval (R:=ℂ) (b t)) ω ∧ ω w=s t):
    ∃G:Vec d→ℂ,AnalyticAt ℂ G 0 ∧ ∀ᶠt in 𝓝 0,∀ω:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval (R:=ℂ) (b t)) ω →
      ω w=s t → MvPolynomial.eval (b t) c≠0 → G t=ω z:=by
  let N (t:Vec d):=height Q (b t,s t)
  let D (t:Vec d):=MvPolynomial.eval (b t) c
  have n:AnalyticAt ℂ N 0:=(analytic_height Q _).comp (ab.prod as')
  have ad:AnalyticAt ℂ D 0:=(polynomial_analytic c _).comp ab
  let φ (t:Vec d):=N t/D t
  have eq (t:Vec d) (ω:S→ₐ[ℂ]ℂ) (o:overPlace (MvPolynomial.aeval (R:=ℂ) (b t)) ω) (e:ω w=s t):
      D t*ω z=N t:=by
    have k:=congrArg ω rel;rw [map_mul,o,height_place o,e] at k;exact k
  let P:=minpoly (BP d) z
  obtain ⟨M,near⟩:=roots_locally_bounded P (minpoly.monic (Algebra.IsIntegral.isIntegral z)) (b 0)
  have nice:∀ᶠt in 𝓝 0,Torus t→AnalyticAt ℂ φ t ∧ ‖φ t‖≤M:=by
    filter_upwards [n.eventually_analyticAt,ad.eventually_analyticAt,mon_nonzero _ mc,actual,ab.continuousAt.tendsto.eventually near] with t nt dt dn use bound tor
    obtain ⟨ω,o,e⟩:=use
    have val:φ t=ω z:=(div_eq_iff (dn tor)).mpr (by rw [mul_comm];exact (eq t ω o e).symm)
    refine ⟨nt.div dt (dn tor),?_⟩
    rw [val];exact bound _ (map_root o z P (minpoly.aeval ..))
  obtain ⟨G,aG,match'⟩:=germ_extends φ M nice
  have realEq:∀ᶠt in 𝓝 0,G t*D t=N t:=by
    apply torus_uniqueness (aG.mul ad) n
    filter_upwards [match',mon_nonzero _ mc] with t e nt tor
    exact (eq_div_iff (nt tor)).mp (e tor)
  refine ⟨G,aG,realEq.mono (fun t g ω o e ne=>?_ )⟩
  apply mul_right_cancel₀ ne
  exact g.trans ((eq t ω o e).symm.trans (mul_comm ..))

end EAC.ResultI.Toric16.FiniteAtlas
end
