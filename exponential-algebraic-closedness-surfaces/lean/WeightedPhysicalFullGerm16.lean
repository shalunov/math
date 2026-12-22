module
public import StrictFullDivisorMass16
public import WeightedCompleteGerm16
public import WeightedSmoothUnique16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
namespace FullPointNormalization
variable {F:PhysPlane→ℂ}{p:PhysPlane}
theorem br0 (A:FullPointNormalization F p)(i:Fin A.atlas.size):A.branch i 0=p:=by
  change lineFrame p A.dir (parametrization (A.atlas.f i) 0 (A.atlas.e i) 0)=p
  simp [parametrization,zero_pow (A.atlas.epos i).ne',A.atlas.center,lineFrame]
theorem analytic_br (A:FullPointNormalization F p)(i:Fin A.atlas.size):AnalyticOnNhd ℂ (A.branch i) (rootDisc A.atlas.h (A.atlas.e i)):=by
  intro z zm;exact (lineFrame_analytic p A.dir _).comp (A.atlas.analytic_φ i z zm)
theorem branch_reads (A:FullPointNormalization F p)(i:Fin A.atlas.size){z:ℂ}(m:z∈rootDisc A.atlas.h (A.atlas.e i)):F (A.branch i z)=0:=(A.atlas.actual i z m).2
theorem separated (A:FullPointNormalization F p){i j:Fin A.atlas.size}{t u:ℂ}
    (td:t∈rootDisc A.atlas.h (A.atlas.e i) \ {0})(ud:u∈rootDisc A.atlas.h (A.atlas.e j) \ {0})
    (eq:A.branch i t=A.branch j u):i=j∧t=u:=
  A.atlas.distinct i j t u td ud ((framedHomeo p A.dir A.nonzero).injective eq)
theorem complete_germ (A:FullPointNormalization F p)(U:Fin A.atlas.size→Set ℂ)(nb:∀i,U i∈𝓝 0):
    ∀ᶠq in 𝓝 p,F q=0→q=p ∨ ∃i t,t∈rootDisc A.atlas.h (A.atlas.e i) \ {0} ∧t∈U i ∧ A.branch i t=q:=by
  let e:=framedHomeo p A.dir A.nonzero
  have zero:e (0,0)=p:=by change lineFrame p A.dir (0,0)=p;simp [lineFrame]
  have an:AnalyticAt ℂ (F∘e) (0,0):=A.analytic.comp_of_eq (lineFrame_analytic ..) zero
  have est:=A.atlas.complete_germ an A.transverse U nb
  have back:e.symm p=(0,0):=e.symm_apply_eq.mpr zero.symm
  have tends:Tendsto e.symm (𝓝 p) (𝓝 (0,0)):=by rw [←back];exact e.symm.continuous.continuousAt
  filter_upwards [tends.eventually est] with q rd;intro fq
  rcases rd (show (F∘e) (e.symm q)=0 by simp [fq]) with r|⟨i,t,m,um,eq⟩
  · exact Or.inl (by calc q=e (e.symm q):=(e.apply_symm_apply q).symm
                          _=p:=r ▸ zero)
  · exact Or.inr ⟨i,t,m,um,(congrArg e eq).trans (e.apply_symm_apply q)⟩
end FullPointNormalization
end EAC.ResultI.Weighted15.Divisor16
end
