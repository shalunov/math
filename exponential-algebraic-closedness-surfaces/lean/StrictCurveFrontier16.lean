module
public import StrictRegularLevel16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n:ℕ} {W:Set (Point n)}
theorem curve_level_boundary (fib:Model W 1) (N:Space n) (live:∃w∈Trop W,pairing N w≠0)
    (Q:MvPolynomial (Coord n) ℂ) (good:∃q∈W,eval (coords q) Q≠0) (r:ℝ):
    ∃q∈W,eval (coords q) Q≠0∧amoebaPlane N q=r ∧ ∃p:ℕ→Point n,Tendsto p atTop (𝓝 q)
       ∧∀j,p j∈W∧eval (coords (p j)) Q≠0∧r<amoebaPlane N (p j):=by
  classical
  let Z:Set (Point n):={p∈W|eval (coords p) Q≠0}
  have dim:Algebra.trdeg ℂ (RegularRing W)=1:=by
    simpa using dimension_of_coordinates fib.closed fib.irred ((coords_fixed fib.fixed).mpr fib.codim.1)
      (fun h=>fib.codim.2 ((coords_fixed fib.fixed).mp h))
  have con:IsConnected Z:=Curve15.affine_curve_open fib.closed fib.irred dim Q good
  letI:PreconnectedSpace Z:=isPreconnected_iff_preconnectedSpace.mp con.2
  let F(z:Z):ℝ:=amoebaPlane N z.val
  have ct:Continuous F:=continuous_iff_continuousAt.mpr fun p=>(amoeba_plane_ct N (fib.closed.1 _ p.2.1)).comp continuous_subtype_val.continuousAt
  let S:Set Z:={p|r<F p}
  have op:IsOpen S:=isOpen_lt continuous_const ct
  have aS:S.Nonempty:=by
    obtain ⟨q,qW,qn,e⟩:=curve_amoeba_surjective fib N live Q good (r+1)
    exact ⟨⟨q,qW,qn⟩,show r<amoebaPlane N q by linarith⟩
  have bS:S≠univ:=by
    obtain ⟨q,qW,qn,e⟩:=curve_amoeba_surjective fib N live Q good (r-1)
    intro un;have h:r<amoebaPlane N q:=show (⟨q,qW,qn⟩:Z)∈S from un ▸ mem_univ _
    linarith
  obtain ⟨q,fr⟩:=nonempty_frontier_iff.mpr ⟨aS,bS⟩
  have cl:q∈closure S:=frontier_subset_closure fr
  have neg:q∉S:=fun h=>(show q∈(∅:Set Z) from op.inter_frontier_eq ▸ (show q∈S∩frontier S from ⟨h,fr⟩))
  have lo:r≤F q:=closure_minimal (fun p hp=>(show r<F p from hp).le) (isClosed_le continuous_const ct) cl
  obtain ⟨p,ps,lim⟩:=mem_closure_iff_seq_limit.mp cl
  exact ⟨q.val,q.2.1,q.2.2,le_antisymm (le_of_not_gt neg) lo,
    fun j=>(p j).val,continuous_subtype_val.continuousAt.tendsto.comp lim,
    fun j=>⟨(p j).2.1,(p j).2.2,ps j⟩⟩
end EAC.ResultI.Phase15
end
