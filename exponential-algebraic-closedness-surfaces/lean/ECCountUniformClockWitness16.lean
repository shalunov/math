module
public import ECCountFixedRingPole16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Metric MeasureTheory Algebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Return14 Phase15 StrictCone Freeze15 Freeze15.Rows
variable {n:ℕ}{V:Set (Point n)}
theorem fixed_clock_witness (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃ O:Set (Vec 3),IsOpen O ∧center v∈O ∧∀(p:Polynomial (CoordRing (addClosure V))),p≠0→
      ∃f:BP 3,f≠0 ∧∃h:Polynomial (CoordRing (addClosure V)),RingPole O (fun z=>clockRead _ h (z 0) (jointPhysical w z)) ∧
       ∀z∈O,z 0≠0→MvPolynomial.eval z f=clockRead _ p (z 0) (jointPhysical w z)*clockRead _ h (z 0) (jointPhysical w z):=by
  classical
  let S:=addClosure V
  choose m u au eu using joint_poles w v vi
  let c(i:Fin n):=‖u i (center v)‖+1
  have near(i:Fin n):∀ᶠz in 𝓝 (center v),(z 0≠0→(z 0)^(m i)*jointPhysical w z i=u i z) ∧ ‖u i z‖<c i:=
    (eu i).and ((au i).continuousAt.norm.eventually (gt_mem_nhds (by dsimp [c];linarith)))
  have all:=Filter.eventually_all.mpr near
  obtain ⟨O,inO,oo,vo⟩:=_root_.mem_nhds_iff.mp (all.and ((joint_complex_onBase (Pivot15.additive_prime sf.1.2.1) w base v vi).and (joint_parameters w v vi)))
  have slot(i:Fin n):RingPole O (fun z=>jointPhysical w z i):=by
    refine ⟨m i,c i,by dsimp [c];positivity,?_⟩
    intro z hz nt ht
    obtain ⟨ev,bd⟩:=(inO hz).1 i
    rw [←norm_pow,←norm_mul,ev nt];exact bd.le
  refine ⟨O,oo,vo,?_⟩;intro p pn
  obtain ⟨f,nf,h,eq⟩:=original_clock_eliminant sf w base p pn
  refine ⟨f,nf,h,RingPole.clock w slot h,?_⟩;intro z hz nt
  obtain ⟨act,inv⟩:=(inO hz).2
  let τ:=pointTime S (jointPhysical w z) (act nt) (z 0)
  have allc(j:Fin n):τ (chartPoly w S j)=w.s (unpack z) j:=seen_chart w S (z 0) nt _ (act nt) j
  have ea:(fun j=>τ (paramPoly w S j))=z:=by
    funext j;cases j using Fin.cases with
    | zero=>exact pointTime_X ..
    | succ l=>simp only [paramPoly,Fin.cons_succ,map_sum,map_mul,AlgHom.commutes,allc];exact inv l
  have et:=congrArg τ eq
  have pe:=MvPolynomial.comp_aeval_apply (f:=paramPoly w S) τ f
  rw [ea,MvPolynomial.aeval_eq_eval] at pe
  rw [pe,map_mul] at et
  simpa only [clockRead_at _ _ _ _ (act nt)] using et
end EAC.ResultI.Weighted15.Block16
end
