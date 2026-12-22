module
public import ProjectiveEndsDiscriminant15
public import StrictRootBank14
@[expose] public section
noncomputable section
open Set Polynomial Filter Topology
open scoped Classical
namespace EAC.ResultI.Pivot15.Ends
open StrictCone

def selected (P:Polynomial BasePoly) (A:Set (Vec 2 × ℂ)) (u:Vec 2):Finset ℂ:=
  ((specializeAt P u).roots.toFinset).filter (fun t=>(u,t)∈A)
def factorVal (P:Polynomial BasePoly) (A:Set (Vec 2 × ℂ)) (T:ℂ) (u:Vec 2):ℂ:=
  ∏t∈selected P A u,(T-t)

/-- An open labeling of sheets yields one holomorphic factor near each
simple fibre. The choice of names for sheets is used only locally. -/
theorem factor_analytic (P:Polynomial BasePoly) (mon:P.Monic) (pd:P.natDegree≠0)
    (A B:Set (Vec 2 × ℂ)) (oa:IsOpen A) (ob:IsOpen B) (dis:Disjoint A B)
    (u:Vec 2) (cover:∀t,(specializeAt P u).eval t=0→(u,t)∈A∪B)
    (simpR:∀t,(specializeAt P u).eval t=0→(specializeAt P u).derivative.eval t≠0) (T:ℂ):
    AnalyticAt ℂ (factorVal P A T) u:=by
  classical
  obtain ⟨J,s,orig,nb⟩:=local_root_bank P u pd (mon.natDegree_map _) simpR
  have start:∀i:J,AnalyticAt ℂ (s i) u:=nb.self_of_nhds.1
  let S:Finset J:=Finset.univ.filter (fun i=>(u,(i:ℂ))∈A)
  have fixed (i:J):∀ᶠ v in 𝓝 u,(v,s i v)∈A ↔ i∈S:=by
    have ct:ContinuousAt (fun v=>(v,s i v)) u:=continuousAt_id.prodMk (start i).continuousAt
    have r:(specializeAt P u).eval (i:ℂ)=0:=nb.self_of_nhds.2.2 _ |>.mpr ⟨i,orig i⟩
    rcases cover _ r with ai|bi
    · have ev:=ct.eventually (oa.mem_nhds (show (u,s i u)∈A by rw [orig];exact ai))
      exact ev.mono (fun v hv=>⟨fun _=>by simp [S,ai],fun _=>hv⟩)
    have ev:=ct.eventually (ob.mem_nhds (show (u,s i u)∈B by rw [orig];exact bi))
    have no: (u,(i:ℂ))∉A:=fun t=>Set.disjoint_left.mp dis t bi
    exact ev.mono (fun v hv=>by simp [S,no,show (v,s i v)∉A from fun t=>Set.disjoint_left.mp dis t hv])
  have eq:factorVal P A T=ᶠ[𝓝 u] fun v=>∏i∈S,(T-s i v):=by
    filter_upwards [nb,Filter.eventually_all.mpr fixed] with v ok same
    let e:J↪ℂ:=⟨fun i=>s i v,ok.2.1⟩
    have nn:(specializeAt P v)≠0:=(mon.map _).ne_zero
    have sets:selected P A v=S.map e:=by
      ext y;simp only [selected,Finset.mem_filter,Multiset.mem_toFinset,mem_roots nn,Finset.mem_map]
      constructor
      · rintro ⟨root,ay⟩;obtain ⟨i,rfl⟩:=(ok.2.2 y).mp root
        exact ⟨i,(same i).mp ay,rfl⟩
      rintro ⟨i,si,rfl⟩;exact ⟨(ok.2.2 _).mpr ⟨i,rfl⟩,(same i).mpr si⟩
    simp [factorVal,sets,e]
  have an:AnalyticAt ℂ (fun v=>∏i∈S,(T-s i v)) u:=by
    have idy:(fun v=>∏i∈S,(T-s i v))=(∏i∈S,((fun _:Vec 2=>T)-s i)):=by funext v;rw [Finset.prod_apply];rfl
    rw [idy];exact Finset.analyticAt_prod S (fun i _=>(show AnalyticAt ℂ (fun _:Vec 2=>T) u from analyticAt_const).sub (start i))
  exact an.congr eq.symm
end EAC.ResultI.Pivot15.Ends
end
