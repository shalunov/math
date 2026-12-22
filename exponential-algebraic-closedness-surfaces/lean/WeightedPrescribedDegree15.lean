module
public import WeightedRationalChart15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14
variable {n d:ℕ} {S:Set (Vec n)} {P:Fin d→BP n}

theorem RootChart.fiber_degree (h:RootChart S P) (v:Vec d) (ok:eval v h.D≠0):
    (S∩(fun x:Vec n=>fun i=>eval x (P i)) ⁻¹' {v}).Finite ∧
    (S∩(fun x:Vec n=>fun i=>eval x (P i)) ⁻¹' {v}).ncard=h.m.natDegree:=by
  classical
  let q:=spec h.m v
  let J:=q.roots.toFinset
  have qn:q≠0:=(h.mon.map _).ne_zero
  have card:J.card=h.m.natDegree:=(StrictCone.simple_roots_card qn fun t root=>(h.full v ok t root).1).trans (h.mon.natDegree_map _)
  let x:=fun (a:J) (i:Fin n)=>height (h.num i) (v,(a:ℂ))/eval v (h.den i)
  have actual (a:J):x a∈S ∧ (fun i=>eval (x a) (P i))=v ∧ eval (x a) h.primitive=(a:ℂ):=
    (h.full v ok a ((Polynomial.mem_roots qn).mp (Multiset.mem_toFinset.mp a.2))).2
  have eq:S∩(fun z:Vec n=>fun i=>eval z (P i)) ⁻¹' {v}=range x:=by
    ext z;constructor
    · rintro ⟨zs,(he:(fun i=>eval z (P i))=v)⟩
      have hb:=h.back z zs
      dsimp only at hb;rw [he] at hb
      obtain ⟨root,coord⟩:=hb ok
      exact ⟨⟨eval z h.primitive,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots qn).mpr root)⟩,funext fun i=>(coord i).symm⟩
    · rintro ⟨a,rfl⟩;exact ⟨(actual a).1,(actual a).2.1⟩
  have inj:Function.Injective x:=fun i j e=>Subtype.ext ((actual i).2.2.symm.trans ((congrArg (fun z=>eval z h.primitive) e).trans (actual j).2.2))
  rw [eq,Set.ncard_range_of_injective inj];exact ⟨finite_range _,by simpa using card⟩
end EAC.ResultI.Weighted15
end
