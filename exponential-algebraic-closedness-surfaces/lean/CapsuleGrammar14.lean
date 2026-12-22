module
public import CapsulePositiveFrontier14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Charbonnel
variable {A I J:Type} {d m:ℕ}

theorem Banked.join [Fintype J] {F:J→A→Set (Space d)} (h:∀j,Banked (F j)) :
    Banked (fun a=>⋃j,F j a) := by
  classical
  have all (s:Finset J):Banked (fun a=>⋃j∈s,F j a) := by
    induction s using Finset.induction_on with
    | empty=>simpa using ((Positive.empty d).const A)
    | insert i s hi ih=>simpa using (h i).union ih
  simpa using all Finset.univ

theorem Banked.description {F:A→Set (Space d)} (h:Description A F) : Banked F := by
  induction h with
  | @bank I inst k d D hd e j p=>
    have F:=raw_projection e j id hd
    have z:(Strata14.rawSet e j id D∘p)=(fun a=>{x|lift e j x∈D (p a)}):=by
      funext a;change (fun w:Space _=>w∘id) '' _=_;simp
    exact z ▸ (F.reparam p).banked
  | close _ ih=>exact ih.close
  | rel hr _ q ih=>exact ih.rel hr q
  | union _ ih=>exact Banked.join ih

/-- For one normalized positive incidence set, even arbitrary independent
semialgebraic row restrictions and correspondences have a common capsule. -/
theorem Banked.test [Fintype I] {F:A→Set (Space d)} (h:Banked F)
    {D:(I→ℝ)→Set (Space d)} (hd:Format false D) :
    Banked (fun v:A×(I→ℝ)=>F v.1∩D v.2) :=
  (h.reparam Prod.fst).inter (Banked.algebraic hd Prod.snd)

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
