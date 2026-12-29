import RR.ModelDegreeGraph
import RR.ModelRecoveredRun
import RR.ModelExtraction
import GridBridge
import BumpNames
import LawProgramBridge

/-! Edition XII §A.4.3, the model-internal branch.
The selector acts after the name and before the recovered record. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

theorem cofinal_random (ad : AD M) (dc : DC M) {F : Real M → M.obj}
    (f : DegreeMap F) (h : OnCone (Raises F)) (b : Real M) :
    ∃ x, TLe b x ∧ RandomBelow F x := by
  obtain ⟨b₁,raises⟩ := h
  obtain ⟨a,D,t,d,base,eqn,consume⟩ := extraction M ad dc (join b b₁)
  obtain ⟨g,_,E,l,_,s,e,w,u⟩ := select_common ad f t d eqn
  have strict (x) (o : ¬AllOpen E x) : TLe (a x) (g x) ∧ ¬TLe (g x) (a x) := by
    obtain ⟨y,z,hx,hy⟩ := raises (a x) ((join_r _ _).trans (base x (e x o)).1)
    obtain ⟨c,_⟩ := (degree_eq _ _).mp (z.symm.trans (w x o))
    exact ⟨hx.trans c,fun t => hy (c.trans t)⟩
  obtain ⟨R,pos⟩ := recovery M ad dc g E l s u
  obtain ⟨x,r,o,j,k⟩ := consume g E R l s e strict pos
  exact ⟨a x,(join_l _ _).trans (base x (e x o)).1,g x,r,w x o,j,k⟩

/-- Both cone assertions for arbitrary internal maps of Turing degrees. -/
theorem ad : ADTheorem.{u} :=
  cofinal_iff.mpr fun _ a d _ f h => cofinal_random a d f h

/-- Check the alternate interface directly at the actual recovered law. -/
theorem no_recovered_failure {F : Real M → M.obj} {b : Real M}
    (z : Assembly.RecoveredFailure F b) : False := by
  obtain ⟨W,t⟩ := Cubical.tape_choice b
  obtain ⟨L,c,g,C,E,l,q,s,j,k,J,T,jd,y,pos,rep⟩ := z W
  obtain ⟨x,r,o,m,n⟩ := t L c g E (Listing.Lottery.parameter J) s
    (fun x a => (j x a).2.2.2.1) rep
  exact (j x o).2.2.2.2.2 _ m n

theorem ad_degree : GraphTheorem.{u} := graph_iff.mpr ad

theorem ad_via_law : ADTheorem.{u} := by
  apply Classical.byContradiction
  intro p
  obtain ⟨M,_,_,_,_,_,_,z⟩ := Assembly.recovered_of_not_AD p
  exact no_recovered_failure z

end RR.Internal
