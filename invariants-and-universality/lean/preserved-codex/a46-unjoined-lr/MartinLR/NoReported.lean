import MartinLR.Reported
import MartinLR.SelectRank
import MartinLR.Transfer.Selected

open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Transfer.Reports.Selection
open MartinLR.Hyp
open FirstJump.Internal (Cofinal)
open FirstJump.Internal.Shifted (Selected InCollection select_degree fair_adjoining DefCollection)
universe u
variable {M : Model.{u}} {F : Real M → M.obj} {K : Real M}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5500

theorem no_reported (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (growth : OnCone (Raises F)) (prs : OnCone (Preserves F)) (h : Full K) :
    ¬Cofinal (MartinLR.Replay.Reported F K) := by
  intro co
  have definable : DefCollection M (Record h) := by
    intro Γ A I X Y i x y
    exact recordD h i x y
  have r : ∃ i g, Selected (InCollection F (Record h) i) g := by
    apply select_degree ad dc d definable
    intro x
    obtain ⟨z,b,w,r,m,A,P,j,D,t,B,rfl,_,v,k,hm,_,_,dl,_,e,_,C,J,y,q,_,_,a,_,_,s⟩ := co x
    obtain ⟨i,u⟩ := from_report ad h (MartinLR.Replay.replay B) J y q a k hm dl s
    exact ⟨join w r,b,i,join A r,v,u⟩
  obtain ⟨i,g,p⟩ := r
  exact exclude_selected ad d growth prs (fair_adjoining ad dc d growth) h i g p.field
    (fun _ _ _ w => p.continuous w) p.same p.member

#print axioms no_reported
end MartinLR.Transfer.Reports.Selection

