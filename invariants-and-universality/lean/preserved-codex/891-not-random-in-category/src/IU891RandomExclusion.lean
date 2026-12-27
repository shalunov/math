import IU891RandomLeaf
import IU891NullAvoidance

/-! The random output of the original witness cannot have a last
category supplier. The code table and bank precede the common null
event. All their evaluations use the same original membership model. -/
open IU823FO (Model N)
open IU862.Native.Bridge (bits)
open IU.SmallTests (MapTo ManyThin Get)
open IU891.Timed
noncomputable section
namespace IU891.Ordered
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5400
variable {M : Model.{u}} {W T : Word M} {F : M.obj}

/-- The RandomInCategory alternative of the original ordered gates is impossible. -/
theorem not_RandomInCategory (ad : IU823FO.AD M) : ¬ RandomInCategory W T F := by
  intro h
  obtain ⟨i,t,_,_,μ,_,L,_,coin,prob,pref,_,_,_,_,tests,escape⟩ := uniform_eligible ad h
  let n := randIndex W T F i t
  let u := T.par i t
  let H := histories n
  let K := bank H u L
  have banked := bank_map H u L
  have each (j v : M.obj) (g : Get K j v) :
      MapTo v (IU881.cross M H (bits M)) (bits M) ∧
        ManyThin (schedule W n μ) n.v v (bits M) M.omega := by
    let k : N M := ⟨j,banked.1.domain g⟩
    have eq : v = test H u L k := banked.single g (bank_entry H u L k)
    rw [eq]
    exact tests k
  obtain ⟨e,A,null,large,good⟩ := RandomBank.common_cover (zf M) (omega M)
    (timed_ad M ad) (graph_cantor M) prob pref (arrow_power n.v (bits M))
    (cross_product H (bits M)) banked.1 each
  have away := null_borel_to_native M ad μ coin e null
  obtain ⟨V,hV,bad⟩ := escape e away
  obtain ⟨U,hU,sub⟩ := Uniform.meet_two ad pref large hV
  obtain ⟨x,hx,xu⟩ := RandomBank.leaf pref hU
  obtain ⟨xa,xv⟩ := sub x hx xu
  obtain ⟨_,j,v,g,fail⟩ := bad x hx xv
  exact fail (good x hx xa j.v v g)

end IU891.Ordered
