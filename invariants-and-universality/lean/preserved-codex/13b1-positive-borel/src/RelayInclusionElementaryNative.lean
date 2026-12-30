import RelayInclusionFiniteTuplesNative
import RelayInclusionTablesNative
import RelayLeastClosedNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V M : ZFCModel.{0}}

/-- An old elementary embedding stays elementary in any receiving model
under the specified transitive inclusion. The proof uses old finite tuple
spaces and old closed tables. No surjectivity of the inclusion is needed. -/
theorem actual_inclusion_elementary {X Y j : V.obj} (e : Inclusion V M)
    (el : Elementary V X Y j) :
    Elementary M (e.j X) (e.j Y) (e.j j) := by
  refine ⟨lift_map e el.1,lift_inj e el.1 el.2.1,?_⟩
  intro n nw U W cu cw D R least s t su tw fit
  rw [← e.natural] at nw
  obtain ⟨m,mw,rfl⟩ := (e.members _ _).mp nw
  obtain ⟨A,ca⟩ := V.map_space m X
  obtain ⟨B,cb⟩ := V.map_space m Y
  have ca' := actual_inclusion_codes e mw ca
  have cb' := actual_inclusion_codes e mw cb
  have ua := M.laws.ext U (e.j A) (fun x => (cu _).trans (ca' x).symm)
  have wb := M.laws.ext W (e.j B) (fun x => (cw _).trans (cb' x).symm)
  subst U W
  obtain ⟨P,pp⟩ := V.cartesian (V.power A) (V.power B)
  have pair := least _ (actual_inclusion_closed e ca cb ca' cb' (full_product_is_closed ca cb pp))
  obtain ⟨d,r,rfl,rfl,_⟩ := actual_inclusion_graph_entry e pair
  obtain ⟨s,sa,rfl⟩ := (e.members _ _).mp su
  obtain ⟨t,tb,rfl⟩ := (e.members _ _).mp tw
  rw [e.mem,e.mem]
  refine el.2.2 _ mw _ _ ca cb _ _ ?_ _ _ sa tb ?_
  · intro H cl
    exact (e.graph _ _ _).mp (least _ (actual_inclusion_closed e ca cb ca' cb' cl))
  · intro i im
    have ev := fit _ ((e.mem _ _).mpr im)
    have sm := (ca _).mp sa
    rw [lift_app e ((cb _).mp tb) im,lift_app e sm im,lift_app e el.1 (sm.2 _ im).1] at ev
    exact e.inj _ _ ev

end IU13B2.Dyadic.InternalTree.Loom
