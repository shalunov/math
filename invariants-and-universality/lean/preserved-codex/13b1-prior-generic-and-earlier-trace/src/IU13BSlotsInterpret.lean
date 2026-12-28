import IU13BSlotsTests

namespace IU13B1.Slots
open IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


variable (s : Cross.Stage V P L T D Q R V.empty)
variable (m : Mounted s X Y U H) {Z' : Set V.obj}

variable (g : Generic (internalOrder s.it.orderOn) G) (w₀ : Stock V)


include g in
theorem fiber (hp : V.mem p R) (i : V.atPair p V.empty u) :
    Fiber V V.empty R (segment V G Q) p u := ⟨hp,i,(root_viable s g hp).2⟩

include g m in
theorem typed (hp : V.mem p R) (i : V.atPair p V.empty u) :
    Triple w₀ (interpret V Q u) := by
  obtain ⟨A⟩ := stock_exists (s.world g)
  obtain ⟨_,_,_,tab,_⟩ := m.evaluated g A
  obtain ⟨ev,onto⟩ := root_name s g
  apply (onto_valid _ onto w₀ A _).mpr
  rw [ev]
  exact tab.names _ (permit s (fiber s g hp i))

include g m in
theorem slot_order (hp : V.mem p R) (i : V.atPair p V.empty u)
    (hq : V.mem q R) (j : V.atPair q V.empty v) :
    Refines (tripleOrder w₀) (interpret V Q u) (interpret V Q v) ↔
      linked V D V.empty (segment V G Q) u v := by
  obtain ⟨A⟩ := stock_exists (s.world g)
  obtain ⟨_,_,_,tab,_⟩ := m.evaluated g A
  obtain ⟨ev,onto⟩ := root_name s g
  rw [onto_step _ onto w₀ A,ev,ev]
  have v₀ := permit s (fiber s g hp i)
  have u₀ := permit s (fiber s g hq j)
  exact ⟨fun l => (tab.compares _ _ v₀ u₀).mp l.2.2,fun l =>
    ⟨tab.names _ v₀,tab.names _ u₀,(tab.compares _ _ v₀ u₀).mpr l⟩⟩

end IU13B1.Slots
