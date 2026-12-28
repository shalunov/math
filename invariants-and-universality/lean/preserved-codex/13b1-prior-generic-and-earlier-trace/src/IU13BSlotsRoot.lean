import IU13BSlotsInterpret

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


include m g in
theorem check_edge (hp : V.mem p R) (hq : V.mem q R) :
    V.atPair L p q ↔ ∀ v, V.atPair q V.empty v →
      ∃ u, V.atPair p V.empty u ∧ Refines (tripleOrder w₀) (interpret V Q u) (interpret V Q v) := by
  constructor
  · intro e v i
    obtain ⟨u,t,l⟩ := fiber_below s (fiber s g hq i) hp e (root_viable s g hp).2
    exact ⟨u,t.2.1,(slot_order s m g w₀ hp t.2.1 hq i).mpr l⟩
  intro h
  apply (s.it.order p q ((s.right _).mp hp).1 ((s.right _).mp hq).1).mpr
  intro x v i
  have z := ((s.right _).mp hq).2 x ⟨v,i⟩
  obtain rfl := ((V.mem_succ _ _).mp z).resolve_left (V.laws.empty_spec x)
  obtain ⟨u,up,l⟩ := h v i
  refine ⟨u,up,?_⟩
  rcases (slot_order s m g w₀ hp up hq i).mp l with eq|⟨z,hz,tz⟩
  · exact .inl eq
  obtain ⟨y,hy,pr⟩ := (root_viable s g hp).2
  have zy := (null_unique s.it s.left hz.2).trans (null_unique s.it s.left hy.2).symm
  exact .inr ⟨y,pr,zy ▸ tz⟩

end IU13B1.Slots
