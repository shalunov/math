import IU13BSparseOnto

namespace IU13B1.Sparse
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

include m in
theorem every_slot [Countable V.obj] (c : V.obj) (h : Triple w c) :
    ∃ p v, V.mem p R ∧ V.atPair p V.empty v ∧ interpret V Q v = c := by
  obtain ⟨_,g,_⟩ := generate (internalOrder s.it.orderOn) (p := V.empty) (blank s.it)
  obtain ⟨A⟩ := stock_exists (s.world g)
  let e := checkInclusion s.site (s.before g)
  obtain ⟨p,v,i,_,j,r⟩ := place s g A m (triple_up e A h)
  exact ⟨p,v,i,j,e.inj _ _ (((root_name s g).1 v).trans r)⟩

def Starts (V : ZFCModel.{0}) (Q R : V.obj) (F Z : Set V.obj) :=
  ∀ p, V.mem p R → (p ∈ F ↔ ∀ u, V.atPair p V.empty u → interpret V Q u ∈ Z)

theorem root_viable (g : Generic (internalOrder s.it.orderOn) G)
    (i : V.mem p R) : Viable V R V.empty (segment V G Q) p := by
  obtain ⟨x,u⟩ := prefix_exists V p V.empty
  have v := (s.it.projections.restrict _ s.here _ _ ((s.right _).mp i).1 u).1
  have b := (s.left _).mpr ⟨v,prefix_early u⟩
  obtain ⟨q,h⟩ := (s.before g).nonempty
  have a := (null_unique s.it s.left h.2).trans (null_unique s.it s.left b).symm
  exact ⟨i,x,a ▸ h,u⟩

end IU13B1.Sparse
