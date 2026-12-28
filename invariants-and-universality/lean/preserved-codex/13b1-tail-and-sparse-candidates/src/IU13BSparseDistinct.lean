import IU13BSparseActual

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
variable (m : Mounted s X Y U H)

include m in
theorem no_coincidence [Countable V.obj] {x y z p q r : V.obj}
    (a : Mark V Q R p (V.ordered x y)) (b : Mark V Q R q (V.ordered x z))
    (c : V.mem r P) (l : V.atPair L r p) (h : V.atPair L r q) : y = z := by
  obtain ⟨G,g,i⟩ := generate (internalOrder s.it.orderOn) (p := r) c
  obtain ⟨A⟩ := stock_exists (s.world g)
  obtain ⟨_,_,_,tab,_,u,_⟩ := m.evaluated g A
  let e := checkInclusion s.site (s.before g)
  let v := factor_first u
  have one := (graph_at s g A tab u x y).mpr ⟨p,g.weaker _ i _
    ⟨c,((s.right _).mp a.1).1,l⟩,a⟩
  have two := (graph_at s g A tab u x z).mpr ⟨q,g.weaker _ i _
    ⟨c,((s.right _).mp b.1).1,h⟩,b⟩
  exact e.inj _ _ (check_injective (pres (s.world g)) v
    ((map_at (f_total v) one).symm.trans (map_at (f_total v) two)))

end IU13B1.Sparse
