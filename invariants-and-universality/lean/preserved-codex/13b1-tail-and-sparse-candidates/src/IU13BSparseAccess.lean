import IU13BSparseStart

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

include s in
theorem read_slot
    (f : Starts V Q R G Z') (i : V.mem p R) (b : V.atPair p V.empty u) :
    p ∈ G ↔ interpret V Q u ∈ Z' := by
  refine (f p i).trans ⟨fun h => h u b,?_⟩
  intro h v j
  obtain rfl := ((s.it.conditions _).mp ((s.right _).mp i).1).1.2.1 _ _ _ b j
  exact h

include m in
theorem origin_graph [Countable V.obj] (z : Generic (tripleOrder w) Z')
    (k : Starts V Q R G Z') (x y : V.obj) :
    let h := factor_first z
    (Ext h).atPair (IU13B2.Dyadic.F h) (ck h x) (ck h y) ↔
      ∃ p ∈ G, Mark V Q R p (V.ordered x y) := by
  intro h
  rw [f_bit]
  constructor
  · rintro ⟨p,⟨q,⟨d,j⟩,l⟩,r⟩
    obtain ⟨p₀,v,i,b,e⟩ := every_slot s m _ (z.valid _ j)
    exact ⟨p₀,(read_slot s k i b).mpr (e.symm ▸ j),i,_,_,_,b,e,l.2.2 _ r⟩
  rintro ⟨p,hp,i,v,b,d,j,e,r⟩
  have a := (k p i).mp hp v j
  rw [e] at a
  exact ⟨b,projects z a,r⟩

end IU13B1.Sparse
