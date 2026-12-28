import IU13BSparseRoot
import IU13BSparseTrace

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


theorem mount_one [Countable V.obj] (sys : System V P L T D φ ψ)
    (z : Generic (tripleOrder w) Z) (B₀ : Presentation (tripleOrder w)) :
    ∃ Q R J, Cut V P V.empty Q ∧ Cut V P (V.succ V.empty) R ∧
    ∃ k : Cut V P V.omegaOne J,
      let N := Cross.graph (cut_order sys.iter.orderOn k)
      ∃ G, ∃ g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G,
        ∃ j : Inclusion (extension B₀ z) (extension N g),
          (∀ x, j.j (check B₀ z x) = check N g x) ∧
          ∀ x y, (Ext (factor_first z)).atPair (IU13B2.Dyadic.F (factor_first z))
            (ck (factor_first z) x) (ck (factor_first z) y) ↔
            ∃ p ∈ G, Mark V Q R p (V.ordered x y) := by
  have o := V.laws.omegaOne_spec.1.1
  have a := o.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1
  have l := V.laws.omegaTwo_spec.2.1
  obtain ⟨Q,c⟩ := cut_exists V P V.empty
  obtain ⟨R,d⟩ := cut_exists V P (V.succ V.empty)
  obtain ⟨J,k⟩ := cut_exists V P V.omegaOne
  obtain ⟨s,_,_,_,_,m⟩ := mount sys (V.laws.omegaTwo_spec.1.1.1 _ l _ a) c d
  obtain ⟨F,u,v⟩ := root_run s m z
  have sub : V.sub (V.succ V.empty) V.omegaOne := fun x h =>
    ((V.mem_succ _ _).mp h).elim (o.1 _ a _) (fun e => e.symm ▸ a)
  have t : Starts V Q R (segment V F J) Z := fun p h =>
    (and_iff_left (cut_inside d k sub p h)).trans (v p h)
  let N := Cross.graph (cut_order sys.iter.orderOn k)
  have g := segment_generic sys.iter l k u
  obtain ⟨_,b⟩ := root_visible s m z t N g
  obtain ⟨j,_,e,_⟩ := embed_extension B₀ z b
  exact ⟨Q,R,J,c,d,k,_,g,j,e,origin_graph s m z t⟩

end IU13B1.Sparse
