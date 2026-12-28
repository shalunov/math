import IU13BTraceCutImage

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Reading
open IU13B2.Dyadic.InternalTree.Rise IU13B2.Dyadic.InternalTree.Construction
open IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge.Projective.Short
variable {π τ Z Q : M.obj} {φ ψ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Rank
open IU13B2.Dyadic.FirstTrace IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {J L₀ R₀ P₀ : M.obj}

/-- Every real in the omega-one extension has an actual preimage
at a countable nonzero cut, with the required commuting maps. -/
theorem one_real (sys : System M S L₀ T D φ ψ) (k : Cut M S M.omegaOne J)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    {x : (extension N g).obj} (hx : real (extension N g) x) :
    ∃ a U, M.mem a M.omegaOne ∧ M.mem M.empty a ∧ ∃ l : Cut M S a U,
      ∃ z : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment M G U),
      let O := Cross.graph (cut_order sys.iter.orderOn l)
      ∃ v : Inclusion (extension O z) (extension N g),
        (∀ t, v.j ((checkInclusion O z).j t) = (checkInclusion N g).j t) ∧
        ∃ y, real (extension O z) y ∧ v.j y = x := by
  obtain ⟨b,R,i,_,r,h,y,m,n⟩ := countable_stage sys k N g x hx
  obtain ⟨a,a₀,d,u⟩ := nonzero_bound i
  obtain ⟨U,l⟩ := cut_exists M S a
  have o := M.laws.omegaOne_spec.1.1
  have x₀ := M.laws.omegaTwo_spec.1.1.1 _ M.laws.omegaTwo_spec.2.1 _ a₀
  have z := earlier_generic sys.iter o k l (o.1 _ a₀) x₀ g
  let O := Cross.graph (cut_order sys.iter.orderOn l)
  let B := Cross.graph (cut_order sys.iter.orderOn r)
  obtain ⟨v,t,_⟩ := segment_inclusion N g O z
  obtain ⟨w,p⟩ := nest O z B (segment_twice r l u).symm h
  refine ⟨a,U,a₀,d,l,z,v,t,_,real_image w m,?_⟩
  apply tape_eq (checkInclusion N g) (checkInclusion O z) v t hx (real_image w m)
  intro f j
  apply (n f j).trans
  rw [←p,w.mem]
  rfl

end IU13B1.TraceName
