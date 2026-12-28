import IU13BSparseTranslated

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable (L : Presentation P) {yes : Bool} {θ : Formula}

variable {O : IU11121.Forcing.Order M.toSets} (B₀ : Presentation O)
  {Z : Set M.obj}

/-- A sample over every basic cone, measured only at ground codes. -/
def Samples (L : Presentation P) (B₀ : Presentation O) (R : M.obj) :=
  ∀ p, M.mem p B₀.carrier → ∃ Z, Generic O Z ∧ p ∈ Z ∧ Generic P (Pull M L.carrier R Z)

include B₀ in
theorem absent (g : Generic O Z) (n : ¬∃ v, M.mem v D ∧ v ∈ Pull M C R Z) :
    ∃ p ∈ Z, ∀ {Y}, Generic O Y → p ∈ Y → ¬∃ v, M.mem v D ∧ v ∈ Pull M C R Y := by
  obtain ⟨U,u⟩ := M.cut B₀.carrier (push D (push C (push R (M.env B₀.edges))))
    (fun s => ∃ v q, M.mem v (s 1) ∧ M.mem v (s 2) ∧ M.atPair (s 3) v q ∧ M.atPair (s 4) (s 0) q) (by int16410)
  obtain ⟨p,b,i|i⟩ := g.ground U
  · obtain ⟨_,v,q,h,k,l,e⟩ := (u p).mp i
    exact (n ⟨v,h,k,q,g.weaker _ b _ ((B₀.edge _ _).mp e),l⟩).elim
  refine ⟨p,b,?_⟩
  rintro Y y j ⟨v,h,k,q,a,l⟩
  obtain ⟨r,_,e,f⟩ := y.directed p j q a
  -- The relation R need not be monotone. Use the upward closure of the raw tests.
  exact i r e ((u r).mpr ⟨(B₀.valid _).mpr f.1,v,q,h,k,l,(B₀.edge _ _).mpr f⟩)

end IU13B1.Sparse
