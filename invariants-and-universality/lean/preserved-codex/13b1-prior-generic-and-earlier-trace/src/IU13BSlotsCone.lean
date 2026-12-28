import IU13BSlotsCombine

namespace IU13B1.Slots
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f i j k m n p q r s t u v w x y : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}

open IU13B1.Stretch
variable {π₀ E₀ S₀ J : M.obj}

open IU11121.Forcing.Syntax IU13B.ModelBT.Wadge.Projective.Candidate

open IU13B1.PrefixFilter
variable {L O ρ η μ : M.obj}




variable (h : Table M S R U H L) (jt : Restriction M C E a S R π)
    (mp : Presentation P)

include h jt in
theorem cone [Countable M.obj] (tr : M.isTrans T) (e' : M.Equinum M.omega T)
    (s' : M.mem S T) (i' : M.mem t C) (cl : Stretch.Closed M T C E S R π)
    (sep : Images M T S U H L) (hp : P.valid p)
    (run : ∀ {Z}, Generic P Z → p ∈ Z → Induced M T U H (Pull M U ρ Z) ∧
      ∃ y ∈ Pull M U ρ Z, Leans M L H (M.app π t) y) :
    ∃ q W, Refines P q p ∧ ∀ {Z}, ∀ z : Generic P Z, q ∈ Z →
      ∃ Y, Visible (checkInclusion mp z) (z.name W) Y ∧ Induced M T C E Y ∧
        t ∈ Y ∧ Motion.View M S Y = Active M S L (Pull M U ρ Z) := by
  obtain ⟨η,r⟩ := combine (T := T) h mp.carrier ρ
  obtain ⟨F,rep⟩ := represents mp S η
  have eq {Z} (z : Generic P Z) (l : p ∈ Z) :
      Pull M S η Z = Active M S L (Pull M U ρ Z) := by
    obtain ⟨ind,y,hy,_⟩ := run z l
    exact r Z (fun _ ht => (mp.valid _).mpr (z.valid _ ht)) ind ⟨y,hy⟩
  have ready {Z} (z : Generic P Z) (l : p ∈ Z) :
      Induced M T S R (Pull M S η Z) ∧ M.app π t ∈ Pull M S η Z := by
    rw [eq z l]
    obtain ⟨ind,y,hy,ln⟩ := run z l
    exact ⟨induces h ind ⟨y,hy⟩ sep,enter ind (jt.projection.map.2 _ i').1 hy ln⟩
  obtain ⟨q,W,k,r'⟩ := Stretch.uniform jt.projection cl mp rep hp ready e' (tr _ s') i'
  refine ⟨q,W,k,?_⟩
  intro Z z u'
  obtain ⟨Y,v',ind,mt,img⟩ := r' z u'
  exact ⟨Y,v',ind,mt,(identifies jt ind img).symm.trans (eq z (z.weaker _ u' _ k))⟩

end IU13B1.Slots
