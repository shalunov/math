import IU13BStretchNames

namespace IU13B1.Stretch
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}


variable (v₀ : Projection M C E S R π)

variable {B' L' H' : N.obj} (v' : Fibre ι C E π G B' L') (g : Induced M T S R G)
    (cp : Closed M T C E S R π)

variable (code : Decoded M yes θ w x y T C E r K f U b t)
  (fg : FromRoot M C π f) (mat : Motion.Matrix M C d σ τ b)
  (md : M.Map d M.omega A)

theorem condition (code : Decoded M yes θ w x y T C E r K f U b t) :
    M.mem t C := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht,_⟩ := code
  exact ht

include v₀ cp g code fg mat md in
theorem read (sub : M.sub S T) (vis : Visible ι I G) (it : M.app π t ∈ G) :
    ∃ J Z, Visible ι J Z ∧ Induced M T C E Z ∧ t ∈ Z ∧ Image M R π Z G ∧
      Evaluated ι J yes r K f U b x y ∧
      (∃ a b, M.ordered a b ∈ G ∧ M.atPair a x y) ∧
      real N (interpret N J (ι.j b)) ∧
      ∀ n, M.mem n M.omega → (N.mem (ι.j n) (interpret N J (ι.j b)) ↔
        Scan M σ τ (Stream M d Z) n) := by
  obtain ⟨J,Z,visible,ind,hz,pr⟩ := prolong v₀ g cp code.2.1 sub vis (condition code) it
  have val := code.value ind visible hz
  exact ⟨_,_,visible,ind,hz,pr,val,graph_transfer v₀ pr visible hz ind fg val.2.1,
    read_matrix visible hz ind md mat⟩

end IU13B1.Stretch
