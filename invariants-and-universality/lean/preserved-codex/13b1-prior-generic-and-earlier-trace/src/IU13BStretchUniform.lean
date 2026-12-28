import IU13BStretchStable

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

variable (v₀ : Projection M C E S R π) (cp : Closed M T C E S R π)
    (L : Presentation P) (rep : Represents L S U F)
    (hp : P.valid p)
    (run : ∀ {G}, Generic P G → p ∈ G →
      Induced M T S R (Pull M S U G) ∧ M.app π t ∈ Pull M S U G)

include v₀ cp rep hp run in
theorem uniform [Countable M.obj] (enum : M.Equinum M.omega T) (sub : M.sub S T)
    (ht : M.mem t C) :
    ∃ q H, Refines P q p ∧ ∀ {Z}, ∀ z : Generic P Z, q ∈ Z →
      ∃ Y, Visible (checkInclusion L z) (z.name H) Y ∧ Induced M T C E Y ∧
        t ∈ Y ∧ Image M R π Y (Pull M S U Z) := by
  obtain ⟨w,k'⟩ := agenda enum sub C E R π
  obtain ⟨G,z,i'⟩ := generate P hp
  obtain ⟨g₀,at₀⟩ := run z i'
  obtain ⟨B',L',v'⟩ := v₀.quotient (rep z)
  obtain ⟨W,m'⟩ := Fibre.run v₀ v' g₀ cp k' ht at₀
  obtain ⟨H,rfl⟩ := as_name z W
  have cert : Spec L C E π F w t H z := certify v₀ v' g₀ k' (rep z) m'
  obtain ⟨q,ref,h⟩ := stabilize L z i' cert
  refine ⟨q,H,ref,?_⟩
  intro Z z' m
  have g' := (run z' (z'.weaker _ m _ ref)).1
  obtain ⟨B'',L'',v''⟩ := v₀.quotient (rep z')
  exact Fibre.exact_filter v₀ v'' g' k' (recover v₀ v'' k' (rep z') (h z' m))

end IU13B1.Stretch
