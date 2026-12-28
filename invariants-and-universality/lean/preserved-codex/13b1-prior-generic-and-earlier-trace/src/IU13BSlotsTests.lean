import IU13BSlotsInduced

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




theorem abs_leans (M : ZFCModel.{0}) (L H p x : Nat) :
    Absolute M (fun s => Leans M (s L) (s H) (s p) (s x)) := by
  have a' : Absolute M (fun s => ∃ y, M.atPair (s L) (s p) y ∧ ¬M.atPair (s H) (s x) y) := by
    apply Absolute.some ((edge M (L+1) (p+1) 0).both (avoided (edge M (H+1) (x+1) 0)))
    exact fun _ tr _ i' _ m' => (entry_inside tr (i' L) m'.1).2
  apply (avoided a').congr
  intro s
  exact ⟨fun u' y ly => Classical.byContradiction fun no => u' ⟨_,ly,no⟩,
    fun v' ⟨_,ly,no⟩ => no (v' _ ly)⟩

theorem image_separation (M : ZFCModel.{0}) :
    ∃ φ, ∀ T, M.isTrans T → Satisfies M T (separation φ) →
      ∀ S U H L, M.mem S T → M.mem U T → M.mem H T → M.mem L T → Images M T S U H L := by
  have a' : Absolute M (fun s =>
      ∃ p, M.mem p (s 3) ∧ M.mem p (s 4) ∧ Leans M (s 5) (s 6) p (s 0)) := by
    apply Absolute.some ((atom M 0 4).both ((atom M 0 5).both (abs_leans M 6 7 0 1)))
    exact fun _ tr _ i' _ m' => tr _ (i' 3) _ m'.1
  obtain ⟨φ,_,ab⟩ := a'
  refine ⟨φ,?_⟩
  intro T tr sep S U H L hs hu hh hl X hx
  have i' : Inside M T (M.env H) := fun _ => hh
  have l' := Certificate.extend (Certificate.extend i' hl) hx
  exact separate tr sep (ab T tr) (Certificate.extend (Certificate.extend l' hs) hu)

end IU13B1.Slots
