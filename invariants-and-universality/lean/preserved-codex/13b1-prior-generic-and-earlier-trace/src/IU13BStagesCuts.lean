import IU13BStagesSchema

namespace IU13B1.PrefixFilter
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


theorem quotient_separation (M : ZFCModel.{0}) :
    ∃ φ, ∀ T, M.isTrans T → Satisfies M T (separation φ) →
      ∀ C E S R π, M.mem C T → M.mem E T → M.mem S T → M.mem R T → M.mem π T →
        Stretch.Closed M T C E S R π := by
  obtain ⟨φ,_,abs₀⟩ := abs_test M 3 4 5 6 7 8 0
  refine ⟨φ,?_⟩
  intro T tr sep C E S R π hc he hs hr hπ X p hx hp
  have i' : Inside M T (M.env p) := fun _ => tr _ hc _ hp
  have s₁ := Certificate.extend (Certificate.extend (Certificate.extend i' hx) hπ) hr
  exact separate tr sep (abs₀ T tr)
    (Certificate.extend (Certificate.extend (Certificate.extend s₁ he) hc) hs)

theorem cut_separation (M : ZFCModel.{0}) :
    ∃ φ, ∀ T, M.isTrans T → Satisfies M T (separation φ) →
      ∀ C E S, M.mem C T → M.mem E T → M.mem S T → Preimages M T C E S := by
  have ab : Absolute M (fun s => ∃ q, M.mem q (s 3) ∧ M.mem q (s 4) ∧ M.atPair (s 5) (s 0) q) := by
    apply Absolute.some ((atom M 0 4).both ((atom M 0 5).both (edge M 6 1 0)))
    exact fun _ tr _ i' _ w' => tr _ (i' 3) _ w'.1
  obtain ⟨φ,_,abs₀⟩ := ab
  refine ⟨φ,?_⟩
  intro T tr sep C E S hc he hs X hx
  have i' : Inside M T (M.env E) := fun _ => he
  exact separate tr sep (abs₀ T tr)
    (Certificate.extend (Certificate.extend (Certificate.extend i' hx) hs) hc)

end IU13B1.PrefixFilter
