import IU13BStagesCuts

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


theorem abs_early (M : ZFCModel.{0}) (p a : Nat) :
    Absolute M (fun s => early M (s p) (s a)) := by
  have j : Absolute M (fun s => support M (s (p+1)) (s 0)) := by
    unfold support
    apply Absolute.some (edge M (p+2) 1 0)
    exact fun _ tr _ i' _ e' => (entry_inside tr (i' (p+1)) e').2
  have m : Absolute M (fun s => ∃ x, support M (s p) x ∧ ¬ M.mem x (s a)) := by
    apply Absolute.some (j.both (avoided (atom M 0 (a+1))))
    exact fun _ tr _ i' _ e' => (entry_inside tr (i' p) e'.1.choose_spec).1
  apply (avoided m).congr
  intro s
  constructor
  · intro h₀ x k'
    exact Classical.byContradiction fun b' => h₀ ⟨_,k',b'⟩
  exact fun h₀ ⟨x,hx,m'⟩ => m' (h₀ x hx)

theorem initial_separation (M : ZFCModel.{0}) :
    ∃ φ, ∀ T, M.isTrans T → Satisfies M T (separation φ) →
      ∀ C a, M.mem C T → M.mem a T → ∃ S, M.mem S T ∧ Cut M C a S := by
  obtain ⟨φ,_,ab⟩ := abs_early M 0 3
  refine ⟨φ,?_⟩
  intro T tr sep C a hc ha
  have i' : Inside M T (M.env a) := fun _ => ha
  exact separate tr sep (ab T tr) (Certificate.extend i' hc)

end IU13B1.PrefixFilter
