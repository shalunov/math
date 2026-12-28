import IU13BStagesBound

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


theorem bounded_guard (M : ZFCModel.{0}) (A : Nat)
    {Q : Certificate.Env M → M.obj → Prop}
    (h₀ : Up M (fun s => Q (fun i => s (i+1)) (s 0))) :
    Up M (fun s => ∀ p, M.mem p (s A) → Q s p) := by
  apply Up.all (Up.guard (atom M 0 (A+1)) h₀)
  exact fun _ tr _ ins _ n' => tr _ (ins A) _ (not_imp.mp n').1

theorem up_prefix (M : ZFCModel.{0}) (p a q : Nat) :
    Up M (fun s => Bank13B2.Prefix M (s p) (s a) (s q)) := by
  have u : Up M (fun s => ∀ t, M.mem t (s q) →
      M.mem t (s p) ∧ ∃ x v, t = M.ordered x v ∧ M.mem x (s a)) := by
    apply bounded_guard
    apply Up.both (atom M 0 (p+1)).up
    apply Up.some
    apply Up.some
    exact (orderedEq M 2 1 0).up.both (atom M 1 (a+3)).up
  have v : Up M (fun s => ∀ x y, M.atPair (s p) x y → M.mem x (s a) → M.atPair (s q) x y) := by
    apply Up.all₂ (Up.guard (edge M (p+2) 1 0)
      (Up.guard (atom M 1 (a+2)) (edge M (q+2) 1 0).up))
    exact fun _ tr _ ins _ _ n' => entry_inside tr (ins p) (not_imp.mp n').1
  apply (u.both v).congr
  intro s
  constructor
  · rintro ⟨h₀,h₁⟩ t
    refine ⟨h₀ _,?_⟩
    rintro ⟨m',x,y,rfl,l⟩
    exact h₁ _ _ m' l
  exact fun w' => ⟨fun _ => (w' _).mp,fun _ _ i' j' => (restrict_pair w' _ _).mpr ⟨i',j'⟩⟩

end IU13B1.PrefixFilter
