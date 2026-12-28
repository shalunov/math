import IU13BGuardTests

namespace IU13B1.Guard
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}
variable {Q c₀ S₀ L₀ D₀ Q₀ H₀ F₀ P₀ K₀ A₀ : M.obj} {φ ψ : Formula}
variable {l₀ : List Formula} {params : List M.obj}
open InternalTree.SyntaxAll IU13B1.Tail
variable {J P₁ L₁ T₁ D₁ : M.obj}
open IU13B1.Digit IU13B2.Dyadic.InternalTree.Construction
variable {u₁ u₂ u₃ u₄ u₅ u₆ w₁ w₂ w₃ π₁ v₁ v₂ v₃ a₁ d₁ d₂ e₁ e₂ j₁ j₂ b₁ b₂ : M.obj}

def Gate (M : ZFCModel.{0}) (o E D l X Y d r p : M.obj) :=
  Need M o E D l p (fun i => i = i) ∧
  (∀ i, M.mem i d → Need M o E D l p (fun j => M.atPair r i j)) ∧
    ∀ q, M.atPair E q p → ∀ i, M.mem i o → On M E l q i → Jobs M o E D l X Y q i

theorem upGate (M : ZFCModel.{0}) (o E D l X Y d r p : Nat) :
    Up M (fun s => Gate M (s o) (s E) (s D) (s l) (s X) (s Y) (s d) (s r) (s p)) := by
  unfold Gate
  apply Up.both
  · apply upNeed
    exact equalUp M 0 0
  apply Up.both
  · apply Up.all
    · apply Up.guard (atom M 0 (d+1))
      apply upNeed
      exact (edge M (r+4) 3 0).up
    exact fun _ tr _ m _ h => tr _ (m d) _ (not_imp.mp h).1
  apply Up.all
  · apply Up.guard (edge M (E+1) 0 (p+1))
    apply Up.all
    · apply Up.guard (atom M 0 (o+2))
      exact Up.guard (absoluteOn M (E+2) (l+2) 1 0)
        (upJobs M (o+2) (E+2) (D+2) (l+2) (X+2) (Y+2) 1 0)
    exact fun _ tr _ m _ h => tr _ (m (o+1)) _ (not_imp.mp h).1
  exact fun _ tr _ m _ h => (entry_inside tr (m E) (not_imp.mp h).1).1

def Permit (M : ZFCModel.{0}) (o C E D l X Y d r t K : M.obj) :=
  ∀ p, M.mem p C → Demand M E D p (fun q =>
    Opposes M E D q t K ∨ Gate M o E D l X Y d r q)

theorem upPermit (M : ZFCModel.{0}) (o C E D l X Y d r t K : Nat) :
    Up M (fun s => Permit M (s o) (s C) (s E) (s D) (s l) (s X) (s Y) (s d) (s r) (s t) (s K)) := by
  unfold Permit
  apply Up.all
  · apply Up.guard (atom M 0 (C+1))
    apply upDemand
    exact (upOpposes M (E+3) (D+3) 0 (t+3) (K+3)).either
      (upGate M (o+3) (E+3) (D+3) (l+3) (X+3) (Y+3) (d+3) (r+3) 0)
  exact fun _ tr _ m _ h => tr _ (m C) _ (not_imp.mp h).1

end IU13B1.Guard
