import IU13BGuardImage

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

def On (M : ZFCModel.{0}) (E l q i : M.obj) :=
  ∃ p, M.atPair l i p ∧ M.atPair E q p

theorem absoluteOn (M : ZFCModel.{0}) (E l q i : Nat) :
    Absolute M (fun s => On M (s E) (s l) (s q) (s i)) := by
  unfold On
  apply Absolute.some
  · exact (edge M (l+1) (i+1) 0).both (edge M (E+1) (q+1) 0)
  exact fun _ tr _ m _ h => (entry_inside tr (m l) h.1).2

def Need (M : ZFCModel.{0}) (o E D l p : M.obj) (J : M.obj → Prop) :=
  Demand M E D p (fun q => ∃ i, M.mem i o ∧ On M E l q i ∧ J i)

theorem upNeed (o E D l p : Nat) {J : Env M → M.obj → Prop}
    (u : Up M (fun s => J (fun i => s (i+3)) (s 0))) :
    Up M (fun s => Need M (s o) (s E) (s D) (s l) (s p) (J s)) := by
  unfold Need
  apply upDemand
  apply Up.some
  exact (atom M 0 (o+3)).up.both ((absoluteOn M (E+3) (l+3) 1 0).up.both u)

def Jobs (M : ZFCModel.{0}) (o E D l X Y q i : M.obj) :=
  M.mem i X ∧
    ∀ j, M.mem j o →
      (M.mem j X → M.atPair Y i j → Need M o E D l q (fun k => k = j)) ∧
      (On M E l q j → Need M o E D l q (fun k => M.atPair Y k i ∧ M.atPair Y k j))

theorem upJobs (M : ZFCModel.{0}) (o E D l X Y q i : Nat) :
    Up M (fun s => Jobs M (s o) (s E) (s D) (s l) (s X) (s Y) (s q) (s i)) := by
  unfold Jobs
  apply Up.both (atom M i X).up
  apply Up.all
  · apply Up.guard (atom M 0 (o+1))
    apply Up.both
    · apply Up.guard (atom M 0 (X+1))
      apply Up.guard (edge M (Y+1) (i+1) 0)
      apply upNeed
      exact equalUp M 0 3
    apply Up.guard (absoluteOn M (E+1) (l+1) (q+1) 0)
    apply upNeed
    exact (edge M (Y+4) 0 (i+4)).up.both (edge M (Y+4) 0 3).up
  exact fun _ tr _ m _ h => tr _ (m o) _ (not_imp.mp h).1

end IU13B1.Guard
