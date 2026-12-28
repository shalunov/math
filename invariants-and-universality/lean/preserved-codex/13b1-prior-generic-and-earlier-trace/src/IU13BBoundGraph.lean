import IU13BBoundUnder

namespace IU13B1.Bound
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

open InternalTree.SyntaxAll
variable {α β : Property} {W₁ W₂ : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop} {env : Env M}
variable {Φ : (N : ZFCModel.{0}) → Env N → N.obj → Prop}
variable {Ψ : (N : ZFCModel.{0}) → Env N → N.obj → N.obj → Prop}


theorem imageB (i j : Nat) (h : Both (fun M s => Φ M (fun k => s (k+1)) (s 0))) :
    Both (fun M s => ∃ x, M.atPair (s i) (s j) x ∧ Φ M s x) := by
  have a : Both (fun M s => ∃ x, Under M (s i) x ∧ M.atPair (s i) (s j) x ∧ Φ M s x) := by
    apply under
    exact all_of (graphB (i+1) (j+1) 0) h
  exact two a fun _ _ => exists_congr fun _ => and_iff_right_of_imp fun l => (parts l.1).2

theorem preimageB (i j : Nat) (h : Both (fun M s => Φ M (fun k => s (k+1)) (s 0))) :
    Both (fun M s => ∃ x, M.atPair (s i) x (s j) ∧ Φ M s x) := by
  have a : Both (fun M s => ∃ x, Under M (s i) x ∧ M.atPair (s i) x (s j) ∧ Φ M s x) := by
    apply under
    exact all_of (graphB (i+1) 0 (j+1)) h
  exact two a fun _ _ => exists_congr fun _ => and_iff_right_of_imp fun l => (parts l.1).1

theorem rows (i : Nat) (h : Both (fun M s => Ψ M (fun k => s (k+2)) (s 1) (s 0))) :
    Both (fun M s => ∀ x y, M.atPair (s i) x y → Ψ M s x y) := by
  have a : Both (fun M s => ∃ x, Under M (s i) x ∧ ∃ y, M.atPair (s i) x y ∧ ¬ Ψ M s x y) := by
    apply under
    apply imageB
    exact flip h
  apply two (flip a)
  intro M s
  constructor
  · intro l x y z
    exact Classical.byContradiction fun n => l ⟨_,(parts z).1,_,z,n⟩
  rintro l ⟨_,_,_,z,n⟩
  exact n (l _ _ z)

end IU13B1.Bound
