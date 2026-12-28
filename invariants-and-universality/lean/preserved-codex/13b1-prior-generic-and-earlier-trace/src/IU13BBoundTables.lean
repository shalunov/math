import IU13BBoundBit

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


theorem collapseB (o R f : Nat) :
    Both (fun M s => Candidate.Cert M (s o) (s R) (s f)) := by
  have a : Both (fun M s => ∀ i x, M.atPair (s f) i x → M.mem i (s o) →
      Candidate.Step M (s o) (s R) (s f) i x) := by
    unfold Candidate.Step
    markedFO
  exact two a fun _ _ => ⟨fun h i x e v => h i x v e,fun h i x v e => h i x e v⟩

theorem evalB (o X F : Nat) :
    Both (fun M s => SyntaxTree.Cert M (s o) (s X) (s F)) := by
  have a : Both (fun M s => ∀ a U, M.atPair (s F) a U →
    M.sub U (s X) ∧ (M.mem a (s o) → ∀ x, M.mem x (s X) → (M.mem x U ↔ M.mem a x)) ∧
    (¬M.mem a (s o) →
      (∀ b, M.mem b a → ¬b = s o → ∃ V, M.atPair (s F) b V ∧ ∀ x, M.mem x U → ¬M.mem x V) ∧
      ∀ x, M.mem x (s X) → ¬M.mem x U →
        ∃ b, M.mem b a ∧ ¬b = s o ∧ ∃ V, M.atPair (s F) b V ∧ M.mem x V)) := by
    markedFO
  apply two a
  intro M s
  unfold SyntaxTree.Cert SyntaxTree.Step
  apply forall_congr'
  intro a
  apply forall_congr'
  intro U
  apply imp_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply imp_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨_,l,q,_,v,k⟩
    exact ⟨_,_,l,q,v,k⟩
  rintro ⟨_,_,l,q,v,k⟩
  exact ⟨_,l,q,_,v,k⟩

end IU13B1.Bound
