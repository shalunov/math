import IU13BBoundGraph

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


macro "markedFO" : tactic => `(tactic|
  repeat first | apply graphB | apply orderB | apply pairB | apply subB
               | apply positive | apply eqB | apply flip | apply all_of | apply one_of
               | apply same | apply implies | apply rows | apply every | apply under
               | apply imageB | apply preimageB | apply Bound.found)

theorem bitB (h t r i j : Nat) :
    Both (fun M s => Candidate.Bit M (s h) (s t) (s r) (s i) (s j)) := by
  have a : Both (fun M s => ∃ z, M.mem z (s r) ∧
      ∃ l, M.atPair (s h) l z ∧ ∃ q, Under M (s h) q ∧ ∃ p, M.atPair (s h) p q ∧
        p = M.ordered (s i) (s j) ∧ l = M.ordered (s t) q) := by
    markedFO
  apply two a
  intro M s
  constructor
  · rintro ⟨_,m,_,u,_,_,_,v,e,f⟩
    exact ⟨_,⟨_,_,_,e,v,f,u⟩,m⟩
  rintro ⟨_,⟨_,_,_,e,v,f,u⟩,m⟩
  exact ⟨_,m,_,u,_,(parts v).2,_,v,e,f⟩

def Root (M : ZFCModel.{0}) (o h t g u r R i : M.obj) :=
  M.mem i o ∧ Candidate.Bit M h g r u i ∧
    ∀ j, M.mem j o → ∀ k, M.mem k o →
      (M.atPair R j k ↔ Candidate.Bit M h t r j k)

theorem rootB (o h t g u r R i : Nat) :
    Both (fun M s => Root M (s o) (s h) (s t) (s g) (s u) (s r) (s R) (s i)) := by
  unfold Root
  apply all_of (positive _ _)
  apply all_of (bitB _ _ _ _ _)
  apply every
  apply every
  exact same (graphB (R+2) 1 0) (bitB (h+2) (t+2) (r+2) 1 0)

end IU13B1.Bound
