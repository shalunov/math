import IU13BBoundTree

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


def Item (M : ZFCModel.{0}) (yes : Bool) (o R i x : M.obj) :=
  ∃ a X U, Candidate.Val M o R i a ∧ M.mem x X ∧ SyntaxTree.Val M o X a U ∧ sign yes (M.mem x U)

theorem itemP (yes : Bool) (o R i x : Nat) :
    Portable (fun M s => Item M yes (s o) (s R) (s i) (s x)) := by
  unfold Item
  iterate 3 apply Bound.some
  apply conj
  · unfold Candidate.Val
    apply Bound.some
    apply conj (collapseB _ _ _).1
    exact (graphB _ _ _).1
  apply conj (mem _ _)
  apply conj
  · unfold SyntaxTree.Val
    apply Bound.some
    apply conj (evalB _ _ _).1
    exact (graphB _ _ _).1
  exact sign_mem yes _ _

theorem Item.test {S : M.obj} (yes : Bool) (f : Candidate.Founded M R)
    (e : SyntaxTree.Match (Sparse.unit M) R S) (k : M.mem i M.omega) (l : real M x)
    (v : Candidate.Val M M.omega R i a)
    (y : SyntaxTree.Val M M.omega (M.power M.omega) a U) :
    Item M yes M.omega S i x ↔ sign yes (M.mem x U) := by
  have z : Candidate.Val M M.omega S i a := SyntaxTree.lift_value (Sparse.unit M) e v
  refine ⟨?_,fun h => ⟨_,_,_,z,l,y,h⟩⟩
  rintro ⟨b,X,B,c,n,m,q⟩
  obtain rfl := Candidate.unique (SyntaxTree.rise (Sparse.unit M) f e) k z c
  have eq : M.mem x U ↔ M.mem x B := SyntaxTree.absolute (Sparse.unit M) n l m y
  rw [eq]
  exact q

def Answers (M : ZFCModel.{0}) (yes : Bool) (o h t g u r x : M.obj) :=
  ∃ R, Tree M o h t r R ∧
    if yes then Ranking M o R ∧ ∃ i, M.mem i o ∧ Candidate.Bit M h g r u i ∧ Item M true o R i x
    else Broken M o R ∨ ∀ i, M.mem i o → ¬Candidate.Bit M h g r u i ∨ Item M false o R i x

theorem answersP (yes : Bool) (o h t g u r x : Nat) :
    Portable (fun M s => Answers M yes (s o) (s h) (s t) (s g) (s u) (s r) (s x)) := by
  unfold Answers
  apply Bound.some
  apply conj (treeB _ _ _ _ _).1
  cases yes
  · apply disj (brokenP _ _)
    apply each
    exact disj (bitB _ _ _ _ _).2 (itemP false _ _ _ _)
  apply conj (rankingP _ _)
  apply Bound.some
  exact conj (mem _ _) (conj (bitB _ _ _ _ _).1 (itemP true _ _ _ _))

end IU13B1.Bound
