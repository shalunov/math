import IU13BBoundRanking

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


def Broken (M : ZFCModel.{0}) (o R : M.obj) :=
  ∃ D, M.sub D o ∧ ∃ i, M.mem i D ∧ ∀ j, M.mem j D → ∃ k, M.mem k D ∧ M.atPair R k j

theorem brokenP (o R : Nat) : Portable (fun M s => Broken M (s o) (s R)) := by
  unfold Broken
  apply Bound.some
  apply (show ∀ α : Property, Both α → Portable α from fun _ h => h.1)
  markedFO

theorem broken : Broken M M.omega R ↔ ¬ Candidate.Founded M R := by
  constructor
  · rintro ⟨D,s,i,m,z⟩ a
    obtain ⟨j,k,l⟩ := a D s ⟨i,m⟩
    obtain ⟨_,u,p⟩ := z _ k
    exact l _ u p
  intro h
  unfold Candidate.Founded at h
  obtain ⟨D,t⟩ := not_forall.mp h
  obtain ⟨s,t⟩ := not_imp.mp t
  obtain ⟨⟨i,m⟩,z⟩ := not_imp.mp t
  refine ⟨D,s,i,m,?_⟩
  intro j k
  exact Classical.byContradiction fun n => z ⟨_,k,fun l r q => n ⟨l,r,q⟩⟩

def Tree (M : ZFCModel.{0}) (o h t r R : M.obj) :=
  ∀ j, M.mem j o → ∀ k, M.mem k o → (M.atPair R j k ↔ Candidate.Bit M h t r j k)

theorem treeB (o h t r R : Nat) : Both (fun M s => Tree M (s o) (s h) (s t) (s r) (s R)) := by
  unfold Tree
  apply every
  apply every
  exact same (graphB (R+2) 1 0) (bitB (h+2) (t+2) (r+2) 1 0)

theorem Tree.matching (a : Tree M M.omega h t r R) (b : Tree M M.omega h t r S) :
    SyntaxTree.Match (Sparse.unit M) R S :=
  fun i j x y => (b i x j y).trans (a i x j y).symm

end IU13B1.Bound
