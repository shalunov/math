import IU13BBoundSees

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


theorem sees_iff (yes : Bool) (hx : real M x) (pt : SyntaxTree.Point M M.omega h g u r)
    (z : SyntaxTree.Represents M M.omega (M.power M.omega) h t g u r U) :
    Sees M yes M.omega h t g u r x ↔
      sign yes (SyntaxTree.Evaluates M M.omega (M.power M.omega) h t g u r x) := by
  refine ⟨?_,seen yes hx pt z⟩
  rintro ⟨S,j,b,X,V,⟨m,p,q⟩,v,k,a,h'⟩
  obtain ⟨R,i,c,⟨_,_,u,w⟩,_⟩ := z
  have t : SyntaxTree.Match (Sparse.unit M) R S :=
    fun l n y z => (q l y n z).trans (u l n y z).symm
  obtain ⟨Y,y⟩ := SyntaxTree.total M.omega (M.power M.omega) b
  have e := SyntaxTree.eval_iff pt
    ⟨S,j,b,⟨m,p,fun l n y z => q l y n z,SyntaxTree.rise (Sparse.unit M) w t⟩,v,y⟩ (x := x)
  have eq : M.mem x Y ↔ M.mem x V := SyntaxTree.absolute (Sparse.unit M) k hx a y
  rw [e,eq]
  exact h'

end IU13B1.Bound
