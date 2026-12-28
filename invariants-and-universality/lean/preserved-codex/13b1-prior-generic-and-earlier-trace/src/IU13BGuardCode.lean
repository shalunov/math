import IU13BGuardPromote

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

def Code (M : ZFCModel.{0}) (π v X Y d r w : M.obj) :=
  ∃ u S R, Image M M.omega w u X S d R ∧ Original M π v u ∧
    Binary M π Y S ∧ Binary M π r R

theorem code (M : ZFCModel.{0}) {X d : M.obj} (π v Y r : M.obj) (hx : real M X) (hd : real M d) :
    ∃ w, real M w ∧ Code M π v X Y d r w := by
  obtain ⟨u,A,hu,a,e⟩ := binary M π v
  obtain ⟨u₄,S,h₄,b,l⟩ := binary M π Y
  obtain ⟨u₅,R,h₅,c,k⟩ := binary M π r
  obtain ⟨u₃,h₃,m₃⟩ := mix h₄ h₅
  obtain ⟨u₂,h₂,m₂⟩ := mix hd h₃
  obtain ⟨u₁,h₁,m₁⟩ := mix hx h₂
  obtain ⟨w,h,m⟩ := mix hu h₁
  exact ⟨w,h,u,S,R,⟨u₁,u₂,u₃,u₄,u₅,m,m₁,m₂,m₃,b,c⟩,⟨A,a,e⟩,l,k⟩

theorem Code.read {X' : M.obj} (zCode : Code M π v X Y d r w) (z : Image M M.omega w u X' S d₁ R) :
    X = X' ∧ d = d₁ ∧ Original M π v u ∧ Binary M π Y S ∧ Binary M π r R := by
  obtain ⟨_,_,_,⟨_,_,_,_,_,i,j,k,l,h,y⟩,z₀,b,c⟩ := zCode
  obtain ⟨_,_,_,_,_,i',j',k',l',h',y'⟩ := z
  obtain ⟨rfl,rfl⟩ := i.unique i'
  obtain ⟨rfl,rfl⟩ := j.unique j'
  obtain ⟨rfl,rfl⟩ := k.unique k'
  obtain ⟨rfl,rfl⟩ := l.unique l'
  exact ⟨rfl,rfl,z₀,h.transfer h' b,y.transfer y' c⟩

end IU13B1.Guard
