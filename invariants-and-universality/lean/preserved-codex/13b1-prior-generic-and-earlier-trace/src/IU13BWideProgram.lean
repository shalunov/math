import IU13BWideDisplay

namespace IU13B1.Wide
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
variable {Z : M.obj}
variable {u' t₀ f' U' T' E' C' K' Q' a' b₀' l' : M.obj} {G' : Set M.obj}

open IU13B1.Guard IU13B1.Decode
variable {ξ ζ : Formula}


theorem Display.prepare [Countable M.obj] (a : Display L l h d r X Y v n t K b) :
    ∃ w, real M w ∧ Key M h v X Y d r n w ∧
      Anchor M L.carrier L.edges (M.power L.carrier) b t K w := by
  obtain ⟨gr,hx,hd,hn,⟨A,m⟩,z⟩ := a
  obtain ⟨w,hw,c⟩ := code M h v Y r hx hd
  obtain ⟨w',hw',mx⟩ := mix ((M.laws.power_spec _ _).mpr (M.omega_ord.1 _ hn)) hw
  have u : Ticks M M.omega := ⟨M.pred,⟨_,rfl,M.laws.infinity.1.1⟩,fun _ i =>
    ⟨_,rfl,M.laws.infinity.1.2 _ i⟩⟩
  refine ⟨w',hw',⟨_,mx,c⟩,_,n,w,u,mx,pin L (fun g e =>
    ((z g).1.member n).mpr (((z g).2.2.mp e).1)),?_⟩
  obtain ⟨j,S,R,i,⟨B,ch,f⟩,y,r₀⟩ := c
  obtain ⟨J,g⟩ := M.relate M.omega M.omega (M.env M.empty) (fun s => s 0 = s 1) (by int16410)
  change M.Rel _ _ J (fun x y => x = y) at g
  have id₀ : Diagonal M M.omega J := ⟨fun _ e => (g.2 _ _ e e).mpr rfl,
    fun _ _ a b => (g.2 _ _ a b).mp⟩
  obtain ⟨_,k⟩ := Digit.diagonal gr
  exact ⟨_,A,l,j,X,S,d,R,B,J,u,m,i,ch,id₀,page L m (fun g => (z g).2.1) f,
    page L m (fun g => (lines_iff k).mpr (z g).1) (id₀.as_bits k),
    permit L m y r₀ hd (fun g e => ((z g).2.2.mp e).2)⟩

end IU13B1.Wide
