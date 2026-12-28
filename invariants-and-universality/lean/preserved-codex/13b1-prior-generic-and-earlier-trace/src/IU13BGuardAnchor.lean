import IU13BGuardPin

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
variable {Z : M.obj}
variable {u' t₀ f' U' T' E' C' K' Q' a' b₀' l' : M.obj} {G' : Set M.obj}

def Anchor (M : ZFCModel.{0}) (C E D b t K w : M.obj) :=
  ∃ o n u, Ticks M o ∧ Mix M o w n u ∧ Pin M C E D t K n ∧ Script M C E D b t K u

theorem upAnchor (M : ZFCModel.{0}) (C E D b t K w : Nat) :
    Up M (fun s => Anchor M (s C) (s E) (s D) (s b) (s t) (s K) (s w)) := by
  unfold Anchor
  apply Up.some
  apply Up.some
  apply Up.some
  exact (upTicks M 2).both ((upMix M 2 (w+3) 1 0).both
    ((upPin M (C+3) (E+3) (D+3) (t+3) (K+3) 1).both
      (upScript M (C+3) (E+3) (D+3) (b+3) (t+3) (K+3) 0)))

def Key (M : ZFCModel.{0}) (π v X Y d r n w : M.obj) :=
  ∃ u, Mix M M.omega w n u ∧ Code M π v X Y d r u

theorem anchor [Countable M.obj] (L : Presentation P)
    (s : Setup L H A U f a l π τ d r v X Y Z l₀)
    (z : TraceName.Resolved L A l π τ d r v X Y p q t K b) :
    ∃ n w, M.mem n M.omega ∧ M.app l n = p ∧ real M w ∧ Key M π v X Y d r n w ∧
      Anchor M L.carrier L.edges (M.power L.carrier) b t K w ∧ Standards L π v b t := by
  obtain ⟨u,hu,e,k,h⟩ := original L s z
  obtain ⟨n,hn,y,scan⟩ := z.2.2
  obtain ⟨w,hw,m⟩ := mix (x := n) ((M.laws.power_spec _ _).mpr (M.omega_ord.1 _ hn)) hu
  have ticks : Ticks M M.omega := ⟨M.pred,⟨_,rfl,M.laws.infinity.1.1⟩,fun _ e =>
    ⟨_,rfl,M.laws.infinity.1.2 _ e⟩⟩
  exact ⟨n,w,hn,y,hw,⟨_,m,e⟩,⟨_,n,u,ticks,m,pin L (fun g h => (((scan g).2.1 _).mp h).2.1),k⟩,h⟩

end IU13B1.Guard
