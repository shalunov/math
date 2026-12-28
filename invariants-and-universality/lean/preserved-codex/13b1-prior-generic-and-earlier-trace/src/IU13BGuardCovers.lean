import IU13BGuardCommit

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

variable {ξ : Formula}

theorem covers [Countable M.obj] (sys : System M P₁ L₁ T₁ D₁ φ ψ)
    (i : M.mem a M.omegaTwo) (c : Cut M P₁ a J)
    (L : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (s : Setup L H A U f a l π τ d r v X Y Z l₀)
    (res : TraceName.Resolved L A l π τ d r v X Y p q t K b)
    (key : Key M π v X Y d r n w) (at₀ : M.app l n = p)
    (comp : Compiled M θ ξ) (de : Decoded M yes ξ w x y T' C' E' u' K' f' U' a' t₀) :
    Decoded M yes θ w x y T' C' E' u' K' f' U' a' t₀ ∧
      Covers L A l p b t K τ C' E' T' u' K' f' U' a' t₀ x y π v X Y d r yes := by
  obtain ⟨e,A₀,l',m,z,own⟩ := comp.obtain_trace s.read.grid key s.read.tags de
  refine ⟨e,A₀,l',m,z,?_,?_⟩
  · intro N ι I G ind vis h
    obtain ⟨i₀,u,h₀,_⟩ := z.lift L s de ind vis h
    exact ⟨i₀,u,h₀,n,own _ _ _ _ ind vis h,at₀⟩
  intro G g I Z' ind vis h N j rd S
  obtain ⟨pa,_,_,tr,_⟩ := z.lift L s de ind vis h
  obtain ⟨_,_,_,scan⟩ := res.2.2
  have u := (scan g).1
  have f₀ := stream_iff sys i c L s g pa
  refine ⟨f₀.trans ⟨?_,?_⟩,?_⟩
  · intro k
    rw [k] at u
    exact N.laws.ext _ _ fun j => (tr.2 j).trans (u.2 j).symm
  · intro k
    ext j'
    exact (u.member j').symm.trans ((iff_of_eq
      (congrArg (fun a : N.obj => N.mem (j.j j') a) k.symm)).trans (tr.member j'))
  intro w'
  have sub := (appears_iff sys i c L s g pa).mp w'
  obtain ⟨m₀,h₀,k,_,q₀,mem,atp,sg,_⟩ := match_filter L s res z de g ind vis h sub
  obtain ⟨hp,kt,bt⟩ := commit L s res pa ⟨n,own _ _ _ _ ind vis h,at₀⟩ g sub
  exact ⟨m₀,h₀,k,hp,kt,q₀,q₀.trans bt,mem,atp,sg⟩

end IU13B1.Guard
