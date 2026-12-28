import IU13BWideRuns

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


def Reader (L : Presentation P) (h l t K f U b τ w w' : M.obj) (θ ζ : Formula) :=
  (∀ x y, real M x → real M y →
    θ.holds M.mem (data M L.carrier L.edges t K f U b x y w) →
    ζ.holds M.mem (data M L.carrier L.edges t K f U b x y w')) ∧
  ∀ yes x y T C E u K' f' U' a' t', real M x →
    Decoded M yes ζ w' x y T C E u K' f' U' a' t' →
      Decoded M yes θ w x y T C E u K' f' U' a' t' ∧
      Runs L h l t K f U b τ C E T u a' t' U' x y yes

theorem reader [Countable M.obj] (L : Presentation P) (h₀ : Pairing M h)
    (dig : Digital L t K b τ p q) (ev : Evaluator L h M.empty (M.succ M.one) M.empty U)
    (f : M.obj) :
    ∃ l d r X Y v n w w', Display L l h d r X Y v n t K b ∧ real M w ∧ real M w' ∧
      ∀ θ : Formula, ∃ ζ, Reader L h l t K f U b τ w w' θ ζ := by
  obtain ⟨l,d,r,X,Y,v,n,m⟩ := display L h₀ dig
  obtain ⟨w,hw,key,anchor₀⟩ := m.prepare
  obtain ⟨w',hw',u⟩ := words hw h₀
  refine ⟨l,d,r,X,Y,v,n,w,w',m,hw,hw',?_⟩
  intro θ
  obtain ⟨ξ,co⟩ := Guard.compile M θ
  obtain ⟨ζ,st⟩ := stamp u ξ
  refine ⟨ζ,?_,?_⟩
  · intro x y hx _ k
    exact st.1 L t K f U b x y hx ev (fun g => (m.2.2.2.2.2 g).2.1.1) (co.1 _ k ⟨_,anchor₀⟩)
  intro yes x y T C E u K' f' U' a' t' hx e
  exact runs m dig ev key co st hx e

end IU13B1.Wide
