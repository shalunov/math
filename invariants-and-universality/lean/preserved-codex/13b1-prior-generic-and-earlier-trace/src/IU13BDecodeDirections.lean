import IU13BDecodeRoute

namespace IU13B1.Decode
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

open IU13B1.Guard IU13B1.Bound
variable {ξ : Formula}
variable {W₁ W₂ : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop}


theorem directions [Countable M.obj] (a : Machine true W₁) (v : Machine false W₂)
    (L : Presentation P)
    (ev : Evaluator L h M.empty (M.succ M.one) M.empty U)
    (realb : ∀ {G}, ∀ g : Generic P G, real (extension L g) (g.name b)) (hx : real M x)
    (co : Checked M L.carrier M.omega o) (ch : Checked M L.carrier h H)
    (cz : Checked M L.carrier M.empty z) (ct : Checked M L.carrier (M.succ M.one) t)
    (cx : Checked M L.carrier x x₀) :
    Directions W₁ W₂ M L.carrier L.edges (M.power L.carrier) U o H z t b x₀ := by
  intro p _
  apply demand (ordered L)
  · obtain ⟨φ,d,_⟩ := (upRoute a M 1 2 3 0 4 5 6 7 8 9 10).either
      (upRoute v M 1 2 3 0 4 5 6 7 8 9 10)
    let s := push L.edges (push (M.power L.carrier) (push p (push U (vec o H z t b x₀))))
    exact ⟨φ,s,fun q => (d (push q s)).symm⟩
  intro q y
  obtain ⟨G,g,hq⟩ := generate P ((L.edge _ _).mp y).1
  have hp := g.weaker _ hq _ ((L.edge _ _).mp y)
  by_cases k : (extension L g).atPair (g.name U) (g.name b) (check L g x)
  · obtain ⟨r,i,z⟩ := genuine a L g ev (realb g) hx co ch cz ct cx k hp hq
    exact ⟨_,i,.inl z⟩
  obtain ⟨r,i,z⟩ := genuine v L g ev (realb g) hx co ch cz ct cx k hp hq
  exact ⟨_,i,.inr z⟩

end IU13B1.Decode
