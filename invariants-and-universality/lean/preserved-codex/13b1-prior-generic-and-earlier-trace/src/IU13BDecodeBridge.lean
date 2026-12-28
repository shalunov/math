import IU13BDecodeExact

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


def Bridge (L : Presentation P) (h t K f U b τ l C' E' T' u' a' t₀ U' x y : M.obj)
    (yes : Bool) :=
  ∃ l', (∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I Z,
      Induced M T' C' E' Z → Visible ι I Z → t₀ ∈ Z →
        Correct ι I h U' a' x ∧ sign yes (SyntaxTree.Evaluates N N.omega (N.power N.omega)
          (ι.j h) (ι.j M.empty) (ι.j (M.succ M.one)) (ι.j M.empty)
          (interpret N I (ι.j a')) (ι.j x))) ∧
    ∀ {G}, ∀ g : Generic P G, ∀ I Z, Induced M T' C' E' Z →
      Visible (checkInclusion L g) I Z → t₀ ∈ Z →
      let N := extension L g
      let j := checkInclusion L g
      let rd := fun k => interpret N I (j.j k)
      let S := Stream M l' Z
      (Appears M l S G ↔ rd u' = g.name t) ∧
      (Appears M l S G → Stream M l G = S ∧ rd a' = g.name b ∧ rd a' = g.name τ ∧
        g.name (translated L (Classical.choose (as_name g I)) a') = g.name b ∧
        (N.atPair (g.name f) (j.j x) (j.j y) →
          Ask L g yes t K f U b x y ∧ Can M yes L.carrier L.edges t K f U b x y))

theorem bridge [Countable M.obj] (s : Stamped M θ ψ h w₁ w) (hx : real M x)
    (d : Decoded M yes ψ w x y T' C' E' u' K' f' U' a' t₀)
    (L : Presentation P) (ev : Evaluator L h M.empty (M.succ M.one) M.empty U)
    (res : TraceName.Resolved L A l π τ d₁ r v X Y p q t K b)
    (c : Covers L A l p b t K τ C' E' T' u' K' f' U' a' t₀ x y π v X Y d₁ r yes) :
    Bridge L h t K f U b τ l C' E' T' u' a' t₀ U' x y yes := by
  obtain ⟨_,l',_,_,_,a⟩ := c
  obtain ⟨_,_,_,v₀⟩ := res.2.2
  refine ⟨l',(s.read hx d).2,?_⟩
  intro G g I Z z vis i N j rd S
  obtain ⟨m,e⟩ := a g I Z z vis i
  refine ⟨m,?_⟩
  intro k
  obtain ⟨_,_,b₀,_,kt,eq,y₀,_⟩ := e k
  refine ⟨b₀,eq,y₀,?_,s.transfer hx d L ev g z vis i (v₀ g).2.2.1 eq kt⟩
  rw [name_translated,Classical.choose_spec (as_name g I)]
  exact eq

end IU13B1.Decode
