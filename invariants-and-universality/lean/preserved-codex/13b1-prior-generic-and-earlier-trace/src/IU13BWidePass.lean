import IU13BWideAlphabet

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


def CutMask (M : ZFCModel.{0}) (X Y : M.obj) :=
  ∀ i, M.mem i M.omega → (M.mem i X ↔ M.mem i Y)

theorem through (c : CutMask M X Z) (a : Equivalent M π Y h W)
    (e : Equivalent M π r h u) (m : real M d)
    (p : Pass M π d r X Y (Stream M l G)) : Pass M h d u Z W (Stream M l G) := by
  obtain ⟨i,n,up,dir,test⟩ := p
  refine ⟨fun j t => ⟨t.1,(c _ t.1).mp (i j t).2⟩,n,?_,?_,?_⟩
  · exact fun _ h₀ _ k w z => up _ h₀ _ k ((c _ k).mpr w) ((a _ _ h₀.1 k).mpr z)
  · intro j s k t
    obtain ⟨_,z,p,q⟩ := dir j s k t
    exact ⟨_,z,(a _ _ z.1 s.1).mp p,(a _ _ z.1 t.1).mp q⟩
  intro j t
  exact (e.scan ((M.laws.power_spec _ _).mp m _ t)).mp (test j t)

def Display (L : Presentation P) (l h d r X Y v n t K b : M.obj) :=
  Grid M h ∧ real M X ∧ real M d ∧ M.mem n M.omega ∧
    (∃ A, M.Map l M.omega A) ∧
    ∀ {G}, ∀ g : Generic P G,
      Transport (checkInclusion L g) (Stream M l G) (SetOf (extension L g) (g.name t)) ∧
      Lines M h v l G (checkInclusion L g) (g.name b) ∧
      (g.mem (g.name t) (g.name K) ↔ n ∈ Stream M l G ∧ Pass M h d r X Y (Stream M l G))

end IU13B1.Wide
