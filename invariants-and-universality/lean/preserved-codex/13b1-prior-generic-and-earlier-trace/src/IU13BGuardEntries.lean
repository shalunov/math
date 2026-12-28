import IU13BGuardAligned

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

def Appears (M : ZFCModel.{0}) (l : M.obj) (S G : Set M.obj) :=
  ∀ i ∈ S, ∀ x, M.mem x (M.app l i) → Occurs M G x

theorem appears_iff [Countable M.obj] (sys : System M P₁ L₁ T₁ D₁ φ ψ)
    (i : M.mem a M.omegaTwo) (c : Cut M P₁ a J)
    (L : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (s : Setup L H A U f a l π τ d r v X Y Z l₀)
    (g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G)
    {I : Set M.obj} (z : Pass M π d r X Y I) :
    Appears M l I G ↔ Lift M l I ⊆ G := by
  constructor
  · intro h p hp
    have q := (hull L s z).2.inside _ hp
    apply (cut_entries sys i c g ((L.valid _).mp q.2)).mpr
    obtain ⟨j,hj,rfl⟩ := hp
    exact h j hj
  exact fun h j hj _ y => ⟨_,h ⟨j,hj,rfl⟩,y⟩

theorem stream_iff [Countable M.obj] (sys : System M P₁ L₁ T₁ D₁ φ ψ)
    (i : M.mem a M.omegaTwo) (c : Cut M P₁ a J)
    (L : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (s : Setup L H A U f a l π τ d r v X Y Z l₀)
    (g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G)
    {I : Set M.obj} (z : Pass M π d r X Y I) :
    Appears M l I G ↔ Stream M l G = I := by
  rw [appears_iff sys i c L s g z]
  refine ⟨fun h => (trace_eq L s z g h).2.2.1,?_⟩
  rintro rfl _ ⟨_,k,rfl⟩
  exact k.2

end IU13B1.Guard
