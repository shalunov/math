import WeftDrawnSigma
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {P₀ Q₁ : V.obj → Prop} {Φ : V.obj → V.obj → Prop}

def approved (V : ZFCModel.{0}) (C₀ A i t : V.obj) :=
  ∃ α B Y u, i = V.ordered α B ∧ t = V.ordered Y u ∧ V.sub Y A ∧ V.mem u C₀ ∧
    (∀ b D, V.atPair Y b D → V.mem b α) ∧ equation V C₀ Y u B

def plan (V : ZFCModel.{0}) (A f : V.obj) :=
  ∀ i, V.mem i A → approved V (C V) A i (V.app f i)

theorem build_plan (n : nodeBank V N) (a : admissibleNodes V (C V) N V.omega A) :
    ∃ U f, V.Map f A U ∧ plan V A f := by
  obtain ⟨U,b⟩ := V.cartesian (V.power A) (C V)
  obtain ⟨T,w⟩ := V.relate A U (push (C V) (V.env A))
    (fun s => approved V (s 2) (s 3) (s 0) (s 1))
    (by unfold approved equation fires sourceHit; int16410)
  change V.Rel A U T (approved V (C V) A) at w
  refine ⟨U,select w ?_⟩
  intro i m
  obtain ⟨α,B,_,_,rfl⟩ := (n _).mp (a.1 _ m)
  obtain ⟨Y,u,y,r,t⟩ := a.2.2 _ _ m
  exact ⟨_,(b _).mpr ⟨Y,u,(V.laws.power_spec _ _).mpr y,r,rfl⟩,α,B,Y,u,rfl,rfl,y,r,t⟩

def wireRow (V : ZFCModel.{0}) (f i j : V.obj) :=
  ∃ t Y u, V.atPair f i t ∧ t = V.ordered Y u ∧ V.mem j Y

def keyRow (V : ZFCModel.{0}) (f i j : V.obj) :=
  ∃ t Y u, V.atPair f i t ∧ t = V.ordered Y u ∧ V.mem j u

end IU13B2.Dyadic.InternalTree.Loom
