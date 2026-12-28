import RelayUniformDrop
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
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

def tableDrop (V : ZFCModel.{0}) (π r D B : V.obj) :=
  ∀ i j, V.mem i D → V.mem j D → liveBit V π r B i j → bitDrop V π r D j i

theorem valueTable.founded (v : valueTable V π r D B c)
    (h : columnFounded V π r D) (u : tableDrop V π r D B) :
    wellFoundedDiagram V π r := by
  intro X a n
  have x := (V.laws.power_spec _ _).mp a
  obtain ⟨Y,b⟩ := V.cut D (push π (push c (V.env X)))
    (fun s => ∃ z, V.mem z (s 3) ∧ Bit V (s 1) (s 2) (s 0) z)
    (by unfold Bit Address; int16410)
  change ∀ y, V.mem y Y ↔ V.mem y D ∧ ∃ z, V.mem z X ∧ Bit V π c y z at b
  have p : Y ≠ V.empty := by
    intro e
    apply n
    apply V.laws.ext
    intro j
    refine ⟨fun d => ?_,fun z => (V.laws.empty_spec _ z).elim⟩
    obtain ⟨k,t,l⟩ := v.onto _ (x _ d)
    exact (V.laws.empty_spec k (e ▸ (b k).mpr ⟨t,j,d,l⟩)).elim
  obtain ⟨y,w,z⟩ := h.three (fun _ k => ((b _).mp k).1) p
  obtain ⟨i,j,l,q⟩ := (b _).mp w
  refine ⟨j,l,fun k d m => ?_⟩
  obtain ⟨a,t,e,g⟩ := (v.rule _ _ i (x _ l) q _ (x _ d)).mp m
  exact z a ((b _).mpr ⟨t,k,d,g⟩) (u _ _ i t e)

end IU13B2.Dyadic.InternalTree.Loom
