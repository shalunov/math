import ShuttleRowValue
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem own_read (M : Presentation O) (g : Generic O G)
    (c : Collapse V H A U f forms) (t : V.mem T A) (m : V.mem M.carrier A)
    (b : V.mem N A) (d : rowName V M.carrier T F N)
    (w : localLabels V (V.app f M.carrier) (V.app f T))
    (k : DigitTable M V.omega τ D) (s : Schedule V M.carrier M.edges D F u S)
    (r : V.sub S A) (z : Hits V M.carrier M.edges A G) :
    let E := extension M g
    let j := checkInclusion M g
    (∃ B, Visible j B (ownFilter V A f G)) ∧ ∀ B, Visible j B (ownFilter V A f G) →
      ∀ x, E.mem x (interpret E B (j.j (V.app f N))) ↔ E.mem x E.omega ∧ E.mem x (g.name τ) := by
  intro E j
  obtain ⟨p,a,p₀,p₁⟩ := z _ m ⟨refl _,fun _ h => ⟨_,h,(graph_order M).refl _ h⟩⟩
  refine ⟨own_filter_object c j ⟨filterObj M g,fun y _ => in_filter M g y⟩,?_⟩
  intro B v x
  rw [row_value c t m b d w j v p₀ p₁ a]
  constructor
  · rintro ⟨i,l,rfl,q,y,q₀,_,q₁⟩
    exact ⟨(digit j _).mpr ⟨_,l,rfl⟩,(observed M k s r g z l).mpr ⟨_,y,q₀,q₁⟩⟩
  rintro ⟨i,y⟩
  obtain ⟨n,u,rfl⟩ := (digit j _).mp i
  obtain ⟨q,q₀,q₁,q₂⟩ := (observed M k s r g z u).mp y
  exact ⟨_,u,rfl,q,q₀,q₁,(M.valid _).mpr (g.valid _ q₀),q₂⟩

end IU13B2.Dyadic.InternalTree.Loom
