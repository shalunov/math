import RelayResidualSet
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

def residualHit (V : ZFCModel.{0}) (P Q L B R τ r : V.obj) :=
  ∃ p t y x u, V.mem p P ∧ V.mem t Q ∧ V.mem y Q ∧ V.atPair L r p ∧ V.atPair L r t ∧
    V.atPair L r y ∧ V.atPair τ x t ∧ Checked V B p u ∧ Bisim V R y x u

theorem residual_event (V : ZFCModel.{0}) (P Q L B R τ : V.obj) :
    ∃ H, ∀ r, V.mem r H ↔ V.mem r P ∧ residualHit V P Q L B R τ r := by
  obtain ⟨H,h⟩ := V.cut P (push P (push Q (push L (push B (push R (V.env τ))))))
    (fun s => residualHit V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0)) (by
      unfold residualHit
      apply D.some; apply D.some; apply D.some; apply D.some; apply D.some
      apply D.both (by int16410)
      apply D.both (by int16410)
      apply D.both (by int16410)
      apply D.both (by int16410)
      apply D.both (by int16410)
      apply D.both (by int16410)
      apply D.both (by int16410)
      exact D.both (dChecked V 9 4 0) (dBisim V 10 2 1 0))
  exact ⟨H,h⟩

theorem residual_enter (it : Iteration V P L T D₀) (c : Cut V P a Q)
    (M : Presentation (internalOrder (cut_order it.orderOn c)))
    (g : Generic (internalOrder it.orderOn) G)
    (h : Generic (internalOrder (cut_order it.orderOn c)) (segment V G Q))
    (i : r ∈ G) (hit : residualHit V P Q L M.carrier M.edges τ r) :
    ∃ p ∈ G, (extension M h).mem ((checkInclusion M h).j p) (h.name τ) := by
  obtain ⟨p,t,y,x,u,m,b,d,l,v,f,o,k,z⟩ := hit
  have j : t ∈ segment V G Q := ⟨g.weaker _ i _ ⟨g.valid _ i,((c _).mp b).1,v⟩,b⟩
  have a' : y ∈ segment V G Q := ⟨g.weaker _ i _ ⟨g.valid _ i,((c _).mp d).1,f⟩,d⟩
  refine ⟨p,g.weaker _ i _ ⟨g.valid _ i,m,l⟩,(h.members (check M h p) τ).mpr ⟨x,t,j,o,?_⟩⟩
  exact (h.name_eq.mpr ⟨y,a',(match_iff M (h.valid _ a')).mp z⟩).trans (check_eq M h k).symm

end IU13B2.Dyadic.InternalTree.Loom
