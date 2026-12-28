import RelayRestriction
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

def projectedDomain (V : ZFCModel.{0}) (A U f D : V.obj) (l : List Formula)
    (e : Inclusion V E) (I : Set V.obj) :=
  ∃ B, Visible e B I ∧
    let X := readDomain e D B
    FirstTrace.Fragment E X ∧ E.sub (e.j U) X ∧ Count E X ∧
    (∃ b, E.Map b E.omega X ∧ E.Onto b E.omega X) ∧
    (∀ φ, cutSentence φ ∈ l → admitsCut E X φ) ∧
    readings V A E (localValue e B f) X

theorem from_master [Countable V.obj] (it : Iteration V P L T D₀)
    (M : Presentation (internalOrder it.orderOn))
    (w : Rise.Ready V P L A) (s : selectedChecks V P L H A U f forms l)
    (h : Universe V k χ H) (d₀ : V.Product U U D)
    (z : Setup M H A U f S b π τ d r v X Y Z forms)
    (q₀ : Reading.Master V P L A q)
    (g : Generic (internalOrder it.orderOn) G) (q₁ : q ∈ G) :
    let J := ownFilter V A f G
    let e := checkInclusion M g
    LocalFilter V (V.app f P) (V.app f L) U J ∧
    (∃ B, Visible e B J) ∧
    ∀ a Q R, Cross.Stage V P L T D₀ Q R a → V.mem a A →
      projectedDomain V A U f D l e (segment V J (V.app f Q)) := by
  intro J j
  have m := Reading.master_hits M ((master_graph it.orderOn M).mpr q₀) g q₁
  have y := local_graph it.orderOn M (trace_filter (graph_order M) z.tests z.old (to_meets M g) m)
  have t := (own_local s.1.c h.transitive s.1.dense w.2.1 s.1.oldOrder).mpr y
  obtain ⟨B,b⟩ := own_filter_object z.collapse j
    (G := G) ⟨filterObj M g,fun x _ => in_filter M g x⟩
  refine ⟨t,⟨_,b⟩,?_⟩
  intro a Q R st i
  obtain ⟨F,u,v⟩ := candidate_view w s h st i d₀ t b
  obtain ⟨_,c,_,n,k,r⟩ := v.realized
  exact ⟨_,u,v.fragment s.2.2 (fun _ m => List.mem_append_left _ m),c,n,k,
    fun _ l => v.separates (List.mem_append_right _ l),r⟩

end IU13B2.Dyadic.InternalTree.Loom
