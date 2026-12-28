import RelayCoupledMaster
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

noncomputable def jointRequests : List Formula := liftRequests ++ tripleRequests

def jointMasters (V : ZFCModel.{0}) (U : V.obj) :=
  pairLifts V U ∧ ∀ W : Stock V, ∃ X P Q S T L,
    FirstTrace.Roster V U X P ∧ Portion V U W.Q Q ∧ V.mem Q U ∧ ValidStems W S ∧
    V.mem S U ∧ TripleDomain V U P Q T L ∧ (∃ z, V.mem z T) ∧
    ∀ p x, V.mem (V.ordered p x) T → jointLift W U X P Q S T L p x

theorem PrefixView.joint_masters [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (sp : splitData V A) (b : ∀ φ ∈ fragmentList, φ ∈ l)
    (j : ∀ φ ∈ jointRequests, φ ∈ l) (t : towerPool V P B 8) (t₀ : V.mem B H) :
    jointMasters E (readDomain e D G₀) := by
  have y := v.pair_lifts sp b (fun _ m => j _ (List.mem_append_left _ m)) t t₀
  refine ⟨y,?_⟩
  intro W
  obtain ⟨_,_,_,_,r,w,m,z,s,⟨_,i⟩,_⟩ := y.2.2.2 W
  obtain ⟨_,_,d⟩ := v.tripled (fun _ m => j _ (List.mem_append_right _ m))
    y.2.2.1.1.toBasis r m
  have x := (w _).mpr ⟨r.model.ordered r.model.empty r.model.empty,
    (stock_pair W _ _).mpr (empty_stock W)⟩
  exact ⟨_,_,_,_,_,_,r,w,m,z,s,d,⟨_,d.build i x (fun _ h => (E.laws.empty_spec _ h).elim)⟩,
    fun _ _ a => d.joint y.1 y.2.1 r w m z s v.realized.2.2.2.1 a⟩

theorem simultaneous_joint [Countable V.obj]
    (w : Rise.Ready V P L A) (s : selectedChecks V P L H A U f forms (jointRequests ++ l))
    (h : Universe V k χ H) (d₀ : V.Product U U D)
    (t : towerPool V P B 8) (t₀ : V.mem B H)
    (i : LocalFilter V (V.app f P) (V.app f L) U I) (vis : Visible e G₀ I)
    (st : Cross.Stage V P L T D₀ Q R a) (m : V.mem a A) :
    ∃ F, Visible e F (segment V I (V.app f Q)) ∧ jointMasters E (readDomain e D F) := by
  obtain ⟨F,z,v⟩ := candidate_view w s h st m d₀ i vis
  exact ⟨F,z,v.joint_masters s.2.2 (fun _ a => List.mem_append_left _ a)
    (fun _ a => List.mem_append_right _ (List.mem_append_left _ a)) t t₀⟩

end IU13B2.Dyadic.InternalTree.Loom
