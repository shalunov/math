import RelayShelfRelative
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

theorem completeInside.expand (b₀ : V.isTrans H) (c : completeInside V Y H) (t : V.isTrans Y)
    (h : V.mem H Y) (i : V.mem T H) (d : LocalFilter V T L H G) :
    LocalFilter V T L Y G := by
  have s := t _ h
  refine ⟨fun _ m => ⟨s _ (d.inside _ m).1,(d.inside _ m).2⟩,
    d.inhabited,fun _ m _ _ k b => d.weak _ m _ ?_ k b,d.directed,?_⟩
  · exact b₀ _ i _ k
  intro D e f
  obtain ⟨p,j,u,v⟩ := d.meets _ (c _ i _ e f.1) f
  exact ⟨p,j,s _ u,v⟩

theorem freePrefix.sections (h : freePrefix V U P L (closedLaws (jointRequests.map coreCut)))
    (M : Presentation O) (g : Generic O G) (d : Grid V π) (m : V.mem π U)
    [Countable V.obj] :
    let e := checkInclusion M g
    let E := extension M g
    ∀ F, LocalFilter E (e.j P) (e.j L) (e.j U) (SetOf E F) →
      ∃ Y, forcingPair E (e.j U) Y (e.j P) (e.j L) F ∧ Count E Y ∧
        FirstTrace.Fragment E Y ∧ ∀ params : List E.obj, (∀ x ∈ params, E.mem x Y) →
          ∃ H, StrongSection E Y H (e.j π) (jointRequests.map coreCut) ∧
            completeInside E Y H ∧ (∀ x ∈ params, E.mem x H) ∧ jointMasters E H := by
  intro e E F w
  obtain ⟨Y,p,i,s,a⟩ := h.local M g F w
  have k := p.sub _ ((e.mem _ _).mpr m)
  have o := grid_up d e
  have b := (basicLaws.section (jointRequests.map coreCut) p.extension i k o
    (r₀ := push F (push E.omega (E.env E.omega)))
    (fun _ n => a _ (List.mem_cons_of_mem _ n))).1
  have size := ZFCModel.trans s (lift_count e h.small)
  refine ⟨Y,p,size,b,?_⟩
  intro params z
  obtain ⟨u,v,r⟩ := finite_case b (e.j π :: params)
    (by intro x l; rcases List.mem_cons.mp l with rfl|j; exact k; exact z _ j)
  obtain ⟨H,n,t,c⟩ := closedLaw.inside p.extension i
    (l := strongLaws (jointRequests.map coreCut)) (a _ List.mem_cons_self) v
  have j := r _ t.transitive n
  have strong : StrongSection E Y H (e.j π) (jointRequests.map coreCut) :=
    ⟨size,b,t,o,j _ List.mem_cons_self⟩
  exact ⟨H,strong,c,fun _ l => j _ (List.mem_cons_of_mem _ l),strong.joint⟩

end IU13B2.Dyadic.InternalTree.Loom
