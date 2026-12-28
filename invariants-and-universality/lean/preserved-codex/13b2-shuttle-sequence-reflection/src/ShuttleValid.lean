import ShuttlePrefix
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

theorem own_graph (c : Collapse V H A U f forms) (it : Iteration V P L T D₀)
    (w : V.mem V.omegaTwo A) (m : V.mem p P) (p₀ : V.mem p A) :
    graphCS V (V.app f p) ∧ early V (V.app f p) (V.app f V.omegaTwo) := by
  obtain ⟨gr,d,_,s,_,b⟩ := ((it.conditions p).mp m).1
  have h := (own_early c it m p₀ w).mpr (fun x i => s x (b _ i))
  refine ⟨⟨?_,?_,_,?_,own_small c w,h⟩,h⟩
  · intro t i
    obtain ⟨x,j,k,rfl⟩ := (c.graph.image p₀).mp i
    obtain ⟨a,u,rfl⟩ := gr x k
    exact ⟨_,_,c.ordered j⟩
  · intro x y z i j
    obtain ⟨a,v,k,_,u,rfl,rfl⟩ := unpack_packet c p₀ i
    obtain ⟨e,t,n,_,l,b,rfl⟩ := unpack_packet c p₀ j
    obtain rfl := c.injective _ _ n k b
    exact congrArg _ (d _ _ _ u l)
  exact fun _ y => V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _
    (V.laws.omegaOne_spec.1.1.1 _ (own_height c w).1 _ y)

theorem own_valid (c : Collapse V H A U f forms) (it : Iteration V P L T D₀)
    (w : V.mem V.omegaTwo A) (i : V.mem P A) (n : V.mem T A) (b : ClosedPrefixes V A)
    (m : V.mem x (V.app f P)) :
    graphCS V x ∧ early V x (V.app f V.omegaTwo) ∧
      ∀ a y, V.atPair x a y → allows V (V.app f T) x a y := by
  obtain ⟨p,j,k,rfl⟩ := (c.graph.image i).mp m
  obtain ⟨g,h⟩ := own_graph c it w k j
  refine ⟨g,h,?_⟩
  intro a y t
  obtain ⟨u,v,u₀,v₀,d,rfl,rfl⟩ := unpack_packet c j t
  obtain ⟨r,_,e,rfl,l⟩ := ((it.conditions _).mp k).2 _ _ d
  have r₀ := b _ _ _ j u₀ e
  have z := c.hull.pairs _ _ u₀ v₀
  have a := (c.graph_entry n r₀ z).mpr l
  rw [c.ordered z] at a
  exact ⟨_,_,own_prefix c j u₀ r₀ e,rfl,a⟩

end IU13B2.Dyadic.InternalTree.Loom
