import ShuttleOrder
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

theorem own_local (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownDense ∈ forms) (p : V.mem P A) (l : V.mem L A) :
    LocalFilter V (V.app f P) (V.app f L) U (ownFilter V A f G) ↔
    LocalFilter V P L A (Reading.Trace V A G) := by
  constructor
  · intro z
    refine ⟨fun x m => ⟨m.1,(c.reflects m.1 p).mp (z.inside _ ((own_iff c m.1).mpr m.2)).2⟩,
      ?_,?_,?_,?_⟩
    · obtain ⟨_,x,i,j,_⟩ := z.inhabited
      exact ⟨x,i,j⟩
    · intro x m y k b d
      exact ⟨k,(own_iff c k).mp (z.weak _ ((own_iff c m.1).mpr m.2) _ (c.maps.1.2 _ k).1
        ((c.reflects k p).mpr b) ((c.graph_entry l m.1 k).mpr d))⟩
    · intro x m y k
      obtain ⟨_,⟨b,i,j,rfl⟩,v,w⟩ := z.directed _ ((own_iff c m.1).mpr m.2)
        _ ((own_iff c k.1).mpr k.2)
      exact ⟨b,⟨i,j⟩,(c.graph_entry l i m.1).mp v,(c.graph_entry l i k.1).mp w⟩
    intro D d t
    obtain ⟨b,i,j,v⟩ := (own_hits c h a p l).mp z.meets _ d t
    exact ⟨b,⟨j,i⟩,j,v⟩
  intro z
  refine ⟨?_,?_,?_,?_,(own_hits c h a p l).mpr ?_⟩
  · rintro _ ⟨x,i,j,rfl⟩
    exact ⟨(c.maps.1.2 _ i).1,(c.reflects i p).mpr (z.inside _ ⟨i,j⟩).2⟩
  · obtain ⟨x,i,j⟩ := z.inhabited
    exact ⟨_,(own_iff c i).mpr j⟩
  · rintro _ ⟨x,i,j,rfl⟩ y _ b d
    obtain ⟨v,q,k,rfl⟩ := (c.graph.image p).mp b
    exact (own_iff c q).mpr (z.weak _ ⟨i,j⟩ _ q k ((c.graph_entry l i q).mp d)).2
  · rintro _ ⟨x,i,j,rfl⟩ _ ⟨y,k,m,rfl⟩
    obtain ⟨b,⟨b₀,b₁⟩,v,w⟩ := z.directed _ ⟨i,j⟩ _ ⟨k,m⟩
    exact ⟨_,(own_iff c b₀).mpr b₁,(c.graph_entry l b₀ i).mpr v,(c.graph_entry l b₀ k).mpr w⟩
  intro D d t
  obtain ⟨b,i,j,v⟩ := z.meets _ d t
  exact ⟨b,i.2,j,v⟩

end IU13B2.Dyadic.InternalTree.Loom
