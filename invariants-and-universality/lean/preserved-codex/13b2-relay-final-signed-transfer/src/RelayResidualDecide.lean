import RelayResidualEvent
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

theorem residual_refine (it : Iteration V P L T D₀) (j : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (M : Presentation (internalOrder (cut_order it.orderOn c)))
    (h : Generic (internalOrder (cut_order it.orderOn c)) I)
    (m : InFibre V P a I p)
    (n : (extension M h).mem ((checkInclusion M h).j p) (h.name τ)) :
    ∃ r, V.mem r P ∧ V.atPair L r p ∧ residualHit V P Q L M.carrier M.edges τ r := by
  obtain ⟨p₀,q,q₀,v⟩ := m
  obtain ⟨x,t,t₀,d,b⟩ := (h.members (check M h p) τ).mp n
  obtain ⟨u,k⟩ := labels_total V M.carrier p
  obtain ⟨y,y₀,f⟩ := h.name_eq.mp (b.trans (check_eq M h k))
  obtain ⟨z,z₀,z₁,z₂⟩ := h.directed _ t₀ _ y₀
  obtain ⟨s,s₀,s₁,s₂⟩ := h.directed _ z₀ _ q₀
  have v₁ := s₁.trans z₁
  have v₂ := s₁.trans z₂
  obtain ⟨i,l⟩ := (c _).mp (h.valid _ s₀)
  obtain ⟨r,m,a',w⟩ := (it.projections.restrict _ j _ _ p₀ v).2.2.2 _ i l s₂.2.2
  refine ⟨r,m,a',p,t,y,x,u,p₀,h.valid _ t₀,h.valid _ y₀,a',?_,?_,d,k,(match_iff M (h.valid _ y₀)).mpr f⟩
  · exact it.transitive _ _ _ m i ((c _).mp (h.valid _ t₀)).1 w v₁.2.2
  exact it.transitive _ _ _ m i ((c _).mp (h.valid _ y₀)).1 w v₂.2.2

theorem residual_meet (it : Iteration V P L T D₀) (j : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (M : Presentation (internalOrder (cut_order it.orderOn c)))
    (g : Generic (internalOrder it.orderOn) G)
    (h : Generic (internalOrder (cut_order it.orderOn c)) (segment V G Q))
    {X B : (extension M h).obj} (w : Residual V P a (segment V G Q) (checkInclusion M h) X)
    (d : DenseOn (extension M h) X ((checkInclusion M h).j L) B) :
    ∃ p ∈ G, (extension M h).mem ((checkInclusion M h).j p) B := by
  obtain ⟨τ,rfl⟩ := as_name h B
  obtain ⟨H,k⟩ := residual_event V P Q L M.carrier M.edges τ
  obtain ⟨r,i,u|v⟩ := g.ground H
  · exact residual_enter it c M g h i ((k _).mp u).2
  obtain ⟨q,b⟩ := prefix_exists V r a
  have y := at_prefix it ((meeting_iff _).mp g) j c i b
  obtain ⟨x,l,n⟩ := d.2 _ ((w.old _).mpr ⟨g.valid _ i,q,y,b⟩)
  obtain ⟨p,m,rfl⟩ := (w x).mp (d.1 _ l)
  obtain ⟨z,z₀,t,a'⟩ := residual_refine it j c M h m l
  exact (v z ⟨z₀,g.valid _ i,it.transitive _ _ _ z₀ m.1 (g.valid _ i) t
    (((checkInclusion M h).graph _ _ _).mp n)⟩ ((k _).mpr ⟨z₀,a'⟩)).elim

end IU13B2.Dyadic.InternalTree.Loom
