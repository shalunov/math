import RelayOperations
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

def splitData (V : ZFCModel.{0}) (A : V.obj) :=
  ∃ d o, V.mem d A ∧ V.mem o A ∧ V.Map d V.omega V.omega ∧ V.Map o V.omega V.omega ∧
    V.InjOn d V.omega ∧ V.InjOn o V.omega ∧
    ∀ i j, V.mem i V.omega → V.mem j V.omega → V.app d i ≠ V.app o j

theorem old_natural_map (c : Collapse V H A U f forms)
    (m : V.mem g A) (d : V.Map g V.omega V.omega) : V.mem g U := by
  have i := c.maps.1.2 _ m
  have j : V.app f g = g := by
    apply V.laws.ext
    intro z
    rw [c.graph.image m]
    have step {x} (e : V.mem x g) : V.mem x A ∧ V.app f x = x := by
      obtain ⟨a,v,rfl⟩ := d.1 _ e
      have w := (d.2 _ v).1
      have l := c.hull.pairs _ _ (c.hull.digits _ v) (c.hull.digits _ w)
      exact ⟨l,(c.ordered l).trans (congrArg₂ V.ordered (c.digit v) (c.digit w))⟩
    exact ⟨fun ⟨_,_,e,l⟩ => ((step e).2.symm.trans l) ▸ e,
      fun e => ⟨_,(step e).1,e,(step e).2⟩⟩
  exact j ▸ i.1

theorem split_up_map (e : Inclusion V E) (d : V.Map g V.omega V.omega)
    (j : V.InjOn g V.omega) :
    E.Map (e.j g) E.omega E.omega ∧ E.InjOn (e.j g) E.omega ∧
    ∀ i, V.mem i V.omega → E.app (e.j g) (e.j i) = e.j (V.app g i) := by
  have eq (i) (m : V.mem i V.omega) : E.app (e.j g) (e.j i) = e.j (V.app g i) := by
    apply E.laws.application _ _ _ ((e.graph _ _ _).mpr (d.2 _ m).2)
    intro y h
    obtain ⟨a,b,r,t,rfl⟩ := port_pair e h
    obtain rfl := e.inj _ _ t
    exact congrArg e.j (map_at d r).symm
  refine ⟨⟨?_,?_⟩,?_,eq⟩
  · intro t k
    obtain ⟨z,u,rfl⟩ := (e.members _ _).mp k
    obtain ⟨x,l,rfl⟩ := d.1 _ u
    exact ⟨_,(digit e _).mpr ⟨_,l,rfl⟩,by rw [e.ordered,eq x l]⟩
  · intro t k
    obtain ⟨x,l,rfl⟩ := (digit e _).mp k
    rw [eq x l]
    exact ⟨(digit e _).mpr ⟨_,(d.2 _ l).1,rfl⟩,(e.graph _ _ _).mpr (d.2 _ l).2⟩
  intro t u k l w
  obtain ⟨x,a,rfl⟩ := (digit e _).mp k
  obtain ⟨y,b,rfl⟩ := (digit e _).mp l
  rw [eq x a,eq y b] at w
  exact congrArg e.j (j _ _ a b (e.inj _ _ w))

theorem split_up (e : Inclusion V E) (c : Collapse V H A U f forms)
    (h : splitData V A) {X : E.obj} (z : E.sub (e.j U) X) : splitData E X := by
  obtain ⟨d,o,r,s,t,u,i,j,l⟩ := h
  obtain ⟨a,b,v⟩ := split_up_map e t i
  obtain ⟨m,n,w⟩ := split_up_map e u j
  refine ⟨_,_,z _ ((e.mem _ _).mpr (old_natural_map c r t)),
    z _ ((e.mem _ _).mpr (old_natural_map c s u)),a,m,b,n,?_⟩
  intro x y f g h
  obtain ⟨x₀,p,rfl⟩ := (digit e _).mp f
  obtain ⟨y₀,q,rfl⟩ := (digit e _).mp g
  rw [v _ p,w _ q] at h
  exact l _ _ p q (e.inj _ _ h)

end IU13B2.Dyadic.InternalTree.Loom
