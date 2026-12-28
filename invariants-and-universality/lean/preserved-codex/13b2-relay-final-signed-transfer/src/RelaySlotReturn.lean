import RelaySlotBack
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

theorem MatchedEnds.return_condition [Countable V.obj] (d : MatchedEnds V a f i j)
    (sys : System V P L T D₀ φ ψ) (c : Cut V P a Q) (b : Cut V P j R)
    (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) G)
    (e : Inclusion V E) (o : e.j V.omegaOne = E.omegaOne) (t : e.j V.omegaTwo = E.omegaTwo)
    {X q : E.obj} (w : Residual V R a G e X) (hq : graphCS E q) (l : early E q (e.j i))
    (θ : Formula) (x : V.obj) :
    ∃ p, E.mem (e.j p) X ∧ Bank13B2.Prefix V p a V.empty ∧
      (∀ y, support E q y → support E (e.j p) (E.app (e.j f) y)) ∧
      (∀ y, support E (e.j p) y → ∃ r, E.mem r (e.j i) ∧ E.app (e.j f) r = y) ∧
       ∀ y v, V.atPair p y v → slotFamily V P L T V.empty θ x y v := by
  obtain ⟨S,s,u,m⟩ := ground_roster e o t hq l
  obtain ⟨p,g,k,v,z⟩ := d.back sys c b h s u θ x
  refine ⟨p,(w _).mpr ⟨_,g,rfl⟩,k,?_,?_,z⟩
  · intro y a₀
    obtain ⟨r,i₀,rfl⟩ := m _ a₀
    have r₀ := d.small _ (s _ i₀)
    rw [map_at (lift_map e d.map) ((e.graph _ _ _).mpr (d.map.2 _ r₀).2)]
    obtain ⟨v₀,n⟩ := (v _ r₀).mpr i₀
    exact ⟨_,(e.graph _ _ _).mpr n⟩
  rintro y ⟨n,c₀⟩
  have p₀ := (b _).mp g.1
  obtain ⟨r,z',r₀,rfl,_⟩ := lifted_pair e p y n c₀ ((sys.iter.conditions _).mp p₀.1).1.1
  have u₀ := p₀.2 _ ⟨z',r₀⟩
  have n₀ : ¬ V.mem r a := fun u₁ =>
    V.laws.empty_spec _ ((k _).mpr ⟨r₀,r,z',rfl,u₁⟩)
  obtain ⟨m,m₀,rfl⟩ := d.toOffset.onto (d.long _ u₀) n₀
  exact ⟨_,(e.mem _ _).mpr ((d.exactSlots _ m₀).mp u₀),
    map_at (lift_map e d.map) ((e.graph _ _ _).mpr (d.map.2 _ m₀).2)⟩

end IU13B2.Dyadic.InternalTree.Loom
