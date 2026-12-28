import RelaySlotOut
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

def readsSlots (it : Iteration V P L T D₀)
    (request : (E : ZFCModel.{0}) → E.obj → E.obj → Prop) (x q : V.obj) :=
  ∀ a w, V.atPair q a w → ∀ Q, ∀ c : Cut V P a Q,
    ∀ M : Presentation (internalOrder (cut_order it.orderOn c)),
    ∀ {G : Set V.obj}, ∀ g : Generic (internalOrder (cut_order it.orderOn c)) G,
      let E := extension M g
      let h := E.ordered (g.name x) ((checkInclusion M g).j a)
      permitted V T a G w ∧ ((∃ v, permitted V T a G v ∧ request E h (g.name v)) →
        request E h (g.name w))

theorem reads_slots (it : Iteration V P L T D₀) (u : V.mem q P)
    {request : (E : ZFCModel.{0}) → E.obj → E.obj → Prop} (t₀ : Parametric request)
    (z : ∀ a w, V.atPair q a w → slotFamily V P L T V.empty (Classical.choose t₀) x a w) :
    readsSlots it request x q := by
  obtain ⟨_,_,B,b,_,m⟩ := ((it.conditions _).mp u).1
  intro a w k Q c M G g
  exact slot_result it t₀ (z _ _ k) (b _ (m _ ⟨w,k⟩)) c M g

theorem two_directions [Countable V.obj] [Countable E.obj] (d : MatchedEnds V a f i j)
    (sys : System V P L T D₀ φ ψ) (c : Cut V P a Q) (b : Cut V P j R)
    (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) G)
    (e : Inclusion V E) (o : e.j V.omegaOne = E.omegaOne) (t : e.j V.omegaTwo = E.omegaTwo)
    {X P' L' T' D' Q' : E.obj} {φ' ψ' : Formula}
    (w : Residual V R a G e X) (fresh : System E P' L' T' D' φ' ψ') (l : Cut E P' (e.j i) Q')
    {toward back : (E : ZFCModel.{0}) → E.obj → E.obj → Prop}
    (r : Parametric toward) (r' : Parametric back) :
    (∀ x p, E.mem p X → ∃ q, E.mem q Q' ∧ readsSlots fresh.iter toward x q ∧
      ∀ y, support E q y ↔ E.mem y E.omegaTwo ∧ support E p (E.app (e.j f) y)) ∧
    (∀ x q, E.mem q Q' → ∃ p, E.mem (e.j p) X ∧ readsSlots sys.iter back x p ∧
      Bank13B2.Prefix V p a V.empty ∧
      (∀ y, support E q y → support E (e.j p) (E.app (e.j f) y)) ∧
      (∀ y, support E (e.j p) y → ∃ a', E.mem a' (e.j i) ∧ E.app (e.j f) a' = y)) := by
  constructor
  · intro x p m
    obtain ⟨p,p₀,rfl⟩ := (w _).mp m
    obtain ⟨u,v⟩ := (b _).mp p₀.1
    have gr := ((sys.iter.conditions _).mp u).1
    have ey : early E (e.j p) (e.j j) := by
      rintro y ⟨z,k⟩
      obtain ⟨y',z',k',rfl,_⟩ := lifted_pair e p y z k gr.1
      exact (e.mem _ _).mpr (v _ ⟨_,k'⟩)
    obtain ⟨q,q₀,s,n⟩ := (d.above e t).outward fresh l (lift_support e t gr) ey
      (Classical.choose r) x
    exact ⟨q,q₀,reads_slots fresh.iter ((l _).mp q₀).1 r n,s⟩
  intro x q m
  obtain ⟨u,v⟩ := (l _).mp m
  obtain ⟨p,p₀,y,en,k,z⟩ := d.return_condition sys c b h e o t w
    ((fresh.iter.conditions _).mp u).1 v (Classical.choose r') x
  obtain ⟨p',p₁,eq⟩ := (w _).mp p₀
  obtain rfl := e.inj _ _ eq
  exact ⟨_,p₀,reads_slots sys.iter ((b _).mp p₁.1).1 r' z,y,en,k⟩

end IU13B2.Dyadic.InternalTree.Loom
