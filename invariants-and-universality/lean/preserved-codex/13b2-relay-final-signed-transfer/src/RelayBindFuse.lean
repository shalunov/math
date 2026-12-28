import RelayBindChain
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


def sewn (V : ZFCModel.{0}) (L g q : V.obj) :=
  ∀ n i b N F, V.mem n V.omega → cell V g n i b N F →
    V.atPair L q b ∧ Bank13B2.Prefix V q i b

theorem GateRoute.fuse [Countable V.obj] (r : GateRoute V P L U B R Z S δ π g)
    (it : Iteration V P L T D₀) (h : OrderOn V B R) (sub : V.sub δ V.omegaTwo)
    (o : V.Ordinal δ) (c : Cut V P δ Y) : ∃ q, V.mem q Y ∧ sewn V L g q := by
  obtain ⟨u,v,a,d⟩ := r.chain it h sub
  obtain ⟨q,b,t,p,l⟩ := Rise.fusion it a
  refine ⟨q,(c _).mpr ⟨b,?_⟩,?_⟩
  · rintro x ⟨_,w⟩
    obtain ⟨n,n₀,i,_⟩ := (thread_at t).mp w
    obtain ⟨_,_,_,_,k⟩ := r.total _ n₀
    rw [(d _ _ _ _ _ n₀ k).1] at i
    exact o.1 _ (r.sound _ _ _ _ _ n₀ k).1 _ i
  intro n i b' N F n₀ k
  obtain ⟨e,h'⟩ := d _ _ _ _ _ n₀ k
  have z := (r.sound _ _ _ _ _ n₀ k).condition
  have a₀ := (l _ b).mp (it.orderOn.refl _ b) _ n₀
  have a₁ := p _ n₀ b'
  rw [h'] at a₀
  rw [e,h'] at a₁
  exact ⟨a₀,a₁.mpr (earlier_prefix it z.1 z.2)⟩

theorem GateRoute.passes (r : GateRoute V P L U B R Z S δ π g)
    (o : OrderOn V P L) (s : sewn V L g q) (h : Generic (internalOrder o) G) (m : q ∈ G) :
    Loom.passes V g G := by
  intro n i b N F n₀ k
  exact h.weaker _ m _ ⟨h.valid _ m,(r.sound _ _ _ _ _ n₀ k).condition.1,(s _ _ _ _ _ n₀ k).1⟩

def runningRows (V : ZFCModel.{0}) (g : V.obj) (G : Set V.obj) :=
  {p | ∃ n i b N F, V.mem n V.omega ∧ cell V g n i b N F ∧ p ∈ projectedHit V F G}

theorem GateRoute.now (r : GateRoute V P L U B R Z S δ π g)
    (o : OrderOn V P L) (h : Generic (internalOrder o) G) (z : Loom.passes V g G)
    (m : V.mem n V.omega) (k : cell V g n i b N F) (u : Cut V B i A) :
    nowAt V V.omega U B R Z S i A N F G := by
  obtain ⟨_,_,_,u',_,w⟩ := r.sound _ _ _ _ _ m k
  obtain rfl := cut_unique u u'
  exact w.2.2.2 o G h (z _ _ _ _ _ m k)

end IU13B2.Dyadic.InternalTree.Loom
