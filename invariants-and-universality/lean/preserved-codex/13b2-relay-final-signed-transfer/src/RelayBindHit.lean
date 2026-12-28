import RelayBindFuse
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


theorem GateRoute.commonIndex (r : GateRoute V P L U B R Z S δ π g)
    (n₀ : V.mem n V.omega) (m₀ : V.mem m V.omega) :
    ∃ l i b N F, V.mem l V.omega ∧ V.sub n l ∧ V.sub m l ∧ cell V g l i b N F := by
  have h : ∃ l, V.mem l V.omega ∧ V.sub n l ∧ V.sub m l := by
    rcases V.omega_ord.2.2 _ _ n₀ m₀ with rfl|k|k
    · exact ⟨_,m₀,refl _,refl _⟩
    · exact ⟨_,m₀,V.omega_ord.2.1 _ m₀ _ k,refl _⟩
    exact ⟨_,n₀,refl _,V.omega_ord.2.1 _ n₀ _ k⟩
  obtain ⟨x,y,d,e⟩ := h
  obtain ⟨_,_,_,_,v⟩ := r.total _ y
  exact ⟨_,_,_,_,_,y,d,e,v⟩

theorem GateRoute.working (r : GateRoute V P L U B R Z S δ π g)
    (o : OrderOn V P L) (h : Generic (internalOrder o) G) (z : Loom.passes V g G)
    (m : V.mem n V.omega) (k : cell V g n i b N F) :
    agenda V B U F G := by
  obtain ⟨A,u⟩ := cut_exists V B i
  exact (r.now o h z m k u).1.2.1

theorem GateRoute.hit [Countable V.obj] (r : GateRoute V P L U B R Z S δ π g)
    (it : Iteration V P L T D₀) (h : OrderOn V B R) (sub : V.sub δ V.omegaTwo)
    (o : OrderOn V P L) (y : Generic (internalOrder o) G) (z : Loom.passes V g G)
    (on' : V.Onto π V.omega U) : SelectedRows V U B R (runningRows V g G) := by
  constructor
  · rintro p ⟨_,_,_,_,_,m,c,b⟩
    obtain ⟨_,d,_,_,u⟩ := r.working o y z m c
    rwa [u _ b]
  · rintro p ⟨_,_,_,_,_,m,c,b⟩ q ⟨_,_,_,_,_,m',c',b'⟩
    obtain ⟨_,_,_,_,_,l,t,u,d⟩ := r.commonIndex m m'
    obtain ⟨_,_,_,w,_⟩ := r.working o y z l d
    have a := z _ _ _ _ _ l d
    have j := r.coherent it h sub m l t c d
    have k := r.coherent it h sub m' l u c' d
    exact ⟨_,⟨_,_,_,_,_,l,d,w⟩,(j.2.2.2 o G y a _ w).2 _ b,(k.2.2.2 o G y a _ w).2 _ b'⟩
  intro D d u
  obtain ⟨n,n₀,v⟩ := on' _ d
  obtain ⟨_,_,_,_,t⟩ := r.total _ n₀
  obtain ⟨_,_,_,_,b,_,_,m⟩ := r.move _ _ _ _ _ n₀ t
  rw [v] at m
  have m₀ := V.laws.infinity.1.2 _ n₀
  obtain ⟨_,_,s,p,_⟩ := r.working o y z m₀ b
  exact ⟨_,⟨_,_,_,_,_,m₀,b,p⟩,s,(m u o G y (z _ _ _ _ _ m₀ b) _ p).1⟩

end IU13B2.Dyadic.InternalTree.Loom
