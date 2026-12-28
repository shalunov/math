import RelayObservedWeaken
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

theorem actual_initial (sys : System V P L T D₀ φ ψ)
    (g : Generic (internalOrder sys.iter.orderOn) G) (c : Cut V P i R) (o : V.Ordinal i)
    (b : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G R))
    (k : Visible e G₀ (segment V G R)) : Actual e R i G₀ (segment V G R) :=
  ⟨o,fun _ m => ((c _).mp m).2,k,fun _ m => m.2,fun _ m =>
    (accepts_initial sys g c o b k m).trans ⟨fun t => ⟨t,m⟩,fun t => t.1⟩⟩

theorem visible_old (u : Inclusion V E) (l : Inclusion E W₀)
    {Z : W₀.obj} (m : Visible l Z (imageFilter u G)) :
    Visible (nestedInclusion u l) Z G := by
  intro y
  refine (m _).trans ?_
  constructor
  · rintro ⟨_,⟨p,i,rfl⟩,rfl⟩
    exact ⟨p,i,rfl⟩
  rintro ⟨p,i,rfl⟩
  exact ⟨_,⟨p,i,rfl⟩,rfl⟩

theorem actual_old (sys : System V P L T D₀ φ ψ)
    (g : Generic (internalOrder sys.iter.orderOn) G) (c : Cut V P i R) (o : V.Ordinal i)
    (b : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G R))
    (u : Inclusion V E) (l : Inclusion E W₀)
    {Z : W₀.obj} {X : E.obj} (k : Visible l Z (imageFilter u (segment V G R)))
    (w : Residual V R a I u X)
    (h : ∀ p ∈ segment V G R, E.mem (u.j p) X) :
    Actual l X (u.j i) Z (imageFilter u (segment V G R)) := by
  have r := actual_initial sys g c o b (visible_old u l k)
  refine ⟨ordinal_up u o,?_,k,?_,?_⟩
  · intro x m
    obtain ⟨p,p₀,rfl⟩ := (w _).mp m
    exact (early_image u).mpr (r.caps _ p₀.1)
  · rintro _ ⟨_,j,rfl⟩
    exact h _ j
  intro x m
  obtain ⟨p,p₀,rfl⟩ := (w _).mp m
  exact (r.test _ p₀.1).trans (image_entry u _ _).symm

theorem old_inactive (r : Cut V P j R) (u : Inclusion V E) (l : Inclusion E W₀)
    {Z : W₀.obj} {X B p : E.obj} (w : Residual V R a (segment V G Q) u X)
    (m : Actual l X (u.j j) Z (imageFilter u G))
    (k : ∀ z, V.mem z j → ¬ support E B (u.j z) → V.mem z a)
    (t : E.mem p X) : passive l B p Z := by
  obtain ⟨p,⟨p₀,q,y,h⟩,rfl⟩ := (w _).mp t
  rintro x v n miss
  obtain ⟨x',v',b,rfl,rfl⟩ := old_entries u n
  have s := k x' (((r _).mp p₀).2 _ ⟨_,b⟩) miss
  exact m.slot ((image_entry u _ q).mpr y.1) ((u.graph _ _ _).mpr ((restrict_pair h _ _).mpr ⟨b,s⟩))

end IU13B2.Dyadic.InternalTree.Loom
