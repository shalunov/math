import RelayRunFusion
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

def routeGraph (V : ZFCModel.{0}) (g Z : V.obj) :=
  ∀ i N, V.atPair Z i N ↔ ∃ n b F, V.mem n V.omega ∧ cell V g n i b N F

theorem RouteIn.index (r : RouteIn V P L A J f π g) : ∃ Z, routeGraph V g Z := by
  obtain ⟨X,x⟩ := V.cartesian A P
  obtain ⟨Z,v⟩ := V.relate J (V.power X) (push V.omega (V.env g))
    (fun s => ∃ n b F, V.mem n (s 2) ∧ cell V (s 3) n (s 0) b (s 1) F)
    (by unfold cell tuple5 Rise.Record; int16410)
  refine ⟨Z,?_⟩
  intro i N
  constructor
  · intro e
    obtain ⟨_,_,j,k,u⟩ := v.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
    exact (v.2 _ _ j k).mp e
  rintro ⟨n,b,F,d,l⟩
  obtain ⟨j,_,_,_,_,_,_,c,h⟩ := r.sound _ _ _ _ _ d l
  refine (v.2 _ _ j ((V.laws.power_spec _ _).mpr ?_)).mpr ⟨_,_,_,d,l⟩
  intro y t
  obtain ⟨_,_,q,p,rfl⟩ := h.2.1 _ t
  exact (product_entry x _ _).mpr ⟨q,((c _).mp p).1⟩

def passes (V : ZFCModel.{0}) (g : V.obj) (G : Set V.obj) :=
  ∀ n i b N F, V.mem n V.omega → cell V g n i b N F → b ∈ G

theorem RouteIn.passes_of (r : RouteIn V P L A J f π g)
    (u : fusedAt V L f g q) (o : OrderOn V P L)
    (h : Generic (internalOrder o) G) (m : q ∈ G) : passes V g G :=
  fun _ _ _ _ _ n c => h.weaker _ m _ ⟨h.valid _ m,(r.sound _ _ _ _ _ n c).condition,(u _ _ _ _ _ n c).1⟩

theorem station.read_subset (s : station V P L A J f i b N F)
    (w : Reindex V P L k χ H A U f D forms) (o : V.Ordinal J) (j : V.mem J A)
    (c : Cut V P (V.app f J) Y) : boundedRows V A Y N ∧ boundedRows V A Y F := by
  obtain ⟨_,_,_,c',h⟩ := s.get w.pick.1.c.maps.1
  have z := cut_inside c' c (CollapseSub w.pick.1.c s.2.1 j (o.1 _ s.1))
  constructor
  · intro x e
    obtain ⟨_,_,u,t,rfl⟩ := h.2.1 _ e
    exact ⟨_,_,u,z _ t,rfl⟩
  intro x e
  obtain ⟨_,_,u,t,rfl⟩ := h.2.2.1 _ e
  exact ⟨_,_,u,z _ t,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
