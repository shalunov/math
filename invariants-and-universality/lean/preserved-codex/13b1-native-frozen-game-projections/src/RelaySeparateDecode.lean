import RelaySeparateRun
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

theorem unpair_rows (a : V.Product U X A) (m : V.Map b V.omega A) :
    ∃ i g, V.Map i V.omega U ∧ V.Map g V.omega X ∧
      ∀ n, V.mem n V.omega → V.app b n = V.ordered (V.app i n) (V.app g n) := by
  obtain ⟨_,r⟩ := V.relate V.omega U (V.env b)
    (fun s => ∃ t z, V.atPair (s 2) (s 0) t ∧ t = V.ordered (s 1) z) (by int16410)
  change V.Rel V.omega U _ (fun n i => ∃ t z, V.atPair b n t ∧ t = V.ordered i z) at r
  obtain ⟨i,u,e⟩ := select r (by
    intro n v
    obtain ⟨_,_,h,_,p⟩ := (a _).mp (m.2 _ v).1
    exact ⟨_,h,_,_,(m.2 _ v).2,p⟩)
  obtain ⟨_,s⟩ := V.relate V.omega X (push b (V.env i))
    (fun s => ∃ t z, V.atPair (s 2) (s 0) t ∧ V.atPair (s 3) (s 0) z ∧ t = V.ordered z (s 1))
    (by int16410)
  change V.Rel V.omega X _ (fun n x => ∃ t z, V.atPair b n t ∧ V.atPair i n z ∧ t = V.ordered z x) at s
  obtain ⟨g,d,w⟩ := select s (by
    intro n v
    obtain ⟨t,z,p,q⟩ := e _ v
    have c : V.mem t A := (map_at m p) ▸ (m.2 _ v).1
    exact ⟨z,((product_entry a _ _).mp (q ▸ c)).2,_,_,p,(u.2 _ v).2,q⟩)
  refine ⟨i,g,u,d,?_⟩
  intro n v
  obtain ⟨_,_,p,q,c⟩ := w _ v
  rwa [map_at m p,map_at u q]

theorem tighten.read (h : tighten V π f n p q) (e : p = V.ordered i U) (w : q = V.ordered j X) :
    V.sub X U ∧ (∀ x, V.mem x X → ∃ t, V.atPair f x t ∧ Bit V π t i j) ∧
    ∀ x y, V.mem x X → V.mem y X → (V.mem n x ↔ V.mem n y) := by
  obtain ⟨_,_,_,_,r,t,l⟩ := h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans r)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (w.symm.trans t)
  exact l

theorem linked.read (h : linked V V.omega π S f g p q) (e : p = V.ordered i U) (w : q = V.ordered j X) :
    tangled V S U X := by
  obtain ⟨_,_,_,_,r,t,_,_,l⟩ := h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans r)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (w.symm.trans t)
  exact l

end IU13B2.Dyadic.InternalTree.Loom
