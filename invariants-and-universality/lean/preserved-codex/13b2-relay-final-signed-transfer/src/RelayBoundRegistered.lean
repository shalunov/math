import RelayBoundDeck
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

def registered (V : ZFCModel.{0}) (π z : V.obj) :=
  ∃ L K i, savedGraph V V.omega π z V.empty V.one V.two L K i

theorem registered_move (e : Inclusion V E) (d : Grid V π) :
    registered V π z ↔ registered E (e.j π) (e.j z) := by
  constructor
  · rintro ⟨L,K,i,h⟩
    obtain ⟨a,_,_,w⟩ := saved_iff.mp h
    have t := w.up e
    rw [e.natural] at t
    exact ⟨_,_,_,saved_iff.mpr ⟨deck_up d a e,_,_,t⟩⟩
  rintro ⟨_,_,_,w⟩
  obtain ⟨L,K,i,_,_,_,h⟩ := graph_down e d w
  exact ⟨L,K,i,h⟩

theorem registered.restore (m : registered V π z)
    (h : deck V V.omega π z V.empty V.one V.two L K i) :
    savedGraph V V.omega π z V.empty V.one V.two L K i := by
  obtain ⟨u,v,k,a⟩ := m
  obtain ⟨rfl,rfl,rfl⟩ := same_deck h a.1
  exact a

theorem settled_pair (a : savedGraph V V.omega π z V.empty V.one V.two L K i)
    (m : V.mem t (C V)) (b : JoinBits V π x y t) (s : Settled V V.omega L K t V.omega F) :
    pairReal V π z x y ↔ V.mem i F := by
  obtain ⟨h,_,_,w⟩ := saved_iff.mp a
  constructor
  · rintro ⟨_,_,_,d,u,_,e,D,B,f,i',j⟩
    obtain ⟨rfl,rfl,rfl⟩ := same_deck h d.1
    have r : u = t := V.laws.ext _ _ (fun n => (e n).trans (b n).symm)
    subst u
    exact (together w f s i' h.2.2.1).mp j
  exact fun j => ⟨_,_,_,a,t,m,b,_,_,s,h.2.2.1,j⟩

def checkedSign (V : ZFCModel.{0}) (o a b c π z x y : V.obj) (mode β : Prop) :=
  open Classical in if mode then
    ∃ L K i t F, deck V o π z a b c L K i ∧ V.mem t (V.power o) ∧
      splitTape V π a b x y t ∧ Settled V o L K t o F ∧ (V.mem i F ↔ β)
  else ¬β

end IU13B2.Dyadic.InternalTree.Loom
