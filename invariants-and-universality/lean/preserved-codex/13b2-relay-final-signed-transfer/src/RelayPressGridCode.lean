import RelayPressAmong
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

open IU13B1.Reflection

def gridBits (V : ZFCModel.{0}) (π d t : V.obj) :=
  ∀ i j n k, V.mem i V.omega → V.mem j V.omega → V.mem n V.omega → V.mem k V.omega →
    Address V π i j n → (Bit V π t n k ↔ Address V d i j k)

theorem gridBits.write (d : Grid V π) (f : V.obj) :
    ∃ t, V.mem t (C V) ∧ gridBits V π f t := by
  obtain ⟨t,h⟩ := V.cut V.omega (push π (V.env f))
    (fun s => ∃ i j n k, Address V (s 1) n k (s 0) ∧
      Address V (s 1) i j n ∧ Address V (s 2) i j k)
    (by unfold Address; int16410)
  refine ⟨t,(V.laws.power_spec _ _).mpr (fun _ u => ((h _).mp u).1),?_⟩
  intro i j n k _ _ m l a
  constructor
  · rintro ⟨u,e,z⟩
    obtain ⟨_,i',j',n',k',x,y,p⟩ := (h _).mp e
    obtain ⟨rfl,rfl⟩ := d.unique z x
    obtain ⟨rfl,rfl⟩ := d.unique a y
    exact p
  intro r
  obtain ⟨u,g,b⟩ := d.total m l
  exact ⟨_,(h _).mpr ⟨g,i,j,n,k,b,a,r⟩,b⟩

theorem gridBits.unique (d : Grid V π) (p : Grid V f) (q : Grid V g)
    (u : gridBits V π f t) (v : gridBits V π g t) : f = g := by
  have sub (f g) (p : Grid V f) (u : gridBits V π f t) (v : gridBits V π g t) : V.sub f g := by
    intro x h
    obtain ⟨T,b,m,_⟩ := p
    obtain ⟨a,l,rfl⟩ := m.1 _ h
    have w := (m.2 _ l).1
    obtain ⟨i,j,y,z,rfl⟩ := (b _).mp l
    obtain ⟨n,e,a⟩ := d.total y z
    exact address_iff.mp ((v _ _ _ _ y z e w a).mp ((u _ _ _ _ y z e w a).mpr (address_iff.mpr h)))
  exact V.laws.ext _ _ (fun x => ⟨sub f g p u v x,sub g f q v u x⟩)

theorem gridBits.above (e : Inclusion V E) (m : gridBits V π d t) :
    gridBits E (e.j π) (e.j d) (e.j t) := by
  simp only [gridBits,←e.natural,oldAll4,old_bit,old_address]
  exact m

end IU13B2.Dyadic.InternalTree.Loom
