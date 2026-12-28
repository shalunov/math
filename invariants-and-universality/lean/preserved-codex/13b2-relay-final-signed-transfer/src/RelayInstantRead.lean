import RelayTapeBits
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

def instantRead (V : ZFCModel.{0}) (r : GraphReader V) (J F π z x y : V.obj) (β : Prop) :=
  ∃ t a b w, V.mem t (C V) ∧ tapeBits V V.omega J r.observer F r.grid r.listing t ∧
    pointRows V r.grid r.nodes r.wires r.labels r.order r.index r.dense r.reply
      r.domain r.edges r.bits r.start t a b ∧ playsAt V r.grid r.zero t w ∧
    Pass V V.omega (C V) r.tags V.empty V.empty x y w ∧ (pairReal V π z x b ↔ β)

def moveReader (e : Inclusion V E) (r : GraphReader V) : GraphReader E :=
  ⟨e.j r.grid,e.j r.nodes,e.j r.wires,e.j r.labels,e.j r.order,e.j r.index,e.j r.dense,e.j r.reply,
    e.j r.domain,e.j r.edges,e.j r.bits,e.j r.start,e.j r.listing,e.j r.observer,e.j r.tags,e.j r.zero⟩

theorem instant_iff (M : Presentation O) (g : Generic O G) (r : GraphReader V)
    (h : ∃ K b v, runs r (checkInclusion M g) K b v) (π z x y : V.obj) (β : Prop) :
    let E := extension M g
    let e := checkInclusion M g
    codedRun M g r π z x y β ↔
      instantRead E (moveReader e r) (e.j V.omegaTwo) (filterObj M g) (e.j π) (e.j z) (e.j x) (e.j y) β := by
  intro E e
  constructor
  · rintro ⟨K,b,v,t,⟨⟨_,o,f,l,d⟩,j⟩,w,m,p,u⟩
    obtain ⟨t₀,i⟩ := (tape_input M g r t).mp w
    have z₀ := d t t₀
    exact ⟨t,E.app f t,E.app b t,E.app v t,t₀,i,
      ⟨l.2 _ t₀,z₀.1.mp m,(o.1.2 _ t₀).1,z₀.2⟩,⟨(j.1.1.2 _ t₀).1,j.2 _ t₀⟩,p,u⟩
  rintro ⟨t,a,b,v,m,i,b₀,j,p,u⟩
  obtain ⟨_,_,w,⟨o,l⟩⟩ := h
  obtain ⟨K,b',k,m₀,e₀⟩ := patch_test o m b₀
  obtain rfl := play_unique l m j
  exact ⟨K,b',w,t,⟨k,l⟩,(tape_input M g r t).mpr ⟨m,i⟩,m₀,p,e₀.symm ▸ u⟩

end IU13B2.Dyadic.InternalTree.Loom
