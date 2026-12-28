import RelayUniformWindow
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

open IU11121.Hull

def uniformDigits (V : ZFCModel.{0}) (l : List Formula) (π z x y : V.obj) (β : Prop) :=
  ∃ r D P L B c H i q, ∃ s : Fin 24 → V.obj,
    realProbe V l π z x y β r D P L B c H i s ∧ gridMatch V π r H (s 4) ∧
    V.mem q D ∧ Bit V π r q B ∧ digitDecision V π r D P L q i s (probe_formula β).choose

def uniformSection (V : ZFCModel.{0}) (l : List Formula) (π z x y : V.obj) (β : Prop) :=
  ∃ U Y P L B q, ∃ s : Fin 24 → V.obj, Count V Y ∧
    finiteProbe V l z x y β U Y P L B (readWindow s) ∧ s 4 = π ∧ V.mem q B ∧
    everyReading V U P L q V.omega s (probe_formula β).choose

theorem uniformDigits.section (a : uniformDigits V l π z x y β)
    (g : Grid V π) (m : V.mem z (C V)) (v : V.mem x (C V)) (u : V.mem y (C V)) :
    uniformSection V l π z x y β := by
  obtain ⟨r,D,P,L,B,c,H,i,q,s,h,j,p,t,n⟩ := a
  obtain ⟨U,Y,d,b,k,f⟩ := h.diagram.read
  have ω := (b.omega_iff h.chart ((k.2 _).mp h.omega).1).mp h.natural
  obtain ⟨o,y'⟩ := (pairedWindow h.diagram b k f g h.chart h.omega ω h.enters m v u).mp ⟨h,j⟩
  have e := n.read b g k o.omega h.diagram.carrier h.diagram.order p h.omega h.enters
  rw [ω] at e
  exact ⟨U,Y,_,_,_,_,_,size_of_range b.list b.onto,o,y',
    (b.bit _ _ ((k.2 _).mp p).1 h.diagram.filter).mp t,e⟩

end IU13B2.Dyadic.InternalTree.Loom
