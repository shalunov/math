import RelayPatternRecover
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

variable {r : GraphReader V} {a : Plate V}

def panelDigits (V : ZFCModel.{0}) (l checks : List Formula) (a : Plate V)
    (π z x y : V.obj) (β : Prop) :=
  ∃ r D P L B c H i q, ∃ s : Fin 24 → V.obj,
    realProbe V (decidingLaws l) π z x y β r D P L B c H i s ∧ gridMatch V π r H (s 4) ∧
    V.mem q D ∧ Bit V π r q B ∧ digitDecision V π r D P L q i s (probe_formula β).choose ∧
    matchesPanel V checks π a r D P L s

def fixedPanel (V : ZFCModel.{0}) (l checks : List Formula) (S P L : V.obj)
    (r₀ : Nat → V.obj) (π z x y : V.obj) (β : Prop) :=
  ∃ U Y Q R B q, ∃ s : Fin 24 → V.obj,
    Count V Y ∧ finiteProbe V (decidingLaws l) z x y β U Y Q R B (readWindow s) ∧
    s 4 = π ∧ V.mem q B ∧ everyReading V U Q R q V.omega s (probe_formula β).choose ∧
    V.sub S U ∧ agreesOn V checks S U P L Q R r₀ (readWindow s)

theorem panelDigits.decode (h : signedPanel V forms π S P L r₀ a)
    (t : V.isTrans S) (b : panelDigits V l forms a π z x y β)
    (g : Grid V π) (m : V.mem z (C V)) (v : V.mem x (C V)) (u : V.mem y (C V)) :
    fixedPanel V l forms S P L r₀ π z x y β := by
  obtain ⟨r',D,Q,R,B,c,H,i,q,s,p,j,w,f,o,match'⟩ := b
  obtain ⟨U,Y,d,z',k,e⟩ := p.diagram.read
  have n := (V.laws.power_spec _ _).mp p.diagram.column.1
  have ω := (z'.omega_iff p.chart (n _ p.omega)).mp p.natural
  obtain ⟨x₀,y₀⟩ := (pairedWindow p.diagram z' k e g p.chart p.omega ω p.enters m v u).mp ⟨p,j⟩
  have l₀ := o.read z' g k x₀.omega p.diagram.carrier p.diagram.order w p.omega p.enters
  rw [ω] at l₀
  exact ⟨U,Y,_,_,_,_,_,size_of_range z'.list z'.onto,x₀,y₀,(z'.bit _ _ (n _ w) p.diagram.filter).mp f,
    l₀,h.read t z' k (n _ p.diagram.carrier) (n _ p.diagram.order) (fun i => n _ (p.enters i)) match'⟩

end IU13B2.Dyadic.InternalTree.Loom
