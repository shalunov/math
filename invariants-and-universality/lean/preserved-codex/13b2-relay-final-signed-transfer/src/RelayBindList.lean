import RelayBindMove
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


def gateList (V : ZFCModel.{0}) (Ω P L U B R Z S δ x : V.obj) :=
  ∃ n i b N F, tuple5 V x n i b N F ∧ V.mem n Ω ∧ gate V Ω P L U B R Z S δ i b N F

def gatePair (V : ZFCModel.{0}) (P L B R δ w x y : V.obj) :=
  ∃ n m i b N F j q K H d, tuple5 V x n i b N F ∧ tuple5 V y m j q K H ∧
    m = V.succ n ∧ V.atPair w n d ∧ gateStep V P L B R i b N F j q K H ∧ punctual V P L B R δ d j q H

theorem dGateList [Countable V.obj] (Ω P L U B R Z S δ x : Nat) :
    V.D (fun s => gateList V (s Ω) (s P) (s L) (s U) (s B) (s R) (s Z) (s S) (s δ) (s x)) := by
  unfold gateList
  repeat first | apply dGate | apply dTuple5 | apply D.some | apply D.atom | apply D.both

theorem dGatePair [Countable V.obj] (P L B R δ w x y : Nat) :
    V.D (fun s => gatePair V (s P) (s L) (s B) (s R) (s δ) (s w) (s x) (s y)) := by
  unfold gatePair
  repeat first | apply dGateStep | apply dPunctual | apply dTuple5 | apply D.atPair | apply D.succEq | apply D.both | apply D.some

theorem gate_pool (V : ZFCModel.{0}) [Countable V.obj] (P L U B R Z S δ : V.obj) :
    ∃ A, ∀ x, V.mem x A ↔ gateList V V.omega P L U B R Z S δ x := by
  obtain ⟨D,d⟩ := V.cartesian B P
  obtain ⟨E,e⟩ := V.cartesian (V.power D) (V.power D)
  obtain ⟨Y,u⟩ := V.cartesian P E
  obtain ⟨T,t⟩ := V.cartesian δ Y
  obtain ⟨K,k⟩ := V.cartesian V.omega T
  obtain ⟨A,r⟩ := V.cut K (push V.omega (push P (push L (push U (push B (push R
    (push Z (push S (V.env δ)))))))))
    (fun s => gateList V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0))
    (by apply dGateList)
  refine ⟨A,fun x => (r x).trans ⟨fun z => z.2,fun z => ⟨?_,z⟩⟩⟩
  obtain ⟨_,_,_,_,_,⟨_,⟨_,_,rfl,rfl,rfl⟩,rfl⟩,m,i,_,X,_,c,g⟩ := z
  have hit {Z} (h : boundedRows V B X Z) : V.mem Z (V.power D) := by
    apply (V.laws.power_spec _ _).mpr
    intro b b₀
    obtain ⟨_,_,w,y,rfl⟩ := h _ b₀
    exact (product_entry d _ _).mpr ⟨w,((c _).mp y).1⟩
  exact (product_entry k _ _).mpr ⟨m,(product_entry t _ _).mpr ⟨i,
    (product_entry u _ _).mpr ⟨((c _).mp g.1).1,(product_entry e _ _).mpr ⟨hit g.2.1,hit g.2.2.1⟩⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
