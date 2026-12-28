import RelayRunStep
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

def tuple5 (V : ZFCModel.{0}) (x n i b N F : V.obj) :=
  ∃ z, Rise.Record V x n i b z ∧ z = V.ordered N F

theorem tuple_unique (u : tuple5 V x n i b N F) (v : tuple5 V x m j q K B) :
    n = m ∧ i = j ∧ b = q ∧ N = K ∧ F = B := by
  obtain ⟨_,u',rfl⟩ := u
  obtain ⟨_,v',rfl⟩ := v
  obtain ⟨rfl,rfl,rfl,c⟩ := record_uniq u' v'
  exact ⟨rfl,rfl,rfl,ordered_inj (M := V) c⟩

def listedHere (V : ZFCModel.{0}) (P L A J f W x : V.obj) :=
  ∃ n i b N F, tuple5 V x n i b N F ∧ V.mem n W ∧ station V P L A J f i b N F

def passing (V : ZFCModel.{0}) (P L J f w x y : V.obj) :=
  ∃ n m i b N F j q K B d, tuple5 V x n i b N F ∧ tuple5 V y m j q K B ∧
    m = V.succ n ∧ V.atPair w n d ∧ through V P L f i b N F j q K B ∧ onTime V P L J d j q B

theorem dTuple5 (V : ZFCModel.{0}) (x n i b N F : Nat) :
    V.D (fun s => tuple5 V (s x) (s n) (s i) (s b) (s N) (s F)) := by
  unfold tuple5 Rise.Record
  int16410

theorem dListed (V : ZFCModel.{0}) [Countable V.obj] (P L A J f W x : Nat) :
    V.D (fun s => listedHere V (s P) (s L) (s A) (s J) (s f) (s W) (s x)) := by
  unfold listedHere
  repeat first | apply dStation | apply dTuple5 | apply D.some | apply D.atom | apply D.both

theorem dPassing (V : ZFCModel.{0}) [Countable V.obj] (P L J f w x y : Nat) :
    V.D (fun s => passing V (s P) (s L) (s J) (s f) (s w) (s x) (s y)) := by
  unfold passing
  repeat first | apply dThrough | apply dOnTime | apply dTuple5 | apply D.atPair | apply D.succEq | apply D.both | apply D.some

theorem run_book (V : ZFCModel.{0}) [Countable V.obj] (P L A J f : V.obj) :
    ∃ S, ∀ x, V.mem x S ↔ listedHere V P L A J f V.omega x := by
  obtain ⟨D,d⟩ := V.cartesian A P
  obtain ⟨E,e⟩ := V.cartesian (V.power D) (V.power D)
  obtain ⟨U,u⟩ := V.cartesian P E
  obtain ⟨T,t⟩ := V.cartesian J U
  obtain ⟨K,k⟩ := V.cartesian V.omega T
  obtain ⟨S,r⟩ := V.cut K (push P (push L (push A (push J (push f (V.env V.omega))))))
    (fun s => listedHere V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0)) (by apply dListed)
  refine ⟨S,fun x => (r x).trans ⟨fun z => z.2,fun z => ⟨?_,z⟩⟩⟩
  obtain ⟨_,_,_,_,_,⟨_,⟨_,_,rfl,rfl,rfl⟩,rfl⟩,m,i,_,_,_,X,_,_,c,g⟩ := z
  have hit {Z} (h : boundedRows V A X Z) : V.mem Z (V.power D) := by
    apply (V.laws.power_spec _ _).mpr
    intro b b₀
    obtain ⟨_,_,w,y,rfl⟩ := h _ b₀
    exact (product_entry d _ _).mpr ⟨w,((c _).mp y).1⟩
  exact (product_entry k _ _).mpr ⟨m,(product_entry t _ _).mpr ⟨i,
    (product_entry u _ _).mpr ⟨((c _).mp g.1).1,(product_entry e _ _).mpr ⟨hit g.2.1,hit g.2.2.1⟩⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
