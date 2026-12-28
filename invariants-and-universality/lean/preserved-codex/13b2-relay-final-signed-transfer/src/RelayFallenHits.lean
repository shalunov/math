import RelayFallenBound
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

theorem ciHitting (U P L B q : Nat) : codesIn (fun V _ r =>
    V.mem (r q) (r B) ∧ LocalFilter V (r P) (r L) (r U) (SetOf V (r B))) := by
  have inside := ciBall B (ciAnd (ciMem 0 (U+1)) (ciMem 0 (P+1)))
  have weak := ciBall B (ciBall (U+1) (ciImp (ciMem 0 (P+2))
    (ciImp (ciEntry (L+2) 1 0) (ciMem 0 (B+2)))))
  have directed := ciBall B (ciBall (B+1) (ciBex (B+2)
    (ciAnd (ciEntry (L+3) 0 2) (ciEntry (L+3) 0 1))))
  apply ciChange (ciAnd (ciMem q B)
    (ciAnd inside (ciAnd weak (ciAnd directed (ciLocalHits U P L B)))))
  intro V H h r m
  exact ⟨fun ⟨i,j,k,d,e⟩ => ⟨i,j,⟨_,i⟩,k,d,e⟩,
    fun ⟨i,a⟩ => ⟨i,a.inside,a.weak,a.directed,a.meets⟩⟩

def recordedValues (V : ZFCModel.{0}) (U B Y g : V.obj) :=
  V.isTrans Y ∧ V.sub U Y ∧ V.mem B Y ∧ readRule V U B Y g ∧
    ∀ y, V.mem y Y → ∃ x, V.mem x U ∧ V.atPair g x y

theorem ciRecorded (U B Y g : Nat) :
    codesIn (fun V _ r => recordedValues V (r U) (r B) (r Y) (r g)) :=
  ciAnd (ciTrans Y) (ciAnd (ciSub U Y) (ciAnd (ciMem B Y)
    (ciAnd (ciReadRule U B Y g) (ciBall Y (ciBex (U+1) (ciEntry (g+2) 0 1))))))

end IU13B2.Dyadic.InternalTree.Loom
