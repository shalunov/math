import RelayFallenPersistent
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

theorem ciForeachEntry (T : Nat) {J : LocalProperty} (j : codesIn J) :
    codesIn (fun V H r => ∀ x y, V.atPair (r T) x y → J V H (push y (push x r))) := by
  apply ciChange (ciAll (ciAll (ciImp (ciEntry (T+2) 1 0) j)))
  intro V H h r m
  constructor
  · intro f x y i
    obtain ⟨a,b⟩ := Fragment.components h (h _ (m _) _ i)
    exact f _ a _ b i
  exact fun f x _ y _ => f x y

theorem ciWithEntry (T x : Nat) {J : LocalProperty} (j : codesIn J) :
    codesIn (fun V H r => ∃ y, V.atPair (r T) (r x) y ∧ J V H (push y r)) := by
  apply ciChange (ciSome (ciAnd (ciEntry (T+1) (x+1) 0) j))
  intro V H h r m
  constructor
  · exact fun ⟨y,_,z⟩ => ⟨y,z⟩
  rintro ⟨y,i,a⟩
  exact ⟨y,(Fragment.components h (h _ (m _) _ i)).2,i,a⟩

theorem ciLabels (P T : Nat) :
    codesIn (fun V _ r => Labels V (r P) (r T)) :=
  ciForeachEntry T (ciAnd (ciBall 1 (ciWithEntry (T+3) 0
    (ciBall (P+4) (ciEntry 3 1 0)))) (ciForeachEntry 0 (ciBex 3 (ciEntry (T+5) 0 2))))

end IU13B2.Dyadic.InternalTree.Loom
