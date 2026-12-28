import RelayClockSignal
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

def rowData (V : ZFCModel.{0}) (A f X N τ : V.obj) :=
  (∀ u t, V.atPair τ u t → V.mem t X ∧ ∃ p y, V.mem p A ∧ V.atPair N p t ∧
    V.atPair f p y ∧ Checked V X y u) ∧
  ∀ p t, V.mem p A → V.mem t X → V.atPair N p t → ∃ u y, V.atPair τ u t ∧
    V.atPair f p y ∧ Checked V X y u

theorem rowData_iff (m : V.Map f A U) :
    rowData V A f X N τ ↔ namesRows V A f X N τ := by
  constructor
  · rintro ⟨j,k⟩
    constructor
    · intro u t b
      obtain ⟨s,p,y,r,i,h,g⟩ := j _ _ b
      exact ⟨s,p,r,i,(map_at m h).symm ▸ g⟩
    intro p t a b d
    obtain ⟨u,y,r,h,g⟩ := k p t a b d
    exact ⟨u,r,(map_at m h).symm ▸ g⟩
  rintro ⟨j,k⟩
  constructor
  · intro u t b
    obtain ⟨s,p,r,i,g⟩ := j _ _ b
    exact ⟨s,p,_,r,i,(m.2 _ r).2,g⟩
  intro p t a b d
  obtain ⟨u,r,g⟩ := k p t a b d
  exact ⟨u,_,r,(m.2 _ a).2,g⟩

theorem dRowData (V : ZFCModel.{0}) (A f X N τ : Nat) :
    V.D (fun s => rowData V (s A) (s f) (s X) (s N) (s τ)) := by
  unfold rowData
  repeat first | apply dChecked | apply D.atPair | apply D.atom | apply D.both | apply D.imp | apply D.every | apply D.some

theorem dOneSignal (V : ZFCModel.{0}) (A U R L a f τ X Y b E w z p t : Nat) :
    V.D (fun s => oneSignal V (s A) (s U) (s R) (s L) (s a) (s f) (s τ) (s X) (s Y) (s b)
      (s E) (s w) (s z) (s p) (s t)) := by
  obtain ⟨_,r⟩ := oneSignal_fo A U R L a f τ X Y b E w z p t
  exact ⟨_,r V⟩

end IU13B2.Dyadic.InternalTree.Loom
