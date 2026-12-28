import RelayRankNest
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

variable {Λ : V.obj → V.obj → Prop}

def stepCoded (V : ZFCModel.{0}) (Λ : V.obj → V.obj → Prop) :=
  ∀ i j : Nat, V.D (fun s => Λ (s i) (s j))

def pathClosed (V : ZFCModel.{0}) (Λ : V.obj → V.obj → Prop) (S o z F : V.obj) :=
  ∀ i X, V.atPair F i X → bankLevel V X ∧
    (i = z ∧ V.sub S X ∨ ∃ j Y, V.mem j o ∧ i = V.succ j ∧ V.atPair F j Y ∧ Λ Y X)

def arrived (V : ZFCModel.{0}) (Λ : V.obj → V.obj → Prop) (S o z i X : V.obj) :=
  ∃ F, V.atPair F i X ∧ pathClosed V Λ S o z F

theorem arrived_def (w : stepCoded V Λ) (S o z i X : Nat) :
    V.D (fun s => arrived V Λ (s S) (s o) (s z) (s i) (s X)) := by
  unfold arrived pathClosed
  repeat first | apply dBankLevel | apply D.atPair | apply D.atom | apply D.sub | apply D.succEq |
    apply D.equal | apply D.every | apply D.some | apply D.either | apply D.imp | apply D.both | apply w

theorem arrived.bank (h : arrived V Λ S V.omega V.empty i X) : bankLevel V X := by
  obtain ⟨_,w,l⟩ := h
  exact (l _ _ w).1

theorem arrived.origin (h : arrived V Λ S V.omega V.empty V.empty X) : V.sub S X := by
  obtain ⟨_,w,l⟩ := h
  rcases (l _ _ w).2 with y|⟨j,Y,_,z,_⟩
  · exact y.2
  exact False.elim (V.laws.empty_spec j (z.symm ▸ ((V.mem_succ j _).mpr (.inr rfl))))

theorem arrived.previous (h : arrived V Λ S V.omega V.empty (V.succ i) X) (n : V.mem i V.omega) :
    ∃ Y, arrived V Λ S V.omega V.empty i Y ∧ Λ Y X := by
  obtain ⟨F,w,l⟩ := h
  rcases (l _ _ w).2 with ⟨z,_⟩|⟨j,Y,j₀,z,y,t⟩
  · exact False.elim (V.laws.empty_spec i (z ▸ ((V.mem_succ i _).mpr (.inr rfl))))
  obtain rfl := V.succ_inj n j₀ z
  exact ⟨Y,⟨F,y,l⟩,t⟩

end IU13B2.Dyadic.InternalTree.Loom
