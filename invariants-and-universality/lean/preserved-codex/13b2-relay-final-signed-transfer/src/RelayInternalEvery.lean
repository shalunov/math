import RelayInternalSilver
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

open FirstOrder
def sectionHolds (V : ZFCModel.{0}) (U : V.obj) (r : SilverLanguage.Sentence) :=
  @Language.Sentence.Realize SilverLanguage _ (sectionStructure V U) r

def sectionAt (V : ZFCModel.{0}) (U : V.obj) (r : SilverLanguage.Formula (Fin 2))
    (x w : SectionObj V U) :=
  @Language.Formula.Realize SilverLanguage _ (sectionStructure V U) _ r ![x,w]

theorem sectionAt_iff (r : SilverLanguage.Formula (Fin 2)) (x w : SectionObj V U)
    (s : Nat → V.obj) (a : s 0 = w.val) (b : s 1 = x.val) :
    Sat V U s (silverReversed r) ↔ sectionAt V U r x w := by
  refine sectionRealize r ![1,0] Fin.elim0 ![x,w] default s ?_ (fun i => Fin.elim0 i)
  intro i
  cases i using Fin.cases with
  | zero => exact b
  | succ i => rw [Fin.eq_zero i]; exact a

theorem sectionHolds_iff (r : SilverLanguage.Sentence) (s : Nat → V.obj) :
    Sat V U s (silverSentence r) ↔ sectionHolds V U r :=
  sectionRealize r Empty.elim Fin.elim0 default default s (fun i => nomatch i) (fun i => nomatch i)

theorem section_every (V : ZFCModel.{0}) (U : V.obj) (r : SilverLanguage.Formula (Fin 2)) :
    sectionHolds V U (silverEvery r) ↔ ∀ x, ∃ w, sectionAt V U r x w := by
  let := sectionStructure V U
  let a : Fin 2 → (Empty ⊕ Fin 1) ⊕ Fin 1 := ![.inl (.inr 0),.inr 0]
  have h (x y : Fin 1 → SectionObj V U) :
      Sum.elim (Sum.elim (default : Empty → SectionObj V U) x) y ∘ a = ![x 0,y 0] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rw [Fin.eq_zero i]; rfl
  simp only [sectionHolds,Language.Sentence.Realize,silverEvery,Language.Formula.realize_iAlls,
    Language.Formula.realize_iExs,Language.Formula.realize_relabel]
  change (∀ x : Fin 1 → SectionObj V U, ∃ y : Fin 1 → SectionObj V U,
    r.Realize (Sum.elim (Sum.elim (default : Empty → SectionObj V U) x) y ∘ a)) ↔ _
  simp only [h]
  exact ⟨fun k x => by obtain ⟨y,p⟩ := k ![x]; exact ⟨y 0,p⟩,
    fun k x => by obtain ⟨y,p⟩ := k (x 0); exact ⟨![y],p⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
