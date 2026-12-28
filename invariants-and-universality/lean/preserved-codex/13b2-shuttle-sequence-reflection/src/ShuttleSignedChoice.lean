import ShuttlePairLabels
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def readsSigns (V : ZFCModel.{0}) (x t : V.obj) :=
  ∃ z a b o, x = V.ordered z o ∧ z = V.ordered a b ∧ bothSigns V a b t o

theorem signs_iff (V : ZFCModel.{0}) (a b o t : V.obj) :
    readsSigns V (V.ordered (V.ordered a b) o) t ↔ bothSigns V a b t o := by
  constructor
  · rintro ⟨_,_,_,_,m,n,q⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) n
    exact q
  exact fun w => ⟨_,_,_,_,rfl,rfl,w⟩

theorem choice_signs (M : Presentation O) (a b o : V.obj) :
    ∃ N, (∀ i, V.mem i N → ∃ x p, i = V.ordered x p) ∧
    ∀ {G}, ∀ g : Generic O G, ∀ t,
      bothSigns (extension M g) (g.name a) (g.name b) t (g.name o) →
      bothSigns (extension M g) (g.name a) (g.name b) (g.name N) (g.name o) := by
  obtain ⟨z,l⟩ := ordered_label M a b
  obtain ⟨x,d⟩ := ordered_label M z o
  have u : Uniform (fun W s => readsSigns W (s 1) (s 0)) := by
    unfold readsSigns bothSigns testPoint
    repeat first | apply pairF | apply description_uniform | apply lit_uniform | apply subF | apply memF | apply con | apply exF | apply allF | apply notF | apply toF
  obtain ⟨φ,h⟩ := u
  obtain ⟨_,X,c,_⟩ := SyntaxAll.mix M φ x x
  obtain ⟨R,r,_⟩ := V.wellorder X
  obtain ⟨N,k,t⟩ := weighted_name M φ X R x
  refine ⟨N,t,?_⟩
  intro G g t₀ v
  have law (w : V.obj) : bothSigns (extension M g) (g.name a) (g.name b) (g.name w) (g.name o) ↔
      ∃ p ∈ G, offers V φ M.edges x p w := by
    erw [←signs_iff (extension M g) (g.name a) (g.name b) (g.name o) (g.name w),←l g,←d g]
    exact (h (extension M g) (g.name ∘ Arg V w x x)).symm.trans (satisfaction M g φ _)
  obtain ⟨w,rfl⟩ := as_name g t₀
  obtain ⟨p,j,i⟩ := (law w).mp v
  obtain ⟨q,m,y,f⟩ := winning_seen (M := M) c r g j i
  rw [weighted_value (M := M) g r m f k]
  exact (law y).mpr ⟨_,m,f.2.1⟩

end IU13B2.Dyadic.InternalTree.Loom
