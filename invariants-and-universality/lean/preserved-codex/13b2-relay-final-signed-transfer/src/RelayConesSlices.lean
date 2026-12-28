import RelayConesTrue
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

def lawList (l : List Formula) :=
  algebraSentence :: l.map (fun φ => clausify (cutSentence φ))

theorem lawList.true_in (l : List Formula) : acceptedLaws (lawList l) := by
  intro V s θ k
  rcases List.mem_cons.mp k with rfl|h
  · exact algebra_true V s
  obtain ⟨φ,_,rfl⟩ := List.mem_map.mp h
  exact quantify_intro _ (cut_true V φ) _ s

theorem lawList.section (l : List Formula) (h : V.isTrans U)
    (b : ∀ φ ∈ lawList l, Sat V U r₀ φ) :
    SetAlgebra V U ∧ ∀ φ ∈ l, admitsCut V U φ := by
  refine ⟨(algebra_sentence h _).mp (b _ (by simp [lawList])),?_⟩
  intro φ k x i s w
  apply (cut_sentence h i s φ).mp
  apply clausify_open U _ r₀ _
  · exact b _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨φ,k,rfl⟩))
  rintro (_|t)
  · exact i
  exact w t

def gridSlice : Formula :=
  ex (ex (ex (both (IU11121.Forcing.Syntax.ordered 2 1 3)
    (both (IU11121.Forcing.Syntax.ordered 5 2 0) (entry 4 0 1)))))

theorem gridSlice.test (h : SetAlgebra V U) (p : V.mem π U)
    (a : V.mem i U) (j' : V.mem j U) (k' : V.mem k U)
    (t : V.mem (V.ordered j k) U) :
    Sat V U (push (V.ordered j k) (push π (V.env i))) gridSlice ↔ Address V π i j k := by
  let s := push (V.ordered j k) (push π (V.env i))
  have law (x y b) (m : V.mem x U) (n : V.mem y U) (l : V.mem b U) :
      Sat V U (push b (push y (push x s)))
        (both (IU11121.Forcing.Syntax.ordered 2 1 3)
          (both (IU11121.Forcing.Syntax.ordered 5 2 0) (entry 4 0 1))) ↔
        V.ordered j k = V.ordered x y ∧ b = V.ordered i x ∧ V.atPair π b y := by
    rw [inside_both,inside_both,inside_ordered h.trans _ 2 1 3 m n t,
      inside_ordered h.trans _ 5 2 0 a m l,inside_entry h.trans _ 4 0 1 p l n]
    rfl
  simp only [gridSlice,inside_ex]
  constructor
  · rintro ⟨x,m,y,n,b,l,u⟩
    obtain ⟨q,d,r⟩ := (law _ _ _ m n l).mp u
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) q
    exact ⟨b,d,r⟩
  intro u
  have b : V.mem (V.ordered i j) U := h.pair (h.pair a a) (h.pair a j')
  exact ⟨j,j',k,k',_,b,(law _ _ _ j' k' b).mpr ⟨rfl,rfl,address_iff.mp u⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
