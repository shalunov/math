import RelayMap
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

def innerAssignment (V : ZFCModel.{0}) (H o z X p : V.obj) :=
  (∀ t, V.mem t p → ∃ i j, V.mem i X ∧ V.mem j X ∧ t = V.ordered i j) ∧
  (∀ i j k, V.atPair p i j → V.atPair p i k → j = k) ∧
  (∃ a, V.mem a H ∧ (∃ f, V.mem f H ∧ V.Map f a o ∧ V.InjOn f a) ∧
    ∀ i, V.mem i a ↔ Has V p i) ∧
  ∀ i, V.mem i X → Eventual V o i → V.atPair p i z

theorem ciAssignment (o z X p : Nat) :
    codesIn (fun V H r => innerAssignment V H (r o) (r z) (r X) (r p)) :=
  ciAnd (ciGraph X X p) (ciAnd (ciFunctional p)
    (ciAnd (ciSome (ciAnd (ciSome (ciInjection 0 1 (o+2))) (ciDomain 0 (p+1))))
      (ciBall X (ciImp (ciEventual (o+1) 0) (ciEntry (p+1) 0 (z+1))))))

theorem inner_condition (m : V.mem p H) :
    innerAssignment V H V.omega V.empty X p ↔ LocalCondition V H X p := by
  constructor
  · rintro ⟨g,h,⟨a,b,i,j⟩,k⟩
    exact ⟨m,g,h,⟨a,⟨b,i⟩,j⟩,k⟩
  rintro ⟨_,g,h,⟨a,⟨b,i⟩,j⟩,k⟩
  exact ⟨g,h,⟨a,b,i,j⟩,k⟩

def assignmentBank (V : ZFCModel.{0}) (H o z : V.obj) :=
  ∃ X, V.mem X H ∧ ∃ P, V.mem P H ∧
    (∀ x, V.mem x H → (V.mem x X ↔ V.sub x o)) ∧
    ∀ p, V.mem p H → (V.mem p P ↔ innerAssignment V H o z X p)

theorem assignment_code : codesIn (fun V H r => assignmentBank V H (r 0) (r 1)) :=
  ciSome (ciSome (ciAnd (ciAll (ciIff (ciMem 0 2) (ciSub 0 3)))
    (ciAll (ciIff (ciMem 0 1) (ciAssignment 3 4 2 0)))))

theorem assignment_roster (h : FirstTrace.Fragment V H) :
    assignmentBank V H V.omega V.empty ↔ ∃ X P, FirstTrace.Roster V H X P := by
  constructor
  · rintro ⟨X,i,P,j,x,p⟩
    refine ⟨X,P,h,i,?_,j,?_⟩
    · intro a
      exact ⟨fun k => ⟨h.transitive _ i _ k,(V.laws.power_spec _ _).mpr
        ((x _ (h.transitive _ i _ k)).mp k)⟩,
        fun ⟨m,k⟩ => (x _ m).mpr ((V.laws.power_spec _ _).mp k)⟩
    intro a
    exact ⟨fun k => (inner_condition (h.transitive _ j _ k)).mp
      ((p _ (h.transitive _ j _ k)).mp k),fun k => (p _ k.1).mpr ((inner_condition k.1).mpr k)⟩
  rintro ⟨X,P,w⟩
  exact ⟨X,w.space,P,w.order,fun a i =>
    (w.points a).trans ((and_iff_right i).trans (V.laws.power_spec _ _)),
    fun a i => (w.entries a).trans (inner_condition i).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
