import RelayInternalSubdomain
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

theorem Diagram.up (b : Diagram V π Y d r) (e : Inclusion V E) :
    Diagram E (e.j π) (e.j Y) (e.j d) (e.j r) := by
  have m := lift_map e b.list
  have o := ord_onto e b.list b.onto
  rw [e.natural] at m o
  refine ⟨trans_image e b.transitive,m,o,(lift_real e _).mpr b.encoding,?_⟩
  intro i j a v
  obtain ⟨_,u,rfl⟩ := (digit e _).mp a
  obtain ⟨_,w,rfl⟩ := (digit e _).mp v
  rw [old_bit,lift_app e b.list u,lift_app e b.list w,e.mem,b.bit _ _ u w]

theorem Diagram.column_up (b : Diagram V π Y d r) (k : inColumn V d Y U D) (e : Inclusion V E) :
    inColumn E (e.j d) (e.j Y) (e.j U) (e.j D) := by
  refine ⟨(transferSub e _ _).mpr k.1,?_⟩
  intro x
  constructor
  · intro a
    obtain ⟨i,m,rfl⟩ := (e.members _ _).mp a
    obtain ⟨j,n⟩ := (k.2 _).mp m
    exact ⟨(digit e _).mpr ⟨_,j,rfl⟩,by rwa [lift_app e b.list j,e.mem]⟩
  rintro ⟨u,v⟩
  obtain ⟨i,m,rfl⟩ := (digit e _).mp u
  rw [lift_app e b.list m,e.mem] at v
  exact (e.mem _ _).mpr ((k.2 _).mpr ⟨m,v⟩)

theorem diagram_absolute (e : Inclusion V E) (π r D : V.obj) (φ : Formula) (s : Nat → V.obj) :
    diagramSat E (e.j π) (e.j r) (e.j D) (e.j ∘ s) φ ↔ diagramSat V π r D s φ := by
  induction φ generalizing s with
  | eq i j =>
    constructor
    · intro h k u
      exact (old_bit e π r k (s i)).symm.trans
        ((h _ ((digit e _).mpr ⟨k,u,rfl⟩)).trans (old_bit e π r k (s j)))
    intro h x u
    obtain ⟨k,m,rfl⟩ := (digit e _).mp u
    exact (old_bit e π r k (s i)).trans ((h k m).trans (old_bit e π r k (s j)).symm)
  | mem i j => exact old_bit e π r (s i) (s j)
  | bot => exact Iff.rfl
  | imp p q i j => exact imp_congr (i s) (j s)
  | all p i =>
    have a (x) := i (push x s)
    have c (x) : e.j ∘ push x s = push (e.j x) (e.j ∘ s) := by
      funext n
      cases n <;> rfl
    simp only [c] at a
    constructor
    · exact fun h x j => (a x).mp (h _ ((e.mem _ _).mpr j))
    intro h y j
    obtain ⟨x,m,rfl⟩ := (e.members _ _).mp j
    exact (a x).mpr (h x m)

end IU13B2.Dyadic.InternalTree.Loom
