import RelayInternalNumerals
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

theorem Diagram.all_numbers (b : Diagram V π Y d r) (g : Grid V π) (a : V.mem V.omega Y) :
    ∃ H, allNumbers V π r H := by
  obtain ⟨H,m⟩ := b.numbers g a
  have t := b.correct m (fun _ _ u v => .inl (b.transitive _ a _ (V.omega_ord.1 _ u _ v)))
  refine ⟨H,m,?_⟩
  intro n v
  obtain ⟨i,h,e⟩ := b.onto _ (b.transitive _ a _ v)
  exact ⟨_,h,(t _ v _ h).mpr e⟩

theorem Diagram.number_iff (b : Diagram V π Y d r) (a : allNumbers V π r H)
    (m : V.mem n V.omega) (j : V.mem i V.omega) :
    Bit V π H n i ↔ V.app d i = n :=
  b.correct a.1 (fun _ _ u v => .inr (a.2 _ (V.omega_ord.1 _ u _ v))) _ m _ j

theorem Diagram.real_iff (b : Diagram V π Y d r) (a : allNumbers V π r H)
    (m : V.mem x (C V)) (j : V.mem i V.omega) :
    namesSubset V π r H i x ↔ V.app d i = x := by
  have t := (V.laws.power_spec _ _).mp m
  constructor
  · intro v
    apply V.laws.ext
    intro n
    constructor
    · intro u
      obtain ⟨q,l,rfl⟩ := b.onto _ (b.transitive _ (b.list.2 _ j).1 _ u)
      obtain ⟨z,o,w⟩ := (v _ l).mp ((b.bit _ _ l j).mpr u)
      rwa [(b.number_iff a (t _ o) l).mp w]
    intro u
    obtain ⟨q,l,e⟩ := a.2 _ (t _ u)
    rw [←(b.number_iff a (t _ u) l).mp e]
    exact (b.bit _ _ l j).mp ((v _ l).mpr ⟨_,u,e⟩)
  intro e k l
  rw [b.bit _ _ l j,e]
  refine ⟨fun w => ⟨_,w,(b.number_iff a (t _ w) l).mpr rfl⟩,?_⟩
  rintro ⟨_,o,w⟩
  rwa [(b.number_iff a (t _ o) l).mp w]

theorem Diagram.omega_iff (b : Diagram V π Y d r) (a : allNumbers V π r H)
    (j : V.mem i V.omega) :
    namesSubset V π r H i V.omega ↔ V.app d i = V.omega :=
  b.real_iff a ((V.laws.power_spec _ _).mpr fun _ m => m) j

end IU13B2.Dyadic.InternalTree.Loom
