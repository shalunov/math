import RelayInternalCounterexample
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

theorem section_obstruction (n : Fragment.Bits.Nonstandard V b)
    (t : V.isTrans U) (w : V.mem V.omega U)
    (j : SectionObj V U → ZFSet.{0}) (h : ∀ x y, V.mem x.val y.val → j x ∈ j y) : False := by
  have d : ∀ z : ZFSet.{0}, ∀ x : SectionObj V U, j x = z →
      ¬ Fragment.Bits.Nonstandard V x.val := by
    intro z
    induction z using ZFSet.mem_wf.induction with
    | h z ih =>
      rintro ⟨x,m⟩ e i
      change Fragment.Bits.Nonstandard V x at i
      rcases omega_split i.1 with l|⟨a,u,rfl⟩
      · exact i.2 0 l
      let y : SectionObj V U := ⟨a,t _ w _ u⟩
      have k : j y ∈ z := e ▸ h _ _ ((V.mem_succ _ _).mpr (.inr rfl))
      exact ih _ k y rfl ⟨u,fun r q => i.2 (r+1) (congrArg V.succ q)⟩
  exact d _ ⟨b,t _ w _ n.1⟩ rfl n

theorem SampleExtension.boundary (h : SampleExtension M l forms X A U f B Y G)
    (n : Fragment.Bits.Nonstandard V b) :
    (∀ j : SectionObj V U → ZFSet.{0}, ¬ ∀ x y, V.mem x.val y.val → j x ∈ j y) ∧
    (∀ j : SectionObj V Y → ZFSet.{0}, ¬ ∀ x y, V.mem x.val y.val → j x ∈ j y) := by
  have i := (h.hull.c.maps.1.2 _ h.hull.c.hull.nat).1
  rw [h.hull.c.omega] at i
  exact ⟨section_obstruction n h.hull.c.transitive i,
    section_obstruction n h.transitive h.omega⟩

end IU13B2.Dyadic.InternalTree.Loom
