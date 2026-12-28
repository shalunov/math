import RelayConesDispute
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

noncomputable def pulledSet (V : ZFCModel.{0}) (A f B : V.obj) : Set V.obj :=
  {x | V.mem x A ∧ V.mem (V.app f x) B}

theorem InnerHull.pull {l : List Formula} (h : InnerHull V (ownDense :: l) X A U f)
    (p : V.mem P A) (q : V.mem L A)
    (w : LocalFilter V (V.app f P) (V.app f L) U (SetOf V B)) :
    LocalFilter V P L A (pulledSet V A f B) ∧
    Visible (diagonal V) B (ownFilter V A f (pulledSet V A f B)) := by
  have eq : ownFilter V A f (pulledSet V A f B) = SetOf V B := by
    ext x
    constructor
    · rintro ⟨y,_,j,rfl⟩
      exact j.2
    intro i
    obtain ⟨y,j,rfl⟩ := h.c.maps.2 _ (w.inside _ i).1
    exact ⟨y,j,⟨j,i⟩,rfl⟩
  have t : Reading.Trace V A (pulledSet V A f B) = pulledSet V A f B :=
    Set.ext fun _ => ⟨fun i => i.2,fun i => ⟨i.1,i⟩⟩
  have m := own_local (G := pulledSet V A f B) (h.dense List.mem_cons_self)
    h.transitive List.mem_cons_self p q
  rw [eq,t] at m
  refine ⟨m.mp w,?_⟩
  rw [eq]
  exact fun x => ⟨fun a => ⟨x,a,rfl⟩,fun ⟨_,a,b⟩ => b ▸ a⟩

end IU13B2.Dyadic.InternalTree.Loom
