import RelayLocalAtom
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

theorem NameSlice.real [Countable V.obj] (h : NameSlice M H A U f forms G)
    (v : Visible e G₀ (ownFilter V A f G)) (d : V.Product U U D)
    (k : keepsChecks V H A) (m : V.mem M.carrier A) (t : V.mem τ A) (a : p ∈ G)
    (r : ∀ I, ∀ g : Generic O I, p ∈ I → (extension M g).mem (g.name τ) (C (extension M g))) :
    E.mem (localValue e G₀ f τ) (C E) := by
  obtain ⟨x,x₀,j⟩ := (k _ m).1 _ h.c.hull.nat
  have w := h.checked v k m h.c.hull.nat x₀ j
  rw [collapsed,h.c.omega,e.natural] at w
  apply (E.laws.power_spec _ _).mpr
  rw [← w]
  apply h.transfer_sub v d t x₀ a
  intro I g u
  rw [← check_eq M g j]
  change (extension M g).sub (g.name τ) ((checkInclusion M g).j V.omega)
  rw [(checkInclusion M g).natural]
  exact ((extension M g).laws.power_spec _ _).mp (r I g u)

theorem Reindex.full_slice (w : Reindex V P L k χ H A U f D forms)
    (it : Iteration V P L T D₀) (M : Presentation (internalOrder it.orderOn))
    (y : V.mem M.edges A) (u : LocalFilter V P L A G) :
    V.mem M.carrier A ∧ NameSlice M H A U f forms G := by
  have x : M.carrier = P := V.laws.ext _ _ fun p => M.valid p
  have a : V.mem M.carrier A := by rw [x]; exact w.basic.2.1
  have k : Rise.Restricted V L P M.edges := fun _ _ => M.edge _ _
  refine ⟨a,w.high.transitive,w.pick.1.c,(w.pick.1.requests _ _ a y).1,?_⟩
  rw [x]
  refine ⟨u.inside,u.inhabited,fun _ i _ j z l => u.weak _ i _ j z ((k _ _).mp l).2.2,?_,?_⟩
  · intro p i q j
    obtain ⟨_,z,b,c⟩ := u.directed _ i _ j
    exact ⟨_,z,(k _ _).mpr ⟨(u.inside _ z).2,(u.inside _ i).2,b⟩,
      (k _ _).mpr ⟨(u.inside _ z).2,(u.inside _ j).2,c⟩⟩
  intro B b d
  apply u.meets _ b
  refine ⟨d.1,?_⟩
  intro p i
  obtain ⟨q,z,l⟩ := d.2 _ i
  exact ⟨_,z,((k _ _).mp l).2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
