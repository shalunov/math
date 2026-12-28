import RelayVotePull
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

theorem NameSlice.take_query [Countable V.obj] (h : NameSlice M H A U f forms G)
    (un : Universe V k χ H) (m : V.mem M.carrier A)
    (d : V.Product U U D) (v : Visible e G₀ (ownFilter V A f G))
    {J₀ : LocalProperty} (s : codesIn J₀) (w : preparedQuery V H M.carrier M.edges s.choose A)
    (r : ∀ i, V.mem (r₀ i) A) (p₀ : p ∈ G) :
    ∃ q ∈ G, Refines O q p ∧ ∀ I, ∀ g : Generic O I, q ∈ I →
      ∃ Y, allSubsets (extension M g) Y ∧ (∀ i, (extension M g).mem (g.name (r₀ i)) Y) ∧
        (J₀ (extension M g) Y (g.name ∘ r₀) ↔
          J₀ E (interpret E G₀ (e.j D)) (localValue e G₀ f ∘ r₀)) := by
  obtain ⟨Z,t⟩ := V.cartesian H M.carrier
  have u := h.c.hull.inside _ m
  obtain ⟨q,j,l,a⟩ := h.approximate un u t d v w r p₀
  refine ⟨q,j,l,?_⟩
  intro I g i
  have z (n) := ((ambient_semantics M g t).domain _).mpr ⟨_,h.c.hull.inside _ (r n),rfl⟩
  have b (n) := ((h.model v d).domain _).mpr ⟨_,r n,rfl⟩
  exact ⟨_,ambient_subsets M g un u t,z,
    (s.choose_spec _ _ (ambient_transitive M g h.sub t) (g.name ∘ r₀) z).symm.trans
      ((a I g i).trans (s.choose_spec _ _ (h.transitive v d) (localValue e G₀ f ∘ r₀) b))⟩

theorem NameSlice.pin (h : NameSlice M H A U f forms G)
    (v : Visible e G₀ (ownFilter V A f G)) (k : keepsChecks V H A)
    (m : V.mem M.carrier A) (x₀ : V.mem x A) :
    ∃ a, V.mem a A ∧ localValue e G₀ f a = collapsed e f x ∧
    ∀ I, ∀ g : Generic O I, g.name a = (checkInclusion M g).j x := by
  obtain ⟨a,b,l⟩ := (k _ m).1 _ x₀
  exact ⟨a,b,h.checked v k m x₀ b l,fun _ g => (check_eq M g l).symm⟩

theorem frame5 (x₀ : V.mem x A) (y₀ : V.mem y A) (z₀ : V.mem z A) (t₀ : V.mem t A)
    (i₀ : V.mem i A) : ∀ n, V.mem (push x (push y (push z (push t (V.env i)))) n) A := by
  rintro (_|_|_|_|_)
  · exact x₀
  · exact y₀
  · exact z₀
  · exact t₀
  exact i₀

end IU13B2.Dyadic.InternalTree.Loom
