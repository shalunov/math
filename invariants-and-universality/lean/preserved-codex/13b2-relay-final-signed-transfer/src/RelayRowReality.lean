import RelayRowDigits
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

theorem NameSlice.true_real [Countable V.obj] (h : NameSlice M H A U f forms G)
    (g : Generic O I) (inc : ∀ p, p ∈ G → p ∈ I)
    {B' : (extension M g).obj}
    (v : Visible (checkInclusion M g) B' (ownFilter V A f G)) (d : V.Product U U D)
    (k : keepsChecks V H A) (m : V.mem M.carrier A) (t : V.mem τ A)
    (i : p ∈ G) (r : realOn M τ p) :
    localValue (checkInclusion M g) B' f τ = g.name τ := by
  let E := extension M g
  let e := checkInclusion M g
  have u := h.real v d k m t i r
  have w := r _ g (inc _ i)
  apply E.laws.ext
  intro x
  by_cases z : E.mem x (e.j V.omega)
  · obtain ⟨n,j,rfl⟩ := (e.members _ _).mp z
    have a := h.c.hull.digits _ j
    obtain ⟨_,p₀,q⟩ := (k _ m).1 _ a
    have l := h.checked v k m a p₀ q
    rw [collapsed,h.c.digit j] at l
    obtain ⟨_,d₀,b⟩ := h.decides_mem v d p₀ t
    have eq := b _ g (inc _ d₀)
    rw [l,←check_eq M g q] at eq
    exact eq.symm
  rw [e.natural] at z
  exact ⟨fun y => (z ((E.laws.power_spec _ _).mp u _ y)).elim,
    fun y => (z ((E.laws.power_spec _ _).mp w _ y)).elim⟩

end IU13B2.Dyadic.InternalTree.Loom
