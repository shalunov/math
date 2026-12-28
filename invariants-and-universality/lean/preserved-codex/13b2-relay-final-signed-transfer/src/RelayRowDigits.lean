import RelayAlignComposite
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

theorem NameSlice.flat_real [Countable V.obj] (h : NameSlice M H A U f forms G)
    (v : Visible e G₀ (ownFilter V A f G)) (d : V.Product U U D)
    (k : keepsChecks V H A) (m : V.mem M.carrier A) (t : V.mem τ A)
    (n : flatDigits V M.carrier Z τ) {y : E.obj} (r : E.mem y (C E))
    (w : ∀ i, V.mem i V.omega → (i ∈ projectedHit V Z G ↔ E.mem (e.j i) y)) :
    localValue e G₀ f τ = y := by
  have omega := h.c.hull.digits
  obtain ⟨l,z,a⟩ := mapped_subset h.c.maps.1 (show V.sub V.omega A from omega)
  have fixed (i) (u : V.mem i V.omega) : V.app l i = i := (a _ u).trans (h.c.digit u)
  have q : V.Map l V.omega V.omega := ⟨z.1,fun _ u =>
    ⟨(fixed _ u).symm ▸ u,(z.2 _ u).2⟩⟩
  have s : namesRows V V.omega l M.carrier Z τ := by
    constructor
    · intro x p j
      obtain ⟨_,_,_,u,b,c,d,o⟩ := n.1 _ j
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) o
      exact ⟨b,_,u,c,(fixed _ u).symm ▸ d⟩
    intro i p u b c
    obtain ⟨_,a,t⟩ := n.2 _ _ u b c
    exact ⟨_,t,(fixed _ u).symm ▸ a⟩
  have vis := h.row_value v d k m t s q omega (fun _ u => h.c.digit u)
  apply E.laws.ext
  intro x
  rw [vis]
  constructor
  · rintro ⟨_,⟨i,j,k,rfl⟩,rfl⟩
    rw [fixed _ j]
    exact (w _ j).mp k
  intro j
  have y₀ : E.mem x (e.j V.omega) := by
    rw [e.natural]
    exact (E.laws.power_spec _ _).mp r _ j
  obtain ⟨i,i₀,rfl⟩ := (e.members _ _).mp y₀
  exact ⟨_,⟨i,i₀,(w i i₀).mpr j,fixed _ i₀⟩,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
