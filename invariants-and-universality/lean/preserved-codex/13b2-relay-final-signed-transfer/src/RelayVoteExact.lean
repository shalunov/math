import RelayVoteTransfer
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

theorem NameSlice.one_sign [Countable V.obj] (h : NameSlice M H A U f forms G)
    (un : Universe V k χ H) (m : V.mem M.carrier A) (old : keepsChecks V H A)
    (d : V.Product U U D) (v : Visible e G₀ (ownFilter V A f G))
    (s : V.sub X A) (l : V.mem X A) (r : V.mem R A) (k₀ : V.mem K A)
    (a : Circuit V X R B g) (i₀ : V.mem i X) (t : V.mem τ A) (p₀ : p ∈ G)
    (rt : E.mem (localValue e G₀ f τ) (C E))
    (w : preparedQuery V H M.carrier M.edges (ciCasts β).choose A)
    (y : ∀ I, ∀ g' : Generic O I, p ∈ I →
      (Lit (extension M g') ((checkInclusion M g').j X) ((checkInclusion M g').j R)
        ((checkInclusion M g').j K) (g'.name τ) ((checkInclusion M g').j i) ↔ β)) :
    Lit E (e.j X) (e.j R) (e.j K) (localValue e G₀ f τ) (e.j i) ↔ β := by
  obtain ⟨u,u₀,u₁,u₂⟩ := h.pin v old m l
  obtain ⟨z,z₀,z₁,z₂⟩ := h.pin v old m r
  obtain ⟨y',y₀,y₁,y₂⟩ := h.pin v old m k₀
  obtain ⟨j,j₀,j₁,j₂⟩ := h.pin v old m (s _ i₀)
  obtain ⟨q,o,q₀,q₁⟩ := h.take_query un m d v (ciCasts β) w (frame5 u₀ z₀ y₀ t j₀) p₀
  obtain ⟨I,g',q'⟩ := generate O (h.good o)
  obtain ⟨Y,b,f',w'⟩ := q₁ _ g' q'
  change castsVote (extension M g') Y (g'.name u) (g'.name z) (g'.name y') (g'.name τ) (g'.name j) β ↔
    castsVote E (interpret E G₀ (e.j D)) (localValue e G₀ f u) (localValue e G₀ f z)
      (localValue e G₀ f y') (localValue e G₀ f τ) (localValue e G₀ f j) β at w'
  rw [u₁,z₁,y₁,j₁,u₂ I g',z₂ I g',y₂ I g',j₂ I g'] at w'
  have y₃ : (extension M g').mem (g'.name u) Y := f' 0
  rw [u₂ I g'] at y₃
  exact pull_vote h.c e s l r k₀ rt a i₀ (w'.mp
    ((ambient_vote (a.up (checkInclusion M g')) (((checkInclusion M g').mem _ _).mpr i₀)
      y₃ b).mpr (y _ g' (g'.weaker _ q' _ q₀))))

def signRequests (V : ZFCModel.{0}) (H P L A : V.obj) :=
  preparedQuery V H P L (ciCasts True).choose A ∧
  preparedQuery V H P L (ciCasts False).choose A

theorem signRequests.at (u : signRequests V H P L A) (β : Prop) :
    preparedQuery V H P L (ciCasts β).choose A := by
  by_cases h : β
  · rw [propext (iff_true_intro h)]
    exact u.1
  rw [propext (iff_false_intro h)]
  exact u.2

end IU13B2.Dyadic.InternalTree.Loom
