import RelaySignedSelection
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

theorem Reindex.cut_slice (w : Reindex V P L k χ H A U f D forms)
    (c : Cut V P J Q) (o : OrderOn V P L)
    (M : Presentation (internalOrder (cut_order o c)))
    (x : V.mem M.carrier A) (y : V.mem M.edges A)
    (u : LocalFilter V Q L A G) : NameSlice M H A U f forms G := by
  have a : M.carrier = Q := V.laws.ext _ _ fun p => M.valid p
  have z : Rise.Restricted V L Q M.edges := fun _ _ => M.edge _ _
  refine ⟨w.high.transitive,w.pick.1.c,(w.pick.1.requests _ _ x y).1,?_⟩
  rw [a]
  refine ⟨u.inside,u.inhabited,fun _ i _ j l v => u.weak _ i _ j l ((z _ _).mp v).2.2,?_,?_⟩
  · intro p i q j
    obtain ⟨_,e,b,d⟩ := u.directed _ i _ j
    exact ⟨_,e,(z _ _).mpr ⟨(u.inside _ e).2,(u.inside _ i).2,b⟩,
      (z _ _).mpr ⟨(u.inside _ e).2,(u.inside _ j).2,d⟩⟩
  intro B b d
  apply u.meets _ b
  refine ⟨d.1,?_⟩
  intro p i
  obtain ⟨q,e,l⟩ := d.2 _ i
  exact ⟨_,e,((z _ _).mp l).2.2⟩

theorem NameSlice.point [Countable V.obj] (h : NameSlice M H A U f forms G)
    (un : Universe V k χ H) (m : V.mem M.carrier A) (old : keepsChecks V H A)
    (d : V.Product U U D) (v : Visible e G₀ (ownFilter V A f G))
    (s : V.sub X A) (l : V.mem X A) (r : V.mem R A) (k₀ : V.mem K A)
    (a : Circuit V X R B g) (i₀ : V.mem i X) (t : V.mem τ A) (p₀ : p ∈ G)
    (rt : realOn M τ p) (w : signRequests V H M.carrier M.edges A)
    (y : ∀ I, ∀ g' : Generic O I, p ∈ I → (testPoint (extension M g')
        ((checkInclusion M g').j (description V X R K i)) (g'.name τ) ↔ β)) :
    E.mem (localValue e G₀ f τ) (C E) ∧
    (testPoint E (e.j (description V X R K i)) (localValue e G₀ f τ) ↔ β) := by
  have t₁ := h.real v d old m t p₀ rt
  refine ⟨t₁,?_⟩
  simp only [description,e.ordered]
  apply (describe_point _ _ _ _ _ _).trans
  apply h.one_sign un m old d v s l r k₀ a i₀ t p₀ t₁ (w.at β)
  intro I g l
  have z := y _ g l
  simp only [description,(checkInclusion M g).ordered] at z
  exact (describe_point _ _ _ _ _ _).symm.trans z

end IU13B2.Dyadic.InternalTree.Loom
