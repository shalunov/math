import RelayTruth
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

noncomputable def localValue (e : Inclusion V E) (G₀ : E.obj) (f x : V.obj) :=
  interpret E G₀ (collapsed e f x)

theorem NameSlice.model (h : NameSlice M H A U f forms G)
    (vis : Visible e G₀ (ownFilter V A f G)) (c : V.Product U U Z) :
    NameSemantics M A G E (localValue e G₀ f) (interpret E G₀ (e.j Z)) := by
  obtain ⟨R,v,u⟩ := Read.evaluate (trans_image e h.c.transitive) G₀
  have val {x} (m : V.mem x A) : E.app v (collapsed e f x) = localValue e G₀ f x :=
    (interprets _ _ _).choose_spec _ _ _ u ((collapse_cover h.c e).mpr ⟨_,m,rfl⟩)
  constructor
  · intro z
    rw [visible_members vis]
    constructor
    · rintro ⟨_,⟨_,_,i⟩,rfl⟩
      obtain ⟨_,k,rfl⟩ := h.c.maps.2 _ ((product_entry c _ _).mp i).1
      exact ⟨_,k,rfl⟩
    rintro ⟨_,m,rfl⟩
    obtain ⟨p,k⟩ := h.gen.inhabited
    have i := (h.gen.inside _ k).1
    exact ⟨_,⟨_,(own_iff h.c i).mpr k,(product_entry c _ _).mpr
      ⟨(h.c.maps.1.2 _ m).1,(h.c.maps.1.2 _ i).1⟩⟩,rfl⟩
  · intro x y m n
    rw [h.equality vis u m n,val m,val n]
  intro x y m n
  rw [h.membership vis u m n,val m,val n]

theorem NameSlice.transitive (h : NameSlice M H A U f forms G)
    (vis : Visible e G₀ (ownFilter V A f G)) (c : V.Product U U Z) :
    E.isTrans (interpret E G₀ (e.j Z)) := by
  intro x m y n
  have v := h.model vis c
  obtain ⟨a,i,rfl⟩ := (v.domain x).mp m
  obtain ⟨z,r,rfl⟩ := (Rise.interpret_iff _ _ _ _).mp n
  obtain ⟨b,j,rfl⟩ := (collapse_cover h.c e).mp
    (Read.stays (trans_image e h.c.transitive) ((collapse_cover h.c e).mpr ⟨_,i,rfl⟩) r)
  exact (v.domain _).mpr ⟨_,j,rfl⟩

theorem NameSlice.truth (h : NameSlice M H A U f forms G)
    (vis : Visible e G₀ (ownFilter V A f G)) (c : V.Product U U Z)
    (d : localQueries V H M.carrier M.edges φ A)
    (b : Binds V (width φ) t r₀) (m : V.mem t A) (r : ∀ i, V.mem (r₀ i) A) :
    appeared M H G t φ ↔
      Sat E (interpret E G₀ (e.j Z)) (localValue e G₀ f ∘ r₀) φ :=
  slice_truth M h.gen h.c.hull.inside h.c.hull.pairs (h.model vis c) d b m r

end IU13B2.Dyadic.InternalTree.Loom
