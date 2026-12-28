import RelayFixed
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

theorem local_size (c : Collapse V H A U f forms) (e : Inclusion V E)
    (d : V.Product U U Z) (vis : Visible e G₀ (ownFilter V A f G))
    (h : LocalFilter V P L A G) : Count E (interpret E G₀ (e.j Z)) := by
  let Y := interpret E G₀ (e.j Z)
  have i := lift_count e (ZFCModel.trans (size_of_range c.maps.1 c.maps.2) c.hull.count)
  obtain ⟨B,v,w⟩ := Read.evaluate (trans_image e c.transitive) G₀
  have eq {u} (j : E.mem u (e.j U)) : E.app v u = interpret E G₀ u :=
    (interprets _ _ _).choose_spec _ _ _ w j
  have r : ∀ z, E.mem z Y ↔ ∃ u, E.mem u (e.j U) ∧ E.app v u = z := by
    intro z
    unfold Y
    rw [visible_members vis]
    constructor
    · rintro ⟨x,⟨_,_,k⟩,rfl⟩
      have m := (e.mem _ _).mpr ((product_entry d _ _).mp k).1
      exact ⟨_,m,eq m⟩
    rintro ⟨u,j,rfl⟩
    obtain ⟨a,m,rfl⟩ := (e.members _ _).mp j
    obtain ⟨p,k⟩ := h.inhabited
    have n := (h.inside _ k).1
    exact ⟨_,⟨_,(own_iff c n).mpr k,(product_entry d _ _).mpr ⟨m,(c.maps.1.2 _ n).1⟩⟩,(eq j).symm⟩
  have t : E.Map v (e.j U) Y := ⟨w.map.1,fun x a => ⟨(r _).mpr ⟨x,a,rfl⟩,(w.map.2 _ a).2⟩⟩
  exact ZFCModel.trans (size_of_range t (fun _ j => (r _).mp j)) i

theorem NameSlice.domain_data (h : NameSlice M H A U f forms G)
    (vis : Visible e G₀ (ownFilter V A f G)) (k : keepsChecks V H A)
    (p : V.mem M.carrier A) (c : V.Product U U Z) :
    let X := interpret E G₀ (e.j Z)
    E.isTrans X ∧ E.sub (e.j U) X ∧ E.mem E.omega X ∧ Count E X ∧
      ∃ b, E.Map b E.omega X ∧ E.Onto b E.omega X := by
  intro X
  have old := h.old_subset vis k p c
  have m := old _ ((e.mem _ _).mpr (h.c.maps.1.2 _ h.c.hull.nat).1)
  rw [h.c.omega,e.natural] at m
  have z := local_size h.c e c vis h.gen
  exact ⟨h.transitive vis c,old,m,z,onto_of_small z ⟨_,m⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
