import RelayOld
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

theorem NameSlice.checked (h : NameSlice M H A U f forms G)
    (vis : Visible e G₀ (ownFilter V A f G)) (k : keepsChecks V H A)
    (p : V.mem M.carrier A) (m : V.mem x A) (n : V.mem a A) (j : Checked V M.carrier x a) :
    localValue e G₀ f a = collapsed e f x := by
  obtain ⟨T,t⟩ := collapsed_label_table h.c M.carrier
  obtain ⟨R,v,u⟩ := Read.evaluate (trans_image e h.c.transitive) G₀
  obtain ⟨B,b⟩ := E.cut (e.j U) (push (e.j U) (push (e.j T) (E.env v)))
    (fun s => ∃ a z, E.mem a (s 1) ∧ E.atPair (s 2) (s 0) a ∧ E.atPair (s 3) a z ∧ z ≠ s 0)
    (by int16410)
  change ∀ i, E.mem i B ↔ E.mem i (e.j U) ∧
    ∃ a z, E.mem a (e.j U) ∧ E.atPair (e.j T) i a ∧ E.atPair v a z ∧ z ≠ i at b
  have mem {x} (w : V.mem x A) := (collapse_cover h.c e).mpr ⟨_,w,rfl⟩
  have val {y} (w : V.mem y A) : E.app v (collapsed e f y) = localValue e G₀ f y :=
    (interprets _ _ _).choose_spec _ _ _ u (mem w)
  have fail {y c} (l : V.mem y A) (i : V.mem c A) (d : Checked V M.carrier y c)
      (r : localValue e G₀ f c ≠ collapsed e f y) : E.mem (collapsed e f y) B :=
    (b _).mpr ⟨mem l,_,_,mem i,(e.graph _ _ _).mpr ((t _ _ l i).mpr d),
      (u.map.2 _ (mem i)).2,fun w => r ((val i).symm.trans w)⟩
  by_contra z
  obtain ⟨i,d,w⟩ := E.laws.foundation B (fun e => E.laws.empty_spec _ (e ▸ fail m n j z))
  obtain ⟨l,_,_,a₀,c,q,o⟩ := (b _).mp d
  obtain ⟨y,y₀,rfl⟩ := (collapse_cover h.c e).mp l
  obtain ⟨s,s₀,rfl⟩ := (collapse_cover h.c e).mp a₀
  apply o
  rw [←map_at u.map q,val s₀]
  apply h.old_step vis k p y₀ s₀ ((t _ _ y₀ s₀).mp ((e.graph _ _ _).mp c))
  intro x b l i v j
  exact Classical.byContradiction fun z => w _ ((collapse_members h.c e y₀ _).mpr ⟨_,i,l,rfl⟩)
    (fail i v j z)

theorem NameSlice.old_subset (h : NameSlice M H A U f forms G)
    (vis : Visible e G₀ (ownFilter V A f G)) (k : keepsChecks V H A)
    (p : V.mem M.carrier A) (c : V.Product U U Z) :
    E.sub (e.j U) (interpret E G₀ (e.j Z)) := by
  intro x i
  obtain ⟨a,m,rfl⟩ := (collapse_cover h.c e).mp i
  obtain ⟨b,n,j⟩ := (k _ p).1 _ m
  exact ((h.model vis c).domain _).mpr ⟨_,n,h.checked vis k p m n j⟩

end IU13B2.Dyadic.InternalTree.Loom
