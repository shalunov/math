import ShuttleOldSquare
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem Tape.up (d : Tape V α X R β₀ f) (e : Inclusion V E) :
    Tape E (e.j α) (e.j X) (e.j R) (e.j β₀) (e.j f) := by
  have u := lift_map e d.map
  refine ⟨old_square e d.square,ordinal_up e d.ord,u,ord_onto e d.map d.onto,
    lift_inj e d.map d.inj,?_⟩
  intro x y i l
  obtain ⟨x',i',rfl⟩ := (e.members _ _).mp i
  obtain ⟨y',j',rfl⟩ := (e.members _ _).mp (pair_domain u l).2
  have t := (d.previous _ _ i' ((e.graph _ _ _).mp l)).2
  constructor
  · exact fun _ z _ => ⟨_,(u.2 _ z).2⟩
  intro j
  constructor
  · intro m
    obtain ⟨j₀,c,rfl⟩ := (e.members _ _).mp m
    obtain ⟨_,k,b,h⟩ := (t _).mp c
    exact ⟨_,(e.mem _ _).mpr k,(e.graph _ _ _).mpr b,(e.graph _ _ _).mpr h⟩
  rintro ⟨i₀,h,b,w⟩
  obtain ⟨_,q,rfl⟩ := (e.members _ _).mp h
  obtain ⟨_,_,rfl⟩ := (e.members _ _).mp (pair_domain u w).2
  exact (e.mem _ _).mpr ((t _).mpr ⟨_,q,(e.graph _ _ _).mp b,(e.graph _ _ _).mp w⟩)

theorem Marked.up (d : Marked V α X R β₀ f B T g x) (e : Inclusion V E) :
    Marked E (e.j α) (e.j X) (e.j R) (e.j β₀) (e.j f) (e.j B) (e.j T) (e.j g) (e.j x) := by
  refine ⟨d.addresses.up e,(transferSub e _ _).mpr d.bounded,?_,(e.mem _ _).mpr d.root,
    lift_map e d.map,ord_onto e d.map d.total,?_⟩
  · intro y a z b
    obtain ⟨_,m,rfl⟩ := (e.members _ _).mp a
    obtain ⟨_,n,rfl⟩ := (e.members _ _).mp b
    exact (e.mem _ _).mpr (d.trans _ m _ n)
  intro i j a b
  obtain ⟨_,m,rfl⟩ := (e.members _ _).mp a
  obtain ⟨_,n,rfl⟩ := (e.members _ _).mp b
  have r := (d.addresses.square.2.1 _).mpr ⟨_,_,m,n,rfl⟩
  rw [←e.ordered,lift_app e d.addresses.map r,lift_app e d.map m,lift_app e d.map n,
    e.mem,e.mem,d.bit _ _ m n]
  have eq (x y : V.obj) : x = y ↔ e.j x = e.j y := ⟨congrArg _,e.inj _ _⟩
  exact or_congr Iff.rfl (and_congr (eq _ _) (eq _ _))

end IU13B2.Dyadic.InternalTree.Loom
