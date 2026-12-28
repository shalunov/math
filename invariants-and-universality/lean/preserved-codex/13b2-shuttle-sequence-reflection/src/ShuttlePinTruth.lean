import ShuttlePinTree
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

theorem pin_edge (e : Inclusion V E) (R x y : V.obj) :
    E.atPair (e.j R) (e.j x) (e.j y) ↔ V.atPair R x y := by
  change E.mem (E.ordered (e.j x) (e.j y)) (e.j R) ↔ V.mem (V.ordered x y) R
  rw [←e.ordered,e.mem]

variable {Y' : E.obj}

theorem pin_choices (b : Solved E (e.j X) (e.j R) (e.j K) (e.j J) Y')
    (i : ∀ x, V.mem x F → E.mem (e.j x) Y') : Choices V X R J F := by
  refine ⟨fun _ a => (e.mem _ _).mp (b.1.1 _ (i _ a)),?_⟩
  intro x h
  have d := b.1.2 _ (i _ h)
  refine ⟨fun j => d.1 ((e.mem _ _).mpr j),?_⟩
  rintro ⟨y,m,v⟩
  exact d.2 ⟨_,i _ m,(pin_edge e _ _ _).mpr v⟩

theorem pin_add (b : Solved E (e.j X) (e.j R) (e.j K) (e.j J) Y')
    (i : ∀ x, V.mem x F → E.mem (e.j x) Y') (a : V.mem x X) :
    ∃ H, V.sub F H ∧ (∀ y, V.mem y H → E.mem (e.j y) Y') ∧ CoversAt V R K H x := by
  have add (y) (t : E.mem (e.j y) Y') : V.sub F (V.adjoin F y) ∧
      ∀ z, V.mem z (V.adjoin F y) → E.mem (e.j z) Y' := by
    refine ⟨fun _ m => (V.adjoin_iff _ _ _).mpr (.inl m),?_⟩
    intro z l
    rcases (V.adjoin_iff _ _ _).mp l with q|rfl
    · exact i _ q
    exact t
  rcases b.2 _ ((e.mem _ _).mpr a) with q|⟨n,y,l,r⟩
  · exact ⟨_,(add x q).1,(add x q).2,.inl ((V.adjoin_iff _ _ _).mpr (.inr rfl))⟩
  obtain ⟨y,_,rfl⟩ := (e.members _ _).mp (b.1.1 _ l)
  exact ⟨_,(add y l).1,(add y l).2,.inr ⟨fun m => n ((e.mem _ _).mpr m),_,
    (V.adjoin_iff _ _ _).mpr (.inr rfl),(pin_edge _ _ _ _).mp r⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
