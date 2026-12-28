import ShuttleAddresses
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

structure Tape (V : ZFCModel.{0}) (α X R β₀ f : V.obj) : Prop where
  square : ordinalSquare V α X R
  ord : V.Ordinal β₀
  map : V.Map f X β₀
  onto : V.Onto f X β₀
  inj : V.InjOn f X
  previous : Segment V X R f

theorem tape_exists (o : V.Ordinal α) : ∃ X R β₀ f, Tape V α X R β₀ f := by
  obtain ⟨X,R,d⟩ := square_exists o
  obtain ⟨Y,f,m,v,s⟩ := square_total d
  have eq (x y) (a : V.mem x X) : V.mem y (V.app f x) ↔
      ∃ z, V.mem z X ∧ V.atPair R x z ∧ V.app f z = y := by
    rw [(s _ _ a (m.2 _ a).2).2]
    exact exists_congr fun _ => and_congr_right fun k => and_congr_right fun _ =>
      ⟨map_at m,fun p => p ▸ (m.2 _ k).2⟩
  have step (x y) (a : V.mem x X) (b : V.mem y X) (e : V.atPair R x y) :
      V.mem (V.app f y) (V.app f x) := (eq _ _ a).mpr ⟨_,b,e,rfl⟩
  refine ⟨X,R,Y,f,d,⟨?_,?_,?_⟩,m,v,?_,s⟩
  · intro x i y j
    obtain ⟨_,a,rfl⟩ := v x i
    obtain ⟨_,b,_,rfl⟩ := (eq _ _ a).mp j
    exact (m.2 _ b).1
  · intro x i y j z k
    obtain ⟨_,a,rfl⟩ := v x i
    obtain ⟨_,b,w,rfl⟩ := (eq _ _ a).mp j
    obtain ⟨_,c,h,rfl⟩ := (eq _ _ b).mp k
    exact step _ _ a c (square_trans d a b c w h)
  · intro x y i j
    obtain ⟨_,a,rfl⟩ := v x i
    obtain ⟨_,b,rfl⟩ := v y j
    rcases square_line d a b with rfl|e|e
    · exact .inl rfl
    · exact .inr (.inr (step _ _ a b e))
    exact .inr (.inl (step _ _ b a e))
  intro x y a b l
  rcases square_line d a b with e|e|e
  · exact e
  · have k := step _ _ a b e
    rw [l] at k
    exact (not_self k).elim
  have k := step _ _ b a e
  rw [l] at k
  exact (not_self k).elim

end IU13B2.Dyadic.InternalTree.Loom
