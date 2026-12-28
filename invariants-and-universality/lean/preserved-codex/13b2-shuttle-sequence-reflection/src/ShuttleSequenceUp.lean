import ShuttleLadder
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

theorem index_down (e : Inclusion V E) (v : V.Map f n V.omegaOne)
    {u : E.obj} (s : beforeIndex E (e.j n) (e.j f) (e.j a) u) :
    ∃ x, beforeIndex V n f a x ∧ e.j x = u := by
  obtain ⟨r,_,h,l⟩ := s
  obtain ⟨x,i,rfl⟩ := (e.members _ _).mp r
  rw [←map_at (lift_map e v) h,lift_app e v i,e.mem] at l
  exact ⟨_,⟨i,_,(v.2 _ i).2,l⟩,rfl⟩

theorem SignSequence.up (s : SignSequence V n m f g k) (e : Inclusion V E)
    (o : e.j V.omegaOne = E.omegaOne) :
    SignSequence E (e.j n) (e.j m) (e.j f) (e.j g) (e.j k) := by
  have h := lift_map e s.pos
  have h' := lift_map e s.neg
  rw [o] at h h'
  refine ⟨h,h',⟨constraints_up s.tests.1 e,constraints_up s.tests.2 e⟩,?_,?_⟩
  · rw [←o]
    refine ⟨(lift_map e s.seq).1,?_⟩
    intro x u
    obtain ⟨x,u₀,rfl⟩ := (e.members _ _).mp u
    refine ⟨?_,((lift_map e s.seq).2 _ u).2⟩
    rw [lift_app e s.seq u₀]
    exact old_real e (s.seq.2 _ u₀).1
  intro a i
  rw [←o] at i
  obtain ⟨a,l,rfl⟩ := (e.members _ _).mp i
  rw [lift_app e s.seq l]
  constructor
  · intro x v
    obtain ⟨x,h,rfl⟩ := index_down e s.pos v
    exact (point_absolute s.tests.1 h.1 e _).mpr ((s.law _ l).1 _ h)
  intro x v
  obtain ⟨x,h,rfl⟩ := index_down e s.neg v
  exact fun p => (s.law _ l).2 _ h ((point_absolute s.tests.2 h.1 e _).mp p)

end IU13B2.Dyadic.InternalTree.Loom
