import RelayOffsetMap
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

theorem Offset.first (d : Offset V a f) : V.app f V.empty = a := by
  have k := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _
    (V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1)
  exact V.laws.ext _ _ (fun _ => (d.row _ k _).trans
    (or_iff_left (fun ⟨_,h,_⟩ => V.laws.empty_spec _ h)))

theorem Offset.after (d : Offset V a f) (j : V.mem i V.omegaTwo) : ¬ V.mem (V.app f i) a :=
  fun h => not_self ((d.row _ j _).mpr (.inl h))

theorem Offset.unique (d : Offset V a f) : V.InjOn f V.omegaTwo := by
  intro x y i j eq
  rcases V.laws.omegaTwo_spec.1.1.2.2 _ _ i j with w|w|w
  · exact w
  · have q := d.strict j w
    rw [eq] at q
    exact (not_self q).elim
  have q := d.strict i w
  rw [eq] at q
  exact (not_self q).elim

theorem Offset.onto (d : Offset V a f) (j : V.mem i V.omegaTwo) (h : ¬V.mem i a) :
    ∃ x, V.mem x V.omegaTwo ∧ V.app f x = i := by
  have q := next_coord j
  have v := d.lower q i ((V.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨x,u,t⟩ := ((d.row _ q _).mp v).resolve_left h
  exact ⟨x,V.laws.omegaTwo_spec.1.1.1 _ q _ u,t⟩

theorem Offset.succ (d : Offset V a f) (j : V.mem i V.omegaTwo) :
    V.app f (V.succ i) = V.succ (V.app f i) := by
  apply V.laws.ext
  intro z
  rw [d.row _ (next_coord j),V.mem_succ,d.row _ j]
  constructor
  · rintro (l|⟨k,b,rfl⟩)
    · exact .inl (.inl l)
    rcases (V.mem_succ _ _).mp b with q|rfl
    · exact .inl (.inr ⟨k,q,rfl⟩)
    exact .inr rfl
  rintro ((l|⟨k,b,rfl⟩)|rfl)
  · exact .inl l
  · exact .inr ⟨k,(V.mem_succ _ _).mpr (.inl b),rfl⟩
  exact .inr ⟨i,(V.mem_succ _ _).mpr (.inr rfl),rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
