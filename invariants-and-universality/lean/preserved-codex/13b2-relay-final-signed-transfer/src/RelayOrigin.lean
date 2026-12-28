import RelayRunInduction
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

theorem singleton_entry (V : ZFCModel.{0}) (p b : V.obj) :
    ∀ x y, V.atPair (V.singleton (V.ordered p b)) x y ↔ x = p ∧ y = b := by
  intro x y
  constructor
  · intro a
    exact ordered_inj (M := V) (((V.laws.pair_spec _ _ _).mp a).elim id id)
  rintro ⟨rfl,rfl⟩
  exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)

theorem one_row (p₀ : V.mem p A) (b₀ : V.mem b X) :
    boundedRows V A X (V.singleton (V.ordered p b)) :=
  fun _ e => ⟨_,_,p₀,b₀,((V.laws.pair_spec _ _ _).mp e).elim id id⟩

theorem one_hit (p : V.obj) (b₀ : b ∈ G) :
    ∀ x, x ∈ projectedHit V (V.singleton (V.ordered p b)) G ↔ x = p := by
  intro x
  constructor
  · rintro ⟨_,_,j⟩
    exact ((singleton_entry _ _ _ _ _).mp j).1
  rintro rfl
  exact ⟨_,b₀,(singleton_entry _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩

theorem init_agenda (it : Iteration V P L T D₀) (z : V.mem V.empty A)
    (c : Cut V P V.empty Q) (m : V.mem p P) (a : V.mem p A) :
    preparedAt V P L A V.empty Q Q V.empty (V.singleton (V.ordered V.empty V.empty))
      (V.singleton (V.ordered p V.empty)) := by
  have v := blank_at it c
  refine ⟨v,one_row z v,one_row a v,?_⟩
  intro o G g j
  have k := one_hit V.empty j
  have h := one_hit p j
  have r := (cut_order it.orderOn c).refl _ v
  refine ⟨⟨?_,⟨_,(k _).mpr rfl⟩,?_,?_,?_⟩,
    ⟨p,m,a,(h _).mpr rfl,fun _ l => (h _).mp l⟩,?_⟩
  · intro x i
    rw [(k _).mp i]
    exact ⟨z,v⟩
  · exact fun _ _ _ _ t _ => (k _).mpr (null_unique it c t)
  · intro x i y t
    rw [(k _).mp i,(k _).mp t]
    exact ⟨_,(k _).mpr rfl,r,r⟩
  · intro d _ u
    obtain ⟨x,l,_⟩ := u.2 _ v
    have x₀ := null_unique it c (u.1 _ l)
    exact ⟨x,(k _).mpr x₀,by rw [x₀]; exact z,l⟩
  intro y i x h'
  rw [(h _).mp i] at h'
  apply (k _).mpr
  apply V.laws.ext
  intro t
  refine ⟨fun e => ?_,fun e => (V.laws.empty_spec _ e).elim⟩
  obtain ⟨_,_,_,_,n⟩ := (h' _).mp e
  exact (V.laws.empty_spec _ n).elim

end IU13B2.Dyadic.InternalTree.Loom
