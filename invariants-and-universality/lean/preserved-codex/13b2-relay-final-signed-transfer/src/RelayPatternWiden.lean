import RelayPatternAdmitted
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem alphabet.enlarge (a : alphabet V J S)
    (c : Count V T) (t : ∀ x, V.mem x T → V.sub x S) :
    ∃ S', alphabet V J S' ∧ V.sub S S' ∧ V.sub T S' := by
  let S' := V.sUnion (V.pair S T)
  have i : V.sub S S' := fun _ z => (union_iff _ _ _ _).mpr (.inl z)
  have j : V.sub T S' := fun _ z => (union_iff _ _ _ _).mpr (.inr z)
  refine ⟨S',⟨union_bound (omegaInf V) a.small c,?_,i _ a.omega,i _ a.length,
    fun _ p _ l => i _ (a.words _ p _ l)⟩,i,j⟩
  intro x m y n
  rcases (union_iff _ _ _ _).mp m with v|v
  · exact i _ (a.transitive _ v _ n)
  exact i _ (t _ v _ n)

theorem alphabet.pairs (a : alphabet V J S) :
    ∃ S', alphabet V J S' ∧ V.sub S S' ∧
      ∀ x y, V.mem x S → V.mem y S → V.mem (V.pair x y) S' := by
  obtain ⟨T,t⟩ := family_exists V S
  obtain ⟨S',a',i,j⟩ := a.enlarge (finite_subsets a.small (fun _ m => (t _).mp m))
    (fun _ m => ((t _).mp m).1)
  refine ⟨S',a',i,fun x y m n => j _ ((t _).mpr ⟨?_,?_⟩)⟩
  · intro z k
    rcases (V.laws.pair_spec _ _ _).mp k with rfl|rfl
    · exact m
    exact n
  have e : V.pair x y = V.adjoin (V.adjoin V.empty x) y := by
    apply V.laws.ext
    intro z
    rw [V.laws.pair_spec,V.adjoin_iff,V.adjoin_iff,or_iff_right (V.laws.empty_spec _)]
  rw [e]
  exact finite_add (finite_add (empty_finite V))

theorem alphabet.ordered (a : alphabet V J S) :
    ∃ S', alphabet V J S' ∧ V.sub S S' ∧
      ∀ x y, V.mem x S → V.mem y S → V.mem (V.ordered x y) S' := by
  obtain ⟨_,b,i,j⟩ := a.pairs
  obtain ⟨_,c,k,z⟩ := b.pairs
  exact ⟨_,c,fun _ n => k _ (i _ n),fun _ _ m n => z _ _ (j _ _ m m) (j _ _ m n)⟩

end IU13B2.Dyadic.InternalTree.Loom
