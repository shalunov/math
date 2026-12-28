import RelayClimbReflected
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

structure alphabet (V : ZFCModel.{0}) (J A : V.obj) : Prop where
  small : Count V A
  transitive : V.isTrans A
  omega : V.mem V.omega A
  length : V.mem J A
  words : ∀ k, V.mem k V.omega → ∀ u, V.sub u k → V.mem u A

theorem union_transitive (a : V.isTrans X) (b : V.isTrans Y) :
    V.isTrans (V.sUnion (V.pair X Y)) := by
  intro x i y j
  rw [union_iff] at i ⊢
  exact i.imp (fun m => a _ m _ j) (fun m => b _ m _ j)

theorem successor_transitive (a : V.isTrans X) : V.isTrans (V.succ X) := by
  intro y j z i
  apply (V.mem_succ _ _).mpr
  rcases (V.mem_succ _ _).mp j with w|rfl
  · exact .inl (a _ w _ i)
  exact .inl i

theorem alphabet.make (a : V.mem J V.omegaOne) : ∃ A, alphabet V J A := by
  obtain ⟨T,t,m⟩ := StemCode.words V
  have w : V.isTrans T := by
    intro x i y j
    obtain ⟨k,n,b⟩ := (t _).mp i
    exact (t _).mpr ⟨y,V.omega_ord.1 _ n _ (b _ j),fun _ h => h⟩
  have u := union_transitive w (successor_transitive V.omega_ord.1)
  have v := union_bound (omegaInf V) m (succ_small (V.refl_bound _))
  have l := (ord_mem V.laws.omegaOne_spec.1.1 a).1
  refine ⟨_,union_bound (omegaInf V) v (succ_small (below_one a)),
    union_transitive u (successor_transitive l),?_,?_,?_⟩
  · exact (union_iff _ _ _ _).mpr (.inl ((union_iff _ _ _ _).mpr
      (.inr ((V.mem_succ _ _).mpr (.inr rfl)))))
  · exact (union_iff _ _ _ _).mpr (.inr ((V.mem_succ _ _).mpr (.inr rfl)))
  intro k n y h
  exact (union_iff _ _ _ _).mpr (.inl ((union_iff _ _ _ _).mpr (.inl ((t _).mpr ⟨k,n,h⟩))))

end IU13B2.Dyadic.InternalTree.Loom
