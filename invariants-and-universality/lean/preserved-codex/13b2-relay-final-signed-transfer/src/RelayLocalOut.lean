import RelayLocalCopy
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

variable {F' B' : E.obj}

theorem Traced.copy_out (tr : Traced e X f i B' F' G) (b : Actual e Y j B' I)
    (m : p ∈ G) (u : V.mem q Y)
    (k : ∀ z w, V.atPair q z w → ∃ x v, V.atPair p x v ∧ V.atPair f x z)
    (c : copiesAt e X f p q F' B' G) : q ∈ I := by
  apply b.enter u
  intro z w a _
  obtain ⟨x,v,r,l⟩ := k _ _ a
  obtain ⟨y,d,n⟩ := tr.answer m r l
  exact ⟨y,(c _ _ _ _ r l a (fun _ t s => tr.prefix m t s) _).mp d,n⟩

theorem Actual.copy_out (tr : Actual e X i F' G) (b : Traced e Y g j F' B' I)
    (m : p ∈ G) (u : V.mem q Y)
    (k : ∀ z w, V.atPair q z w → ∃ x v, V.atPair p x v ∧ V.atPair f x z)
    (c : copiesAt e X f p q F' B' G) (one : ∀ x r z, V.atPair f x z → V.atPair g z r → x = r) :
    q ∈ I := by
  apply b.enter u
  intro z w r a v _
  obtain ⟨x,n,d,t⟩ := k _ _ a
  obtain rfl := one _ _ _ t v
  obtain ⟨y,l,h⟩ := tr.slot m d
  exact ⟨y,(c _ _ _ _ d t a (fun _ t' s => tr.prefix m t' s) _).mp l,h⟩

theorem full_passive (e : Inclusion V E)
    (h : ∀ x, support V p x → support V f x) (F' : E.obj) : passive e f p F' :=
  fun _ _ j k => (k (h _ ⟨_,j⟩)).elim

theorem old_passive (tr : Actual e X i F' G)
    (h : ∀ x, V.mem x V.omegaTwo → ¬ support V f x → V.mem x a)
    (s : V.sub i V.omegaTwo) (m : V.mem p X)
    (u : ∃ t ∈ G, Bank13B2.Prefix V p a t) : passive e f p F' := by
  obtain ⟨t,k,u⟩ := u
  intro x v r n
  exact tr.slot k ((restrict_pair u _ _).mpr ⟨r,h x (s _ (tr.caps p m _ ⟨_,r⟩)) n⟩)

end IU13B2.Dyadic.InternalTree.Loom
