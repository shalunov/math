import RelaySourceRound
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

theorem Traced.image {B F : E.obj} {u : Inclusion V W₀}
    (t : Traced e X f i B F G) (s : Inclusion E W₀) (k : ∀ x, s.j (e.j x) = u.j x) :
    Traced u X f i (s.j B) (s.j F) G := by
  refine ⟨t.bound,t.caps,seen_map e s k t.seen,?_,?_⟩
  · exact k X ▸ sub_image_of s t.sub
  have w := t.law.image s
  rw [k,k,k] at w
  exact w

theorem reverse_inside
    (M : Presentation O) (M' : Presentation O') (g₀ : Generic O G) (b : Generic O' I)
    (s : G = recoverAt M M' f i b)
    (u : reveals V G I) (v : reveals V I G)
    (o : V.Ordinal i) (h : ∀ p, V.mem p M.carrier → early V p i)
    (p : Actual (checkInclusion M' b) M'.carrier j (filterObj M' b) I)
    (r : ∀ x, V.mem x j → ∃ z, V.atPair g x z ∧ V.atPair f z x)
    (a : ∀ x, V.mem x j → ∃ Q, Cut V M'.carrier x Q ∧
      segment V (recoverAt M' M g j g₀) Q = segment V I Q) :
    recoverAt M' M g j g₀ ⊆ I := by
  obtain ⟨F,t⟩ := traced_exists M M' b o h f
  rw [←s] at t
  obtain ⟨H,y⟩ := traced_exists M' M g₀ p.bound p.caps g
  obtain ⟨l,_,k,q,_⟩ := observed_iso M g₀ M' b u v t.seen
  have w := y.image l k
  rw [q] at w
  apply t.reverse_inside p w r
  intro x m
  obtain ⟨Q,c,d⟩ := a x m
  exact agrees_filters _ w.seen p.seen c (fun _ l => w.inside l) p.sub d

end IU13B2.Dyadic.InternalTree.Loom
