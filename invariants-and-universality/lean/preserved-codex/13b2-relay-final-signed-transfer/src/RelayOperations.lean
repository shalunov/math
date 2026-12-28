import RelayView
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

theorem PrefixView.algebra [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (u : algebraSentence ∈ l) : SetAlgebra E (readDomain e D G₀) := by
  apply (algebra_sentence v.realized.1 (localValue e G₀ f ∘ V.env V.omega)).mp
  apply v.transfer u (fun _ => v.w.c.hull.nat)
  intro B b I g'
  have a := ambient_algebra s₁.site (s₁.before g') v.large v.carrier b
  exact (algebra_sentence a.trans _).mpr a

def admitsCut (V : ZFCModel.{0}) (H : V.obj) (φ : Formula) :=
  ∀ x, V.mem x H → ∀ s : Nat → V.obj, (∀ i, V.mem (s i) H) →
    ∃ B, V.mem B H ∧ ∀ z, V.mem z B ↔ V.mem z x ∧ Sat V H (push z s) φ

theorem PrefixView.separates [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (u : cutSentence φ ∈ l) : admitsCut E (readDomain e D G₀) φ := by
  intro x i s w
  have r := v.realized.2.2.2.2.2
  obtain ⟨a,m,rfl⟩ := (r x).mp i
  choose y j z using fun k => (r _).mp (w k)
  have eq : s = localValue e G₀ f ∘ y := funext fun k => (z k).symm
  subst s
  apply (cut_sentence v.realized.1 i _ _).mp
  have eq (X : Type) (t : V.obj → X) : t ∘ push a y = push (t a) (t ∘ y) := by
    funext k; cases k <;> rfl
  rw [← eq]
  have mem (k) : V.mem (push a y k) A := by cases k with
    | zero => exact m
    | succ k => exact j k
  apply v.transfer u mem
  intro B b I g'
  have t := s₁.before g'
  have q := (ambient_semantics s₁.site t b).domain
  refine Eq.mpr (congrArg (fun r : Nat → t.Domain => Sat (extension s₁.site t) (t.name B) r (cutSentence φ)) (eq _ t.name)) ?_
  exact ambient_separates (ambient_transitive s₁.site t v.large.transitive b)
    (ambient_subsets s₁.site t v.large v.carrier b)
    ((q _).mpr ⟨_,v.w.c.hull.inside _ m,rfl⟩) _ _

end IU13B2.Dyadic.InternalTree.Loom
