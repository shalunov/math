import RelayGameSink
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

def compares (V : ZFCModel.{0}) (π : V.obj)
    (P Q : V.obj → V.obj → V.obj → V.obj → Prop) (x y p q r s : V.obj) :=
  (sinkTest V π x r ∧ P x y p s) ∨ (¬sinkTest V π x p ∧ Q x y q s)

theorem compare_quantifiers (d : Grid V π) (k : splitChart V π f g)
    (P Q : V.obj → V.obj → V.obj → V.obj → Prop) (x y : V.obj) {p : Prop}
    (a : p ↔ ∃ u, V.mem u (C V) ∧ ∀ v, V.mem v (C V) → P x y u v)
    (b : ¬p ↔ ∃ u, V.mem u (C V) ∧ ∀ v, V.mem v (C V) → Q x y u v) :
    (relationWF V V.omega π x ↔ p) ↔
      ∃ u, V.mem u (C V) ∧ ∀ v, V.mem v (C V) →
        compares V π P Q x y (V.app f u) (V.app g u) (V.app f v) (V.app g v) := by
  have o : V.mem V.empty (C V) := digit_is_real V.laws.infinity.1.1
  rw [sinkTest.iff]
  constructor
  · intro e
    by_cases l : p
    · obtain ⟨u,m,w⟩ := a.mp l
      obtain ⟨z,n,r,_⟩ := k.onto d m o
      refine ⟨_,n,?_⟩
      intro v h
      rw [r]
      exact .inl ⟨e.mpr l _ (k.1.1.2 _ h).1,w _ (k.2.1.1.2 _ h).1⟩
    obtain ⟨u,m,w⟩ := b.mp l
    have no := mt e.mp l
    push Not at no
    obtain ⟨i,j,t⟩ := no
    obtain ⟨z,n,r,s⟩ := k.onto d j m
    refine ⟨_,n,?_⟩
    intro v h
    rw [r,s]
    exact .inr ⟨t,w _ (k.2.1.1.2 _ h).1⟩
  rintro ⟨z,m,h⟩
  have all (i j) (r : V.mem i (C V)) (s : V.mem j (C V)) :
      compares V π P Q x y (V.app f z) (V.app g z) i j := by
    obtain ⟨v,w,q,l⟩ := k.onto d r s
    rw [←q,←l]
    exact h v w
  constructor
  · intro t
    apply a.mpr
    exact ⟨_,(k.1.1.2 _ m).1,fun _ s => ((all _ _ o s).resolve_right
      (fun l => l.1 (t _ (k.1.1.2 _ m).1))).2⟩
  intro l i r
  by_contra t
  exact b.mpr ⟨_,(k.2.1.1.2 _ m).1,fun _ s => ((all _ _ r s).resolve_left
    (fun j => t j.1)).2⟩ l

end IU13B2.Dyadic.InternalTree.Loom
