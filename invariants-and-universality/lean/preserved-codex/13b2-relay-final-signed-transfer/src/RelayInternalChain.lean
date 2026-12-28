import RelayInternalWalk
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

theorem walk_later (o : OrderOn V P L) (t : V.Map g V.omega S) (s : V.sub S P)
    (a : ∀ n, V.mem n V.omega → V.atPair L (V.app g (V.succ n)) (V.app g n))
    (v : V.mem j V.omega) (u : V.mem i j) : V.atPair L (V.app g j) (V.app g i) := by
  have b : ∀ n, V.mem n V.omega → ∀ k x y,
      V.mem k n → V.atPair g k x → V.atPair g n y → V.atPair L y x := by
    refine V.induct (push g (V.env L))
      (fun r => ∀ k x y, V.mem k (r 0) → V.atPair (r 1) k x →
        V.atPair (r 1) (r 0) y → V.atPair (r 2) y x) (by int16410) ?_ ?_
    · exact fun _ _ _ e => (V.laws.empty_spec _ e).elim
    intro n m h k x y e z w
    change V.mem k (V.succ n) at e
    change V.atPair g k x at z
    change V.atPair g (V.succ n) y at w
    rw [←map_at t w,←map_at t z]
    rcases (V.mem_succ _ _).mp e with q|rfl
    · have good (l) (d : V.mem l V.omega) := s _ (t.2 l d).1
      exact o.transitive _ _ _ (good _ (V.laws.infinity.1.2 _ m)) (good _ m)
        (good _ (V.omega_ord.1 _ m _ q)) (a _ m)
        (h _ _ _ q (t.2 _ (V.omega_ord.1 _ m _ q)).2 (t.2 _ m).2)
    exact a _ m
  exact b _ v _ _ _ u (t.2 _ (V.omega_ord.1 _ v _ u)).2 (t.2 _ v).2

def walkFilter (V : ZFCModel.{0}) (S L g : V.obj) : Set V.obj :=
  {x | V.mem x S ∧ ∃ i, V.mem i V.omega ∧ V.atPair L (V.app g i) x}

theorem walk_visible (S L : V.obj) (t : V.Map g V.omega S) (A : V.obj) :
    InternalTrace (diagonal V) A (walkFilter V S L g) := by
  obtain ⟨B,h⟩ := V.cut S (push L (push g (V.env V.omega)))
    (fun s => ∃ i x, V.mem i (s 3) ∧ V.atPair (s 2) i x ∧ V.atPair (s 1) x (s 0)) (by int16410)
  refine ⟨B,fun x _ => (h x).trans ?_⟩
  constructor
  · rintro ⟨k,i,y,d,e,q⟩
    exact ⟨k,i,d,by rwa [map_at t e]⟩
  rintro ⟨k,i,d,e⟩
  exact ⟨k,i,_,d,(t.2 i d).2,e⟩

end IU13B2.Dyadic.InternalTree.Loom
