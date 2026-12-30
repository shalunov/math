import RelayLineCell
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

structure fillGaps (V : ZFCModel.{0}) (A f p F : V.obj) : Prop where
  map : V.Map F (C V) (C V)
  boundary : boundaryValues V A f p
  keep : ∀ x, V.mem x (C V) → ¬V.mem x A → V.app F x = V.app f x
  useCell : ∀ x k, V.mem x (C V) → gap V V.omega (C V) A x k →
    onCell V V.omega V.empty (C V) p x (V.app F x) k

theorem dLineGap (V : ZFCModel.{0}) (o c A x k : Nat) :
    V.D (fun s => gap V (s o) (s c) (s A) (s x) (s k)) := by
  unfold gap MatchesWord
  int16410

theorem fillGaps.exists (d : COpen V A) (w : V.Map f (C V) (C V)) (r : boundaryValues V A f p) :
    ∃ F, fillGaps V A f p F := by
  obtain ⟨_,e⟩ := V.relate (C V) (C V)
    (push A (push f (push V.omega (push (C V) (push V.empty (V.env p))))))
    (fun s => (¬V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) ∨
      ∃ k, gap V (s 4) (s 5) (s 2) (s 0) k ∧ onCell V (s 4) (s 6) (s 5) (s 7) (s 0) (s 1) k)
    (by repeat first | apply dLineGap | apply dOnCell | apply D.some | apply D.both |
          apply D.either | apply D.neg | apply D.atom | apply D.atPair)
  change V.Rel (C V) (C V) _ (fun x y => (¬V.mem x A ∧ V.atPair f x y) ∨
    ∃ k, gap V V.omega (C V) A x k ∧ onCell V V.omega V.empty (C V) p x y k) at e
  obtain ⟨F,m,t⟩ := select e (by
    intro x i
    by_cases b : V.mem x A
    · obtain ⟨k,c⟩ := gap.exists d b
      obtain ⟨y,a,q⟩ := onCell.exists r.map x c.1
      exact ⟨y,a,.inr ⟨k,c,q⟩⟩
    exact ⟨_,(w.2 _ i).1,.inl ⟨b,(w.2 _ i).2⟩⟩)
  refine ⟨F,m,r,?_,?_⟩
  · intro x i b
    rcases t _ i with g|⟨_,h,_⟩
    · exact (map_at w g.2).symm
    exact (b (h.2.1 _ i (bits_refl _ _ _))).elim
  intro x k i z
  rcases t _ i with g|⟨_,h,q⟩
  · exact (g.1 (z.2.1 _ i (bits_refl _ _ _))).elim
  exact h.unique z ▸ q

theorem fillGaps.edge (h : fillGaps V A f p F) (a : V.mem x (C V))
    (z : ∀ k, gap V V.omega (C V) A x k →
      flatAfter V V.omega x k False ∨ flatAfter V V.omega x k True) (d : COpen V A) :
    V.app F x = V.app p x := by
  by_cases b : V.mem x A
  · obtain ⟨k,m⟩ := gap.exists d b
    obtain ⟨u,v,e,t,s⟩ := borders.make V x m.1
    obtain ⟨w,c⟩ := stride.exists m.1
    obtain ⟨j,n,r,g⟩ := onCell.read h.boundary.map c e t s (h.useCell _ _ a m)
    rcases z _ m with l|l
    · have eq := flatAfter.unique a e l s.low s.1
      rw [r.left c n l] at g
      exact (g.first (h.boundary.map.2 _ e).1).trans (congrArg (V.app p) eq.symm)
    have eq := flatAfter.unique a t l s.high s.2.1
    rw [r.right c n l] at g
    exact (g.last (h.boundary.map.2 _ t).1).trans (congrArg (V.app p) eq.symm)
  exact (h.keep _ a b).trans (h.boundary.keep _ a b).symm

end IU13B2.Dyadic.InternalTree.Loom
