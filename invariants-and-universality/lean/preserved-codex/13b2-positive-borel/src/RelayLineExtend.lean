import RelayLineTwin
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

theorem fillGaps.local (h : fillGaps V A f p F) (d : COpen V A)
    (c : ContinuousBits V f) : localWords V F := by
  intro x a n m
  by_cases b : V.mem x A
  · obtain ⟨_,r⟩ := gap.exists d b
    exact h.inside a r m
  obtain ⟨k,e,z⟩ := continuous_word c n m
  obtain ⟨j,s⟩ := exceptionDepth.exists a e
  refine ⟨j,s.1,?_⟩
  intro y t r
  rw [h.keep _ a b]
  by_cases g : V.mem y A
  · obtain ⟨w,l⟩ := gap.exists d g
    have lt := l.deep a b s.1 r
    obtain ⟨u,v,i,o,B⟩ := borders.make V y l.1
    obtain ⟨_,q⟩ := stride.exists l.1
    obtain ⟨_,_,_,q'⟩ := onCell.read h.boundary.map q i o B (h.useCell _ _ t l)
    have near (U) (i' : V.mem U (C V)) (t' : MatchesWord V y U w) :
        MatchesWord V (V.app f x) (V.app p U) n := by
      obtain ⟨_,a',b',r'⟩ := h.boundary.choice _ i'
      rw [r']
      have ne : x ≠ U := by
        intro u'
        exact b (u'.symm ▸ l.2.1 _ i' t')
      exact z _ _ _ _ a a' (c.1.2 _ a).2 (c.1.2 _ a').2
        (s.close e i' (bits_trans r (InternalTree.shrink t' (InternalTree.left l.1 lt))) ne b')
    exact q'.near (h.boundary.map.2 _ i).1 (h.boundary.map.2 _ o).1
      (h.map.2 _ t).1 m (near _ i B.1) (near _ o B.2.1)
  rw [h.keep _ t g]
  exact z _ _ _ _ a t (c.1.2 _ a).2 (c.1.2 _ t).2 (InternalTree.shrink r s.2.1)

theorem interval_extension (h : binaryInterval V X b) (d : COpen V A) (c : ContinuousBits V f)
    (zero : ∀ x, V.mem x (C V) → ¬V.mem x A → Eventual V V.omega x → V.app f x = V.empty) :
    ∃ F, V.Map F (C V) (C V) ∧ localWords V F ∧
      (∀ x, V.mem x (C V) → ¬ V.mem x A → V.app F x = V.app f x) ∧
      ∀ x y, V.mem x (C V) → V.mem y (C V) → V.app b x = V.app b y →
        V.app b (V.app F x) = V.app b (V.app F y) := by
  obtain ⟨p,r⟩ := boundaryValues.exists h c.1 zero
  obtain ⟨F,t⟩ := fillGaps.exists d c.1 r
  exact ⟨F,t.map,t.local d c,t.keep,fun _ _ i j => t.respects i j d h⟩

end IU13B2.Dyadic.InternalTree.Loom
