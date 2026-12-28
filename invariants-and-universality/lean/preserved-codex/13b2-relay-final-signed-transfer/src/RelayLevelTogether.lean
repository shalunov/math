import RelayLevelRestrict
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

theorem level_together [Countable V.obj] (sys : System V P L T D₀ φ ψ) (s : MatchedEnds V a f i j)
    (h : finalOrLess V i) (h' : finalOrLess V j)
    (d : Cut V P a Q) (N : Presentation (internalOrder (cut_order sys.iter.orderOn d)))
    (b : Generic (internalOrder (cut_order sys.iter.orderOn d)) I)
    (t : (checkInclusion N b).j V.omegaTwo = (extension N b).omegaTwo)
    (c : Cut V P j R) {X : (extension N b).obj}
    (w : Residual V R a I (checkInclusion N b) X)
    {P' L' S K Y g : (extension N b).obj} {φ' ψ' : Formula}
    (sys' : System (extension N b) P' L' S K φ' ψ') (c' : Cut (extension N b) P' ((checkInclusion N b).j i) Y)
    (k : reverseGraph (extension N b) g ((checkInclusion N b).j f))
    (ih : ∀ z, (extension N b).mem z ((checkInclusion N b).j i) →
      levelWorks (extension N b) X ((checkInclusion N b).j L) Y L' g ((checkInclusion N b).j f)
        ((extension N b).app ((checkInclusion N b).j f) z) z) (y : V.obj) (u : V.mem y i) :
    let e := checkInclusion N b
    let M := mountedSite (w.orderOn (cut_order sys.iter.orderOn c))
    let M' := mountedSite (cut_order sys'.iter.orderOn c')
    ∃ U, ∃ p : Cut V P (V.app f y) U, ∃ Z Y' : (extension N b).obj,
      ∃ m : Residual V U a I e Z, ∃ p' : Cut (extension N b) P' (e.j y) Y',
        Together M M' (Cross.graph (m.orderOn (cut_order sys.iter.orderOn p)))
          (Cross.graph (cut_order sys'.iter.orderOn p')) (e.j T) (e.j D₀) S K g (e.j f)
            (e.j (V.app f y)) (e.j y) := by
  intro e M M'
  have z := s.above e t
  have : Countable (extension N b).obj := extension_countable N b
  have l := s.small _ u
  have n := (s.exactSlots _ l).mpr u
  have m₀ := (s.toOffset.matched l).first
  have u' := (e.mem _ _).mpr u
  obtain ⟨U,p⟩ := cut_exists V P (V.app f y)
  obtain ⟨Z,m⟩ := residual_at sys.iter d s.start N b p m₀
  obtain ⟨Y',p'⟩ := cut_exists (extension N b) P' (e.j y)
  have r := old_open sys h' c d s.start s.first N b w p n m₀ m
  have r' := fresh_segment sys' (h.image e t) c' p' u'
  refine ⟨U,p,Z,Y',m,p',r,r',?_,?_,?_⟩
  · have v := (s.toOffset.matched l).above e t
    exact fun _ _ a₀ b₀ => (v.slots_iff ((k _ _).mp b₀)).mp a₀
  · have v := (s.toOffset.matched l).above e t
    exact fun _ _ a₀ b₀ => (v.slots_iff b₀).mpr a₀
  have a₀ := ih _ u'
  rw [map_at z.map ((e.graph _ _ _).mpr (s.map.2 _ l).2)] at a₀
  apply (works_iff (w.orderOn (cut_order sys.iter.orderOn c)) (cut_order sys'.iter.orderOn c')
    (residual_below (cut_under c p (h'.ord.1 _ n)) w m)
    (cut_under c' p' ((h.image e t).ord.1 _ u')) _ _).mp a₀

end IU13B2.Dyadic.InternalTree.Loom
