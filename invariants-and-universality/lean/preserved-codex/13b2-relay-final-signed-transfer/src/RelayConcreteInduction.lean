import RelayConcreteWays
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

theorem concrete_induction [Countable V.obj] (sys : System V P L T D₀ φ ψ) (d₀ : Offset V a f)
    (d : Cut V P a Q) (N : Presentation (internalOrder (cut_order sys.iter.orderOn d)))
    (b : Generic (internalOrder (cut_order sys.iter.orderOn d)) I)
    (t : (checkInclusion N b).j V.omegaTwo = (extension N b).omegaTwo)
    {X : (extension N b).obj}
    (w : Residual V P a I (checkInclusion N b) X)
    {P' L' S K g : (extension N b).obj} {φ' ψ' : Formula}
    (sys' : System (extension N b) P' L' S K φ' ψ')
    (k : reverseGraph (extension N b) g ((checkInclusion N b).j f)) (hc : CH V) :
    let e := checkInclusion N b
    ∀ z, (extension N b).mem z (extension N b).omegaTwo →
      levelWorks (extension N b) X (e.j L) P' L' g (e.j f) ((extension N b).app (e.j f) z) z := by
  intro e
  have : Countable (extension N b).obj := extension_countable N b
  have z₀ := d₀.absolute e t
  apply level_induction z₀
  intro z n ih
  rw [←t] at n
  obtain ⟨y,l,rfl⟩ := (e.members _ _).mp n
  have m := (d₀.map.2 _ l).1
  have s := d₀.matched l
  have v := s.above e t
  obtain ⟨R,c⟩ := cut_exists V P (V.app f y)
  obtain ⟨Z,u⟩ := residual_at sys.iter d d₀.start N b c s.first
  obtain ⟨Y,c'⟩ := cut_exists (extension N b) P' (e.j y)
  have r := residual_below c w u
  rw [map_at z₀.map ((e.graph _ _ _).mpr (d₀.map.2 _ l).2)]
  have step := concrete_ways sys s (.inl l) (.inl m) d N b t c u sys' c' k
    (fun x h => works_down (ih x h) r c'
      ((ordinal_up e (ord_mem V.laws.omegaTwo_spec.1.1 m)).1 _ ((v.exactSlots _ (v.small _ h)).mpr h))
      ((ordinal_up e (ord_mem V.laws.omegaTwo_spec.1.1 l)).1 _ h)) hc
  exact (works_iff (w.orderOn sys.iter.orderOn) sys'.iter.orderOn r c'
    (mountedSite (u.orderOn (cut_order sys.iter.orderOn c))) (mountedSite (cut_order sys'.iter.orderOn c'))).mpr step

end IU13B2.Dyadic.InternalTree.Loom
