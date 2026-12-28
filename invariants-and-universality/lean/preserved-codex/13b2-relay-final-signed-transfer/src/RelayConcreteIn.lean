import RelayConcreteStrict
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

theorem concrete_in [Countable V.obj] (sys : System V P L T D₀ φ ψ) (s : MatchedEnds V a f i j)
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
        ((extension N b).app ((checkInclusion N b).j f) z) z) (hc : CH V)
    {p x v y v₁ : (extension N b).obj}
    (r : graphCS (extension N b) p) (m : (extension N b).mem y ((checkInclusion N b).j i))
    (l : (extension N b).atPair p y v)
    (l' : (extension N b).atPair ((checkInclusion N b).j q) x v₁)
    (clock : (extension N b).atPair ((checkInclusion N b).j f) y x)
    (u : readsSlots sys.iter (slotRequest true) a₁ q)
    (key : pinnedKey V P (V.ordered a τ) a₁)
    (data : b.name τ = packets (extension N b) Y ((checkInclusion N b).j f) p) :
    let e := checkInclusion N b
    let M := mountedSite (w.orderOn (cut_order sys.iter.orderOn c))
    let M' := mountedSite (cut_order sys'.iter.orderOn c')
    linkedName M' M S K (e.j T) (e.j D₀) (e.j f) g y x v v₁ := by
  intro e M M'
  have z := s.above e t
  have : Countable (extension N b).obj := extension_countable N b
  obtain ⟨y₀,m₀,rfl,rfl⟩ := s.original e m clock
  obtain ⟨x',t₁,j₀,n,rfl⟩ := old_entries e l'
  obtain rfl := e.inj _ _ n
  obtain ⟨U,p₁,_,_,v₀,p',r₀⟩ := level_together sys s h h' d N b t c w sys' c' k ih y₀ m₀
  refine ⟨_,_,_,_,r₀.swap,?_⟩
  intro J g' G h₀ eq toB toG pr
  have j₁ := (s.map.2 _ (s.small _ m₀)).1
  have sub := (s.toOffset.matched (s.small _ m₀)).first
  obtain ⟨G',gen,eq',rfl⟩ := old_get sys (.inl j₁) p₁ d s.start sub b v₀ g'
  subst I
  obtain ⟨_,d₁⟩ := r₀.toSide.reads h₀
  obtain ⟨_,d₂⟩ := r₀.fromSide.reads g'
  let H := Cross.graph (cut_order sys.iter.orderOn p₁)
  have pre : Cut V H.carrier a Q := by
    unfold H; rw [graph_carrier]; exact cut_under p₁ d sub
  have small : V.sub H.carrier P := by
    unfold H; rw [graph_carrier]; exact fun _ a₀ => ((p₁ _).mp a₀).1
  exact read_inverse sys.iter u j₀ p₁ H gen N b pre (Cross.graph _) g' (Cross.graph _) h₀
    toB toG d₁ d₂ r r₀.toSide.ord l pr clock (fun _ b₀ => z.toOffset.bijection b₀ clock)
    r₀.toSide.cut (omega_two sys hc (.inl j₁) p₁ H gen) t (key H gen small) data eq

end IU13B2.Dyadic.InternalTree.Loom
