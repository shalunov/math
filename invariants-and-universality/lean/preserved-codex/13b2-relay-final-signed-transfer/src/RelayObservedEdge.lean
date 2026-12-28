import RelayObservedQuotient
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

def EdgeAt (V : ZFCModel.{0}) (X T D p a v : V.obj) :=
  ∃ u r, V.atPair p a u ∧ V.mem r X ∧ Bank13B2.Prefix V p a r ∧
    V.atPair T r (V.ordered a u) ∧ V.atPair T r (V.ordered a v) ∧
      (u = v ∨ V.atPair D r (V.ordered a (V.ordered u v)))

theorem edge_at (it : Iteration V P L T D₀) (m : V.mem p P) (n : V.mem q P)
    (r : V.atPair L p q) (s : V.atPair q a v)
    (k : ∀ t, Bank13B2.Prefix V p a t → V.mem t X) : EdgeAt V X T D₀ p a v := by
  obtain ⟨_,_,b,y⟩ := it.supports _ n
  have a₀ := b _ ((y _).mp ⟨v,s⟩)
  have o := ord_mem V.laws.omegaTwo_spec.1.1 a₀
  have l := (it.order _ _ m n).mp r
  obtain ⟨u,h,d⟩ := l _ _ s
  obtain ⟨z,_,i,rfl,t⟩ := ((it.conditions _).mp m).2 _ _ h
  obtain ⟨w,_,j,rfl,f⟩ := ((it.conditions _).mp n).2 _ _ s
  have z₀ := prefix_condition it m o i
  have w₀ := prefix_condition it n o j
  have b₀ := (it.order _ _ z₀ w₀).mpr (both_prefixes o i j l)
  refine ⟨u,z,h,k z i,i,t,it.strengthen _ _ _ _ a₀ w₀ z₀ (prefix_early j)
    (prefix_early i) b₀ f,?_⟩
  rcases d with eq|⟨r',k',w'⟩
  · exact .inl eq
  exact .inr (same_prefix k' i ▸ w')

theorem EdgeAt.image (e : Inclusion V E) (h : EdgeAt V X T D p a v) :
    EdgeAt E (e.j X) (e.j T) (e.j D) (e.j p) (e.j a) (e.j v) := by
  obtain ⟨u,r,t,l,i,h,k,y⟩ := h
  refine ⟨_,_,(e.graph _ _ _).mpr t,(e.mem _ _).mpr l,prefix_image e i,?_,?_,?_⟩
  · rw [←e.ordered,e.graph]; exact h
  · rw [←e.ordered,e.graph]; exact k
  rw [←e.ordered,←e.ordered,e.graph]
  exact y.imp (congrArg e.j) id

end IU13B2.Dyadic.InternalTree.Loom
