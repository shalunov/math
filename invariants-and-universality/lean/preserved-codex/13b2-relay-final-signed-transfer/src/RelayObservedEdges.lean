import RelayObservedEdge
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

def hasEdges (V : ZFCModel.{0}) (X L T D f : V.obj) :=
  ∀ p q a v, V.mem p X → V.mem q X → V.atPair L p q → V.atPair q a v → support V f a →
    EdgeAt V X T D p a v

theorem prefix_inside (it : Iteration V P L T D₀) (d : Cut V P j R)
    (p₀ : V.mem p R) (i₀ : V.mem i V.omegaTwo) (h : Bank13B2.Prefix V p i t) : V.mem t R := by
  obtain ⟨m,n⟩ := (d _).mp p₀
  exact (d t).mpr ⟨prefix_condition it m (ord_mem V.laws.omegaTwo_spec.1.1 i₀) h,
    fun _ ⟨_,k⟩ => n _ ⟨_,((h _).mp k).1⟩⟩

theorem section_edges (it : Iteration V P L T D₀) (d : Cut V P j R) (f : V.obj) :
    hasEdges V R L T D₀ f := by
  intro p q i v m n l h _
  obtain ⟨_,_,b,k⟩ := it.supports _ ((d _).mp n).1
  exact edge_at it ((d _).mp m).1 ((d _).mp n).1 l h
    (fun _ r => prefix_inside it d m (b _ ((k _).mp ⟨_,h⟩)) r)

theorem residual_edges (it : Iteration V P L T D₀) (d : Cut V P j R)
    {X f : E.obj} (w : Residual V R a G e X)
    (r : ∀ i, V.mem i V.omegaTwo → support E f (e.j i) → V.sub a i) :
    hasEdges E X (e.j L) (e.j T) (e.j D₀) f := by
  intro p q i v m n l h b
  obtain ⟨p',⟨p₀,u,y,z⟩,rfl⟩ := (w _).mp m
  obtain ⟨q',q₀,rfl⟩ := (w _).mp n
  obtain ⟨i',v',t,rfl,rfl⟩ := old_entries e h
  obtain ⟨_,_,a₀,s⟩ := it.supports _ ((d _).mp q₀.1).1
  have i₀ := a₀ _ ((s _).mp ⟨_,t⟩)
  obtain ⟨u',x,c,_,pr,g,k,cmp⟩ := section_edges it d q' _ _ _ _ p₀ q₀.1
    ((e.graph _ _ _).mp l) t ⟨v',t⟩
  have xx := (w.old _).mpr ⟨prefix_inside it d p₀ i₀ pr,u,y,below_prefix (r _ i₀ b) pr z⟩
  refine ⟨_,_,(e.graph _ _ _).mpr c,xx,prefix_image e pr,?_,?_,?_⟩
  · rw [←e.ordered,e.graph]; exact g
  · rw [←e.ordered,e.graph]; exact k
  rw [←e.ordered,←e.ordered,e.graph]
  exact cmp.imp (congrArg e.j) id

end IU13B2.Dyadic.InternalTree.Loom
