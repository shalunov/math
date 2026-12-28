import RelaySeamPrefix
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

variable {sys : System V P L T D₀ φ ψ} {c₀ : Cut V P J Q}
variable {N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))}
variable {σ : Fin 24 → V.obj} {r : GraphReader V}

theorem shrink_order (it : Iteration V P L T D₀) (c : Cut V P J Q)
    (j : V.mem J V.omegaTwo) : narrower V J Q L := by
  have o := ord_mem V.laws.omegaTwo_spec.1.1 j
  intro p m
  obtain ⟨v,e⟩ := (c _).mp m
  constructor
  · intro z
    refine ⟨fun n => ⟨n,?_⟩,fun u => u.1⟩
    obtain ⟨x,y,rfl⟩ := ((it.conditions p).mp v).1.1 _ n
    exact ⟨x,y,rfl,e _ ⟨_,n⟩⟩
  intro i n
  have d := V.laws.omegaTwo_spec.1.1.1 _ j _ n
  obtain ⟨q,b⟩ := prefix_exists V p i
  obtain ⟨_,l,u,t⟩ := it.projections.restrict i d _ _ v b
  refine ⟨q,prefix_inside it c m d b,b,l,?_⟩
  intro z z₀ w
  have k := ((c _).mp z₀).1
  exact ⟨u _ k w,fun a => restrict_common it o c m z₀ (t _ k w a)⟩

theorem cut_carrier (N : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))) :
    N.carrier = Q := V.laws.ext _ _ N.valid

theorem cut_pairs (N : Presentation (internalOrder (cut_order sys.iter.orderOn c₀)))
    (m : V.mem p Q) (n : V.mem q Q) : V.atPair N.edges p q ↔ V.atPair L p q :=
  (N.edge p q).trans ⟨fun a => a.2.2,fun a => ⟨m,n,a⟩⟩

theorem site_shrinks (N : Presentation (internalOrder (cut_order sys.iter.orderOn c₀)))
    (j : V.mem J V.omegaTwo) : narrower V J N.carrier N.edges := by
  rw [cut_carrier (sys := sys) (c₀ := c₀) N]
  intro p m
  obtain ⟨e,v⟩ := shrink_order sys.iter c₀ j p m
  refine ⟨e,?_⟩
  intro i n
  obtain ⟨q,k,b,d,l⟩ := v _ n
  refine ⟨q,k,b,(cut_pairs (c₀ := c₀) (sys := sys) N m k).mpr d,?_⟩
  intro z h a
  rw [cut_pairs (c₀ := c₀) (sys := sys) N m h,cut_pairs (c₀ := c₀) (sys := sys) N k h,cut_pairs (c₀ := c₀) (sys := sys) N h k]
  refine ⟨(l z h a).1,?_⟩
  intro f
  obtain ⟨w,t,u,y⟩ := (l z h a).2 f
  exact ⟨w,t,(cut_pairs (c₀ := c₀) (sys := sys) N t m).mpr u,(cut_pairs (c₀ := c₀) (sys := sys) N t h).mpr y⟩

end IU13B2.Dyadic.InternalTree.Loom
