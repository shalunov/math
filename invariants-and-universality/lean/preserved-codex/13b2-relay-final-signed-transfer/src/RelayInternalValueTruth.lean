import RelayInternalValueMap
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

theorem Diagram.read_table (b : Diagram V π Y d r) (h : V.isTrans U)
    (k : inColumn V d Y U D) (a : V.mem B V.omega) (t : valueTable V π r D B c) :
    entireRange V U (V.app d B) Y := by
  obtain ⟨g,m,o,f⟩ := b.value_map k t
  have q : Read.Evaluation V U (V.app d B) Y g := by
    refine ⟨h,m,?_⟩
    intro x n y
    obtain ⟨i,u,rfl⟩ := b.onto _ (k.1 _ n)
    have e := (k.2 _).mpr ⟨u,n⟩
    obtain ⟨j,v,w⟩ := t.total _ e
    rw [f _ _ e v w]
    constructor
    · intro z
      obtain ⟨p,g₀,rfl⟩ := b.onto _ (b.transitive _ (b.list.2 _ v).1 _ z)
      obtain ⟨l,s,live,l₀⟩ := (t.rule _ _ e v w _ g₀).mp ((b.bit _ _ g₀ v).mpr z)
      exact ⟨_,(b.live a u ((k.2 _).mp s).1).mp live,f _ _ s g₀ l₀⟩
    rintro ⟨z,l,rfl⟩
    have s := Read.stays h n l
    obtain ⟨q,p,rfl⟩ := b.onto _ (k.1 _ s)
    have y₀ := (k.2 _).mpr ⟨p,s⟩
    obtain ⟨z₀,v₀,v₁⟩ := t.total _ y₀
    rw [f _ _ y₀ v₀ v₁]
    exact (b.bit _ _ v₀ v).mp ((t.rule _ _ e v w _ v₀).mpr
      ⟨_,y₀,(b.live a u p).mpr l,v₁⟩)
  have l (x) (j : V.mem x U) : V.app g x = interpret V (V.app d B) x :=
    (interprets _ _ _).choose_spec _ _ _ q j
  intro y
  constructor
  · intro i
    obtain ⟨x,j,rfl⟩ := o _ i
    exact ⟨x,j,(l _ j).symm⟩
  rintro ⟨x,j,rfl⟩
  rw [←l _ j]
  exact (m.2 _ j).1

theorem Diagram.exact_table (b : Diagram V π Y d r) (g : Grid V π) (h : V.isTrans U)
    (k : inColumn V d Y U D) (a : V.mem B V.omega) :
    (∃ c, valueTable V π r D B c) ↔ entireRange V U (V.app d B) Y :=
  ⟨fun ⟨_,t⟩ => b.read_table h k a t,b.write_table g h k a⟩

end IU13B2.Dyadic.InternalTree.Loom
