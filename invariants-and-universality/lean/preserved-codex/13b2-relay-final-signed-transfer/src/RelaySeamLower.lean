import RelaySeamOffer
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

theorem Serving.lift (h : Serving V U J B R) (k : Cut V B i Q) (m : V.mem i J)
    (d : V.mem D U) (e : DenseOn V Q R D) :
    ∃ A, V.mem A U ∧ DenseOn V B R A ∧
      ∀ t, V.mem t A → ∃ y, V.mem y D ∧ V.atPair R t y := by
  obtain ⟨A,n,w⟩ := from_sep ciRichSet h.checkLift h.transitive h.carrier
    (r₀ := push D (V.env R)) (in_push _ (fun _ => h.order) d)
  refine ⟨A,n,⟨fun _ t => ((w _).mp t).1,?_⟩,fun _ t => ((w _).mp t).2⟩
  intro p v
  obtain ⟨q,l⟩ := prefix_exists V p i
  obtain ⟨q₀,_,_,u⟩ := h.project.project m v l
  obtain ⟨y,y₀,y₁⟩ := e.2 _ ((k _).mpr ⟨q₀,prefix_early l⟩)
  obtain ⟨a,b⟩ := (k y).mp (e.1 _ y₀)
  obtain ⟨t,s,g,z⟩ := (u y a b).2 y₁
  exact ⟨t,(w _).mpr ⟨s,y,y₀,z⟩,g⟩

theorem Serving.lower (h : Serving V U J B R) (k : Cut V B i Q) (m : V.mem i J)
    (f : LocalFilter V B R U G) : LocalFilter V Q R U (segment V G Q) := by
  have pr (p) (v : p ∈ G) : ∃ q, q ∈ segment V G Q ∧ narrowsTo V B R p i q := by
    obtain ⟨q,b,t⟩ := (h.project _ (f.inside _ v).2).2 i m
    exact ⟨q,⟨f.weak _ v _ (h.transitive _ h.carrier _ b) b t.2.1,
      (k _).mpr ⟨b,prefix_early t.1⟩⟩,t⟩
  refine ⟨fun _ x => ⟨(f.inside _ x.1).1,x.2⟩,?_,?_,?_,?_⟩
  · obtain ⟨p,v⟩ := f.inhabited
    obtain ⟨q,t,_⟩ := pr p v
    exact ⟨q,t⟩
  · exact fun _ v _ a b c => ⟨f.weak _ v.1 _ a ((k _).mp b).1 c,b⟩
  · intro p v q w
    obtain ⟨s,z,u,t⟩ := f.directed _ v.1 _ w.1
    obtain ⟨r,n,_,_,b⟩ := pr s z
    obtain ⟨i₀,i₁⟩ := (k p).mp v.2
    obtain ⟨j₀,j₁⟩ := (k q).mp w.2
    exact ⟨r,n,(b _ i₀ i₁).1 u,(b _ j₀ j₁).1 t⟩
  intro D d e
  obtain ⟨A,a,b,c⟩ := h.lift k m d e
  obtain ⟨p,x,_,v⟩ := f.meets A a b
  obtain ⟨y,z,l⟩ := c _ v
  have u := h.transitive _ d _ z
  exact ⟨y,⟨f.weak _ x _ u ((k _).mp (e.1 _ z)).1 l,e.1 _ z⟩,u,z⟩

end IU13B2.Dyadic.InternalTree.Loom
