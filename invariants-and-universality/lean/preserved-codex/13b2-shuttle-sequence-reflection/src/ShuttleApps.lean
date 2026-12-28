import ShuttleHull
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def ownApp : Formula := ex (entry 1 2 0)

theorem inside_app (h : V.isTrans H) (r : Nat → V.obj)
    (t : V.mem (r 0) H) (x₀ : V.mem (r 1) H) :
    Sat V H r ownApp ↔ ∃ y, V.atPair (r 0) (r 1) y := by
  rw [ownApp,inside_ex]
  constructor
  · rintro ⟨y,m,b⟩
    exact ⟨_,(inside_entry h (push y r) 1 2 0 t x₀ m).mp b⟩
  rintro ⟨y,b⟩
  have m := (Fragment.components h (h _ t _ b)).2
  exact ⟨y,m,(inside_entry h (push y r) 1 2 0 t x₀ m).mpr b⟩

theorem app_down (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownApp ∈ forms) (k : V.Map g X Y) (m : V.mem g A) (u : V.mem x A)
    (d : V.mem x X) : V.mem (V.app g x) A := by
  let r := push g (V.env x)
  have b : ∀ n, V.mem (r n) A := by
    rintro (_|n)
    · exact m
    exact u
  obtain ⟨v,w⟩ := (inside_app c.transitive (fun n => V.app f (r n))
    (c.maps.1.2 _ m).1 (c.maps.1.2 _ u).1).mp ((c.elementary a r b).mpr
      ((inside_app h r (c.hull.inside _ m) (c.hull.inside _ u)).mpr ⟨_,(k.2 _ d).2⟩))
  obtain ⟨i,j,ii,jj,e,w',_⟩ := unpack_packet c m w
  have eq : i = x := c.injective _ _ ii u w'
  subst i
  rwa [map_at k e]

theorem map_down (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownApp ∈ forms) (k : V.Map g X Y) (m : V.mem g A) (i : V.mem X A)
    (j : V.mem Y A) : V.Map (V.app f g) (V.app f X) (V.app f Y) ∧
      ∀ x, V.mem x A → V.mem x X →
        V.app (V.app f g) (V.app f x) = V.app f (V.app g x) := by
  have row (x) (u : V.mem x A) (d : V.mem x X) :=
    (c.graph_entry m u (app_down c h a k m u d)).mpr (k.2 _ d).2
  have eq (x) (u : V.mem x A) (d : V.mem x X) :
      V.app (V.app f g) (V.app f x) = V.app f (V.app g x) := by
    apply V.laws.application _ _ _ (row _ u d)
    intro w e
    obtain ⟨i',v,l,_,b,r,s⟩ := unpack_packet c m e
    have t := c.injective _ _ l u r
    subst i'
    rw [map_at k b,s]
  refine ⟨⟨?_,?_⟩,eq⟩
  · intro z w
    obtain ⟨v,l,t,rfl⟩ := (c.graph.image m).mp w
    obtain ⟨x,d,rfl⟩ := k.1 _ t
    have u := (c.unpack l).1
    exact ⟨_,(c.reflects u i).mpr d,by rw [eq _ u d,c.ordered l]⟩
  intro z w
  obtain ⟨x,u,d,rfl⟩ := (c.graph.image i).mp w
  rw [eq _ u d]
  exact ⟨(c.reflects (app_down c h a k m u d) j).mpr (k.2 _ d).1,row _ u d⟩

end IU13B2.Dyadic.InternalTree.Loom
