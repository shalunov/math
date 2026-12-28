import RelayLabelCondition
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

structure Matched {s : Cross.Stage V P L T D₀ Q R a}
    (g : Generic (internalOrder s.it.orderOn) I) (k χ H A U f D : V.obj) (forms : List Formula)
    (G : Set V.obj) (B' : (s.world g).obj) : Prop where
  view : PrefixView s k χ H A U f D forms footprint (checkInclusion s.site (s.before g)) G B'
  included : ∀ p, p ∈ G → p ∈ I

def relatedAt {s : Cross.Stage V P L T D₀ Q R a}
    (g : Generic (internalOrder s.it.orderOn) I) (A f : V.obj) (B' x y : (s.world g).obj) :=
  ∃ a, V.mem a A ∧ localValue (checkInclusion s.site (s.before g)) B' f a = x ∧
    (s.before g).name a = y

theorem Matched.query [Countable V.obj]
    {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) I}
    {B' : (s.world g).obj} (h : Matched (s := s) g k χ H A U f D forms G B')
    {J' : LocalProperty} (q : codesIn J') (l : q.choose ∈ footprint)
    {x y i j b m : (s.world g).obj}
    (u : relatedAt (s := s) g A f B' x y)
    (v : relatedAt (s := s) g A f B' i j)
    (w : relatedAt (s := s) g A f B' b m) {Z : V.obj} (r : V.Product H Q Z) :
    J' (s.world g) (readDomain (checkInclusion s.site (s.before g)) D B')
      (push x (push i ((s.world g).env b))) ↔
    J' (s.world g) ((s.before g).name Z) (push y (push j ((s.world g).env m))) := by
  obtain ⟨x,x₀,rfl,rfl⟩ := u
  obtain ⟨y,y₀,rfl,rfl⟩ := v
  obtain ⟨z,z₀,rfl,rfl⟩ := w
  let ι := push x (push y (V.env z))
  have a₀ : ∀ i, V.mem (ι i) A := in_push _ (in_push _ (fun _ => z₀) y₀) x₀
  let z' := h.view
  obtain ⟨_,⟨a,p,j',rfl⟩⟩ := z'.gen.inhabited
  obtain ⟨_,i,_,_,_,e⟩ := z'.w.full_test z'.large s z'.pos z'.prod r ((own_iff z'.w.c p).mpr j')
    p z'.gen z'.visible l a₀
  have r' : V.Product H s.site.carrier Z := by rwa [show s.site.carrier = Q from graph_carrier _]
  let e₀ := checkInclusion s.site (s.before g)
  have b₀ := ambient_transitive s.site (s.before g) z'.large.transitive r'
  have ambient := (ambient_semantics s.site (s.before g) r').domain
  have n := q.choose_spec _ _ b₀ ((s.before g).name ∘ ι)
    (fun t => (ambient _).mpr ⟨_,z'.w.c.hull.inside _ (a₀ t),rfl⟩)
  have m := q.choose_spec _ _ z'.realized.1 (localValue e₀ B' f ∘ ι)
    (fun t => (z'.realized.2.2.2.2.2 _).mpr ⟨_,a₀ t,rfl⟩)
  have row (d : V.obj → (s.world g).obj) :
      d ∘ ι = push (d x) (push (d y) ((s.world g).env (d z))) := by
    funext i; rcases i with _|_|_ <;> rfl
  have b := m.symm.trans ((e _ g (h.included _ i)).symm.trans n)
  rw [←row (localValue e₀ B' f),←row (s.before g).name]
  exact b

end IU13B2.Dyadic.InternalTree.Loom
