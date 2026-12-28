import ShuttleMismatch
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

def separates (V : ZFCModel.{0}) (A f Q₀ R₀ B k q₀ : V.obj)
    {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
    (M : Presentation O) (g : Generic O G) :=
  ∀ τ, ownSigned V A f Q₀ R₀ B k G (checkInclusion M g) (g.name τ) →
    ∃ x y r, V.mem x (C V) ∧ ¬ V.mem x A ∧ V.mem y (C V) ∧ r ∈ G ∧ Refines O r q₀ ∧
      ∀ {I}, ∀ h : Generic O I, r ∈ I →
        rootValue V Q₀ R₀ I x y ∧ ¬ (V.atPair B x y ↔
          testPoint (extension M h) ((checkInclusion M h).j (V.app k x)) (h.name τ))

theorem separated [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (v : vertical V B) (a : Circuit V X Y Z F) (u : V.mem i X) (d : Grid V π)
    (c : compiled V X Y K π i k) (w : constraints V D) (b : V.Map k (C V) D)
    (l : Cut V P J Q) (h : V.mem J V.omegaOne) (n : V.mem V.empty J)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn l)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn l)) G) (p₀ : q₀ ∈ G)
    (z : readOnCut V L A U f Q₀ R₀ B k G)
    (fail : ¬ readerConclusion sys B Q₀ R₀) :
    separates V A f Q₀ R₀ B k q₀ M g := by
  intro τ j
  obtain ⟨x,y,x₀,x₁,y₀,r,e⟩ := outside_error ((z.2 _ _).mp j) (fun t =>
    fail (read_at sys s m l h n M g v a u d c w b t))
  obtain ⟨q,y₁,q₁,t₁⟩ := force_error M g p₀ r _ e
  exact ⟨x,y,q,x₀,x₁,y₀,y₁,q₁,t₁⟩

theorem omitted (M : Presentation O) (g : Generic O G)
    (n : separates V A f Q₀ R₀ B k q₀ M g)
    {E' : ZFCModel.{0}} (e : Inclusion V E') (j : Inclusion (extension M g) E')
    (d : ∀ x, j.j ((checkInclusion M g).j x) = e.j x)
    (z : readOnCut V L A U f Q₀ R₀ B k G) (w : constraints V D) (b : V.Map k (C V) D)
    {t' : E'.obj} (h : GraphTrace V Q₀ R₀ B k G e t') :
    ∀ x, j.j x ≠ t' := by
  rintro x rfl
  obtain ⟨τ,rfl⟩ := as_name g x
  let i := checkInclusion M g
  have t : GraphTrace V Q₀ R₀ B k G i (g.name τ) := by
    constructor
    · apply ((extension M g).laws.power_spec _ _).mpr
      intro y l
      apply (j.mem _ _).mp
      rw [j.natural]
      exact (E'.laws.power_spec _ _).mp h.1 _ ((j.mem _ _).mpr l)
    intro x y l u p
    have q := point_absolute (constraints_up w i) ((i.mem _ _).mpr (b.2 _ l).1) j (g.name τ)
    change testPoint E' (j.j ((checkInclusion M g).j _)) _ ↔ _ at q
    rw [d] at q
    exact (h.2 x y l u p).trans q
  obtain ⟨x,y,_,x₀,_,y₀,a,_,s⟩ := n τ ((z.2 i _).mpr ⟨t.1,fun x y _ => t.2 x y⟩)
  exact (s g a).2 (t.2 _ _ x₀ y₀ (s g a).1)

end IU13B2.Dyadic.InternalTree.Loom
