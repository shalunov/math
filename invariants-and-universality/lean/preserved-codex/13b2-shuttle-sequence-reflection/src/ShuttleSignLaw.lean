import ShuttleSignedTests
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

theorem signed_comparison [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀)
    (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownApp ∈ forms) (b : V.mem B A) (n : V.mem (C V) A)
    (d : V.mem D A) (l : V.mem k A) (w : constraints V D) (u : V.Map k (C V) D)
    (g : Generic (internalOrder (cut_order s.it.orderOn s.right)) (segment V G R₀))
    (z : primaryTrace V L A U f Q₀ R₀ p G) (e : Inclusion V E) (t : E.obj) :
    ownSigned V A f Q₀ R₀ B k G e t ↔ onHull V A Q₀ R₀ B k G e t := by
  obtain ⟨G',g',e'⟩ := extend_cut s.it s.next s.right g
  have pass (x y) : rootValue V Q₀ R₀ G' x y ↔ rootValue V Q₀ R₀ G x y := by
    unfold rootValue
    rw [e']
  refine and_congr_right fun r => ?_
  constructor
  · intro b' x y x₀ x₁ y₁ q
    obtain ⟨o,y',_,j,v⟩ := z.2.2 _ x₀ x₁
    obtain ⟨_,_,_,uniq⟩ := root_total s m g' x₁
    have eq := (uniq y ((pass _ _).mpr q)).trans (uniq y' ((pass _ _).mpr v)).symm
    subst y'
    exact (own_clause (e := e) c h a b n d l w u x₀ x₁ j y₁ r).mp
      (b' x y ((own_inputs c n).mpr ⟨x₀,x₁⟩) ((own_inputs c n).mpr ⟨j,y₁⟩) ((o _).mpr q))
  intro b' x y i j q
  obtain ⟨x₀,x₁⟩ := (own_inputs c n).mp i
  obtain ⟨y₀,y₁⟩ := (own_inputs c n).mp j
  exact (own_clause (e := e) c h a b n d l w u x₀ x₁ y₀ y₁ r).mpr
    (b' _ _ x₀ x₁ y₁ (((z.2.2 _ x₀ x₁).1 _).mp q))

theorem outside_error {t₀ : E.obj} (z : onHull V A Q₀ R₀ B k G e t₀)
    (q : ¬ GraphTrace V Q₀ R₀ B k G e t₀) :
    ∃ x y, V.mem x (C V) ∧ ¬ V.mem x A ∧ V.mem y (C V) ∧ rootValue V Q₀ R₀ G x y ∧
      ¬ (V.atPair B x y ↔ testPoint E (e.j (V.app k x)) t₀) := by
  by_contra! n
  apply q
  refine ⟨z.1,?_⟩
  intro x y i j b
  by_cases h : V.mem x A
  · exact z.2 _ _ h i j b
  exact n _ _ i h j b

end IU13B2.Dyadic.InternalTree.Loom
