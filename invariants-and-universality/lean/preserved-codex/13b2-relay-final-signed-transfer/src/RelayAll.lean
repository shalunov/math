import RelaySeen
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

theorem appears_all (M : Presentation O) (g : LocalFilter V M.carrier M.edges A G)
    (tup : Tuples V A)
    (a : querySets V H M.carrier M.edges (posOrNeg V φ) A)
    (b : querySets V H M.carrier M.edges (allOrCounter V φ) A)
    (w : Finds V H (localCounter V φ H M.edges) A)
    (m : V.mem t A) (s : V.sub A H) :
    appeared M H G t (.all φ) ↔ ∀ x, V.mem x A → appeared M H G (V.ordered x t) φ := by
  constructor
  · rintro ⟨p,i,j⟩ x k
    exact appears_below M g a (tup _ _ k m) i (j _ (s _ k))
  intro f
  obtain ⟨p,i,l|l⟩ := query_hit M g b m (local_all_decide M φ H t)
  · exact ⟨_,i,l⟩
  obtain ⟨x,k,_,rfl,d⟩ := w _ _ m (g.inside _ i).1 l
  obtain ⟨q,j,u⟩ := f x k
  obtain ⟨r,_,rp,rq⟩ := g.directed _ i _ j
  exact (d _ rp (lower_force M ((M.edge _ _).mp rq) u)).elim

def readings (V : ZFCModel.{0}) (A : V.obj) (E : ZFCModel.{0}) (val : V.obj → E.obj)
    (X : E.obj) := ∀ z, E.mem z X ↔ ∃ x, V.mem x A ∧ val x = z

structure NameSemantics (M : Presentation O) (A : V.obj) (G : Set V.obj)
    (E : ZFCModel.{0}) (val : V.obj → E.obj) (X : E.obj) : Prop where
  domain : readings V A E val X
  same : ∀ x y, V.mem x A → V.mem y A → (locallySame M G x y ↔ val x = val y)
  member : ∀ x y, V.mem x A → V.mem y A → (locallyFound M G x y ↔ E.mem (val x) (val y))

theorem appearances_atoms (M : Presentation O) (G : Set V.obj)
    {i j : Nat} (m : Binds V (max i j + 1) t r₀) :
    (appeared M H G t (.eq i j) ↔ locallySame M G (r₀ i) (r₀ j)) ∧
    (appeared M H G t (.mem i j) ↔ locallyFound M G (r₀ i) (r₀ j)) := by
  simp [appeared,localForce,locallySame,locallyFound,m i (Nat.lt_succ_of_le (le_max_left i j)),
    m j (Nat.lt_succ_of_le (le_max_right i j))]

end IU13B2.Dyadic.InternalTree.Loom
