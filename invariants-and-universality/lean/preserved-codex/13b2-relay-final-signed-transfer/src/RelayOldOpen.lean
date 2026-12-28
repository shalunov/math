import RelayOldObservation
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

theorem old_open [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (h : finalOrLess V i) (c : Cut V P i R) (d : Cut V P a Q)
    (l : V.mem a V.omegaTwo) (r : V.sub a i)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn d)))
    (b : Generic (internalOrder (cut_order sys.iter.orderOn d)) I)
    {X Y : (extension N b).obj} (w : Residual V R a I (checkInclusion N b) X)
    (u : Cut V P x U) (k : V.mem x i) (y : V.sub a x)
    (m : Residual V U a I (checkInclusion N b) Y) :
    let e := checkInclusion N b
    OpenSegment (mountedSite (w.orderOn (cut_order sys.iter.orderOn c)))
      (Cross.graph (m.orderOn (cut_order sys.iter.orderOn u))) (e.j T) (e.j D₀) (e.j x) := by
  intro e
  let M := mountedSite (w.orderOn (cut_order sys.iter.orderOn c))
  have o := ord_mem h.ord k
  refine ⟨?_,ordinal_up e o,?_,?_,?_,?_,?_⟩
  · rw [graph_carrier]; exact residual_below (cut_under c u (h.ord.1 _ k)) w m
  · rw [graph_carrier]; exact fun t => (old_parts sys h c d l r N b w u k y m t).2
  · rw [graph_carrier]; exact fun t => (old_parts sys h c d l r N b w u k y m t).1
  · intro G g
    obtain ⟨W⟩ := stock_exists (extension (Cross.graph _) g)
    exact ⟨W,every_residual_table sys l d N b u (h.sub _ k) y m g (Cross.graph _) W⟩
  · rw [graph_carrier]
    intro Z t q
    exact old_observation sys h c d l r N b w u k y m t (checkInclusion M t)
      (F := filterObj M t) (filter_mem M t) q
  rw [graph_carrier]
  exact fun _ _ => old_permit sys.iter c u o y w m

end IU13B2.Dyadic.InternalTree.Loom
