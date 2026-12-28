import RelayHonestObserver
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

variable {r t : GraphReader V} {σ : Fin 24 → V.obj}
variable {sys : System V P L T D₀ φ ψ} {c₀ : Cut V P J Q}
variable {N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))}

def supportsReadings (V : ZFCModel.{0}) (A : V.obj) :=
  catchesBits V A ∧ ∀ P L, V.mem P A → V.mem L A → Reading.Tests V P L A

theorem supportsReadings.take (V : ZFCModel.{0}) : Needs V (supportsReadings V) :=
  (needsBits V).both (needsTrace V)

theorem InnerHull.for_all [Countable V.obj]
    (h : InnerHull V l X A U f) (i : ownDense ∈ l) (m : (ciFeed 0 1 2 3 4).choose ∈ l)
    (o : V.mem r.observer A) (z : t.observer = V.app f r.observer)
    (s : V.sub S A) (u : alphabet V J S)
    (b : supportsReadings V A) (p₀ : V.mem N'.carrier A) (p₁ : V.mem N'.edges A)
    (k : reachesCut V N'.carrier N'.edges A) :
    ∀ q, V.mem q (V.app f N'.carrier) →
      consistentInputs sys c₀ N' r t U (V.app f N'.carrier) (V.app f N'.edges) q := by
  intro q y
  obtain ⟨p,v,x,rfl⟩ := (h.c.graph.image p₀).mp y
  obtain ⟨w,d,j⟩ := k _ x v
  obtain ⟨G,g,l₀⟩ := generate (internalOrder (cut_order sys.iter.orderOn c₀)) ((N'.valid _).mp j.1)
  have g₀ := g.weaker _ l₀ _ ((N'.edge _ _).mp d)
  have hits := master_hits N' j g l₀
  have c := h.dense i
  have tr := Reading.trace_filter (graph_order N') (b.2 _ _ p₀ p₁) p₀ (to_meets N' g) hits
  have loc := (own_local c h.transitive List.mem_cons_self p₀ p₁).mpr tr
  let e := checkInclusion N' g
  obtain ⟨F,r₁⟩ := own_filter_object h.c e (G := G)
    ⟨filterObj N' g,fun x _ => in_filter N' g x⟩
  refine ⟨G,g,F,visible_local e r₁ loc,(r₁ _).mpr ⟨_,⟨p,v,g₀,rfl⟩,rfl⟩,?_⟩
  intro a n j' k'
  rw [z]
  exact h.active m o s u.transitive (u.transitive _ u.length _ k') j' b.1 p₀ p₁ g hits r₁

end IU13B2.Dyadic.InternalTree.Loom
