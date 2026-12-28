import RelayThreadCover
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

theorem through_top (it : Iteration V P L T D₀)
    (a₀ : V.mem a V.omegaTwo ∨ a = V.omegaTwo) (c : Cut V P a X)
    (g : Generic (internalOrder it.orderOn) G) :
    Generic (internalOrder (cut_order it.orderOn c)) (Cross.segment V G X) := by
  rcases a₀ with m|rfl
  · exact segment_generic it m c g
  have h := V.laws.ext X P fun p => (c p).trans (whole it p).symm
  subst X
  have e : Cross.segment V G P = G := Set.ext fun _ => ⟨And.left,fun m => ⟨m,g.valid _ m⟩⟩
  rw [e]
  exact g

theorem Reindex.clock_rows [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (cl : Clock V A Ω ρ J) (sys : System V P L T D₀ φ ψ)
    (top : V.mem (V.app ρ J) V.omegaTwo ∨ V.app ρ J = V.omegaTwo)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (o : V.Ordinal J) (sub : V.sub J V.omegaTwo) (j₀ : V.mem J V.omegaTwo ∨ J = V.omegaTwo)
    (a₀ : V.mem J A) (lim : NoLast V J)
    (cut : Cut V P J R) (c : Cut V P (V.app ρ J) Y)
    (r : RouteIn V P L A J ρ π g) (on' : V.Onto π V.omega A) (z : routeGraph V g Z)
    (u : fusedAt V L ρ g q) (k₀ : V.Rel A Y K (priorTest V R Y L Z))
    (h : Generic (internalOrder sys.iter.orderOn) G) (q' : q ∈ G) :
    LocalFilter V R L A (projectedHit V K G) ∧
    projectedHit V K G = priorRows V A R Y Z G ∧ priorCover V P L A J Y Z G := by
  have e := r.passes_of u sys.iter.orderOn h q'
  have v := r.ordered_cover cl o a₀ c z _ h e on'
  have hit := r.ordered_true_hits w cl o a₀ c z sys.iter sub h e cut j₀ on'
  have l := prior_filter sys o sub lim cut w a₀ (w.pick.1.cuts _ _ a₀ cut).1 req v hit
  have b : boundedRows V A Y K := k₀.1
  have eq := prior_read _ (through_top sys.iter top c h) k₀
  rw [readsRows,b.cut G] at eq
  exact ⟨eq.symm ▸ l,eq,v⟩

end IU13B2.Dyadic.InternalTree.Loom
