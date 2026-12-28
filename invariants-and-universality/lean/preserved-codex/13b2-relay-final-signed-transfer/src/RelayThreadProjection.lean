import RelayThreadCrossing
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

theorem Reindex.cell_projects [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (cl : Clock V A Ω ρ J) (sys : System V P L T D₀ φ ψ)
    (top : V.mem (V.app ρ J) V.omegaTwo ∨ V.app ρ J = V.omegaTwo)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (o : V.Ordinal J) (sub : V.sub J V.omegaTwo) (j₀ : V.mem J V.omegaTwo ∨ J = V.omegaTwo)
    (a₀ : V.mem J A) (lim : NoLast V J)
    (cut : Cut V P J R) (c : Cut V P (V.app ρ J) Y)
    (r : RouteIn V P L A J ρ π g) (on' : V.Onto π V.omega A) (z : routeGraph V g Z)
    (u : fusedAt V L ρ g q) (k₀ : V.Rel A Y K (priorTest V R Y L Z))
    (n₀ : V.mem n V.omega) (h : cell V g n i b N F) (d : Cut V P i Q) :
    necessary V P L q (agrees V Q N K) := by
  intro _ G e q'
  obtain ⟨k,l',v⟩ := w.clock_rows cl sys top req o sub j₀ a₀ lim cut c r on' z u k₀ e q'
  have s := r.sound _ _ _ _ _ n₀ h
  have z₀ := (z _ _).mpr ⟨_,_,_,n₀,h⟩
  unfold agrees
  rw [l'] at k ⊢
  have eq := prior_projects sys.iter o cut (w.pick.1.cuts _ _ a₀ cut).1 sub v d z₀ k w
  rw [readsRows,(s.ordered_read_subset cl o a₀ c).1.cut G] at eq
  intro p p₀
  rw [← eq]
  exact ⟨fun u => ⟨u,p₀⟩,fun u => u.1⟩

theorem Reindex.fusion_records [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (cl : Clock V A Ω ρ J) (sys : System V P L T D₀ φ ψ)
    (top : V.mem (V.app ρ J) V.omegaTwo ∨ V.app ρ J = V.omegaTwo)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (o : V.Ordinal J) (sub : V.sub J V.omegaTwo) (j₀ : V.mem J V.omegaTwo ∨ J = V.omegaTwo)
    (a₀ : V.mem J A) (lim : NoLast V J)
    (cut : Cut V P J R) (c : Cut V P (V.app ρ J) Y)
    (r : RouteIn V P L A J ρ π g) (on' : V.Onto π V.omega A) (z : routeGraph V g Z)
    (u : fusedAt V L ρ g q) (k₀ : V.Rel A Y K (priorTest V R Y L Z))
    (s : cell V g V.empty i b N F) (t : threadPlan V P L A U f ρ g) :
    records V P L A U f ρ V.omega V.empty i J q K := by
  intro x x₀ x₁ ix
  obtain ⟨_,_,_,_,_,n,v,l,k'⟩ := r.find_thread sub w.basic.2.2.2.1 lim on' s t x₀ x₁ ix
  have j := r.sound _ _ _ _ _ n v
  obtain ⟨_,_,d,_,_⟩ := j.get cl.map
  refine k'.move (fun a _ e q' => r.passes_of u a e q' _ _ _ _ _ n v) ?_ d
    (w.cell_projects cl sys top req o sub j₀ a₀ lim cut c r on' z u k₀ n v d)
  intro y m
  exact ((V.mem_succ _ _).mp m).elim ((ord_mem o j.1).1 _ l _) (fun a => a ▸ l)

end IU13B2.Dyadic.InternalTree.Loom
