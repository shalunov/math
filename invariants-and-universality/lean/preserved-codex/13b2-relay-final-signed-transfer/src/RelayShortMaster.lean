import RelayFailureHull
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

theorem Reindex.short_filter [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (i : V.mem J V.omegaTwo) (j : V.mem J A)
    (c : Cut V P J Q) (c' : Cut V P (V.app f J) Y)
    (m : V.mem p Q) (a : V.mem p A) :
    let N := Cross.graph (cut_order sys.iter.orderOn c')
    ∃ q K σ, V.mem q Y ∧ boundedRows V A Y K ∧ namesRows V A f Y K σ ∧
      ∀ I, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn c')) I, q ∈ I →
        let X := projectedHit V K I
        LocalFilter V Q L A X ∧ p ∈ X ∧
        Visible (checkInclusion N g) (g.name σ) (ownFilter V A f X) := by
  intro N
  obtain ⟨R,d⟩ := cut_exists V P V.empty
  have fm := w.pick.1.c.maps.1
  have z := w.basic.1
  have a₀ : V.atPair f V.empty V.empty := by
    have l := (fm.2 _ z).2
    rw [w.pick.1.c.digit V.laws.infinity.1.1] at l
    exact l
  have u := w.time_in w.height (.inr rfl)
  have i₀ := V.laws.omegaTwo_spec.1.1.1 _ u _ (own_height w.pick.1.c w.height).2.1
  have le : V.sub V.empty J := fun _ u => (V.laws.empty_spec _ u).elim
  have step := w.all_below sys req _ _ i₀ z i j le
  obtain ⟨p₀,p₁⟩ := (c _).mp m
  obtain ⟨q,K,h,s,_⟩ := step _ _ _ _ _ _ a₀ (fm.2 _ j).2
    d d c c' _ _ _ (init_agenda sys.iter z d p₀ a)
  obtain ⟨σ,v⟩ := name_rows w.pick.1.c Y K
  have v' : namesRows V A f N.carrier K σ := by dsimp [N]; rwa [graph_carrier]
  refine ⟨q,K,σ,s.1,s.2.1,v,?_⟩
  intro I g j' X
  refine ⟨?_,?_,rows_visible v' g (fun _ _ => Iff.rfl)⟩
  · obtain ⟨y,t⟩ := (c' _).mp s.1
    obtain ⟨_,g',eq,l⟩ := lift_given sys.iter (w.shorter j i).2.2.1 c' g y (earlier_prefix sys.iter y t) j'
    rw [show X = projectedHit V K I from rfl,← eq,s.2.1.cut]
    exact (s.2.2.2 _ _ g' l).1
  obtain ⟨y,t⟩ := (c' _).mp s.1
  obtain ⟨G,g',eq,l⟩ := lift_given sys.iter (w.shorter j i).2.2.1 c' g y (earlier_prefix sys.iter y t) j'
  rw [show X = projectedHit V K I from rfl,← eq,s.2.1.cut]
  have e' := ((d _).mp (blank_at sys.iter d)).1
  have z₀ := g'.weaker _ l _ ⟨y,e',(sys.iter.projections.restrict _ i₀ _ _ y h).2.1⟩
  exact (s.2.2.2 _ G g' l).2.2 _ ⟨_,z₀,(singleton_entry _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩ _
    (earlier_prefix sys.iter p₀ p₁)

end IU13B2.Dyadic.InternalTree.Loom
