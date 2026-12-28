import WeftTraceLaw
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

def TraceCondition (M : Presentation O) (Q₀ R₀ A f τ p : V.obj) :=
  O.valid p ∧ ∀ {G : Set V.obj}, ∀ g : Generic O G, p ∈ G →
    GraphTrace V Q₀ R₀ A f G (checkInclusion M g) (g.name τ)

theorem graph_truth (M : Presentation O) (Q₀ R₀ A τ : V.obj) (h : V.Map f (C V) D) :
    ∃ s φ, ∀ {G : Set V.obj}, ∀ g : Generic O G,
      GraphTrace V Q₀ R₀ A f G (checkInclusion M g) (g.name τ) ↔ Seen G (Forces O s φ) := by
  obtain ⟨N,a⟩ := signed_name M Q₀ R₀ A f D True
  obtain ⟨U,b⟩ := signed_name M Q₀ R₀ A f D False
  obtain ⟨o,k⟩ := labels_total V M.carrier V.omega
  obtain ⟨φ,y⟩ := both_uniform
  let s := push N (push U (push τ (V.env o)))
  refine ⟨s,φ,?_⟩
  intro G g
  let E := extension M g
  have eq : E.omega = g.name o :=
    (checkInclusion M g).natural.symm.trans (check_eq M g k)
  refine (graph_signs h (checkInclusion M g) (g.name τ)).trans ?_
  refine (and_congr Iff.rfl (and_congr (read_sign M g True (a g) _) (read_sign M g False (b g) _))).trans ?_
  refine Iff.trans ?_ ((y E (g.name ∘ s)).symm.trans (g.truth _ _))
  change _ ↔ bothSigns E (g.name N) (g.name U) (g.name τ) (g.name o)
  unfold bothSigns
  rw [←eq]
  exact and_congr (E.laws.power_spec _ _) (and_congr
    (forall_congr' fun _ => imp_congr_right fun _ => iff_of_eq (iff_true _))
    (forall_congr' fun _ => imp_congr_right fun _ => iff_of_eq (iff_false _)))

theorem trace_condition (M : Presentation O) (g : Generic O G) (h : V.Map f (C V) D)
    (a : GraphTrace V Q₀ R₀ A f G (checkInclusion M g) (g.name τ)) :
    ∃ p ∈ G, TraceCondition M Q₀ R₀ A f τ p := by
  obtain ⟨s,φ,v⟩ := graph_truth M Q₀ R₀ A τ h
  obtain ⟨p,r,t⟩ := (v g).mp a
  exact ⟨p,r,g.valid _ r,fun {_} z u => (v z).mpr ⟨_,u,t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
