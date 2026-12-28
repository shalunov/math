import IU13BPriorEntries

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


theorem ledger (rule : EntryRule M) (m : V.Map l V.omega B) (hl : V.mem l A)
    (src : Source M a d p τ H A U f b π s r v X Y Z₀ W t j (Causal.missed :: Supports.forms l₀))
    (pow : V.mem (V.power M.carrier) A) (w : Resolver V M.carrier M.edges z)
    (hz : V.mem z A) (mc : Reading.Master V M.carrier M.edges A c) (le : Refines Ω c p) :
    ∃ I, ∀ {G}, ∀ g : Generic Ω G, c ∈ G → CandidateAt M A U f p l I g := by
  have c' := src.main.collapse
  have h := c'.hull
  have h' : Fragment.Collapse V H A U f (Supports.forms l₀) :=
    ⟨⟨h.inside,h.count,h.nat,h.pairs,h.elements,h.ext,
      fun θ i => h.agreement θ (List.Mem.tail _ i)⟩,c'.graph⟩
  obtain ⟨_,_,univ⟩ := src.high
  obtain ⟨_,I,y,e⟩ := recorder M h' src.main.old
  refine ⟨I,?_⟩
  intro G g mem
  have hit := master_hits M mc g mem
  have local' := trace_filter (graph_order M) src.main.tests src.main.old (to_meets M g) hit
  have vis := y g
  rw [e g] at vis
  obtain ⟨t₀,tt⟩ := through_list rule h' g m hl
  exact ⟨Supports.induced M univ.transitive h' src.main.old src.main.edges pow w hz local',
    ⟨p,g.weaker _ mem _ le,src.cond,rfl⟩,vis,t₀,tt,fun _ _ j u => (through_list rule h' g j u).2⟩

end IU13B1.Prior
