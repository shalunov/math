import IU13BGapPresented

namespace IU13B1.Gap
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

open IU13B1.Prior


variable {α γ δ ι η ρ' : V.obj}

variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
    (nx : Next (Cross.graph (cut_order sys.iter.orderOn ct)) A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)

    (sp : Spine V A a d W t j)
local notation "Nₛ" => Cross.graph (cut_order sys.iter.orderOn ct)
variable (bk : ReadBack M (Cross.graph (cut_order sys.iter.orderOn ct)).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (z : Generic Ω Z)

include nx sp in
theorem back_filter [Countable V.obj] (lim : NoLast V t)
    (tb : ContainsTests V J L t A₁) :
    let F := Rows M z (Nₛ).carrier A₁ t γ
    EarlierFilters V J L t A₁ F → Reading.Hits V J L A₁ F →
      Reading.LocalFilter V (Nₛ).carrier (Nₛ).edges A₁ F := by
  intro F ef hits
  let o := cut_order sys.iter.orderOn ct
  have top := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short
  have ot := ord_mem V.laws.omegaTwo_spec.1.1 top
  have inc (x) (h : x ∈ F) : V.mem x A₁ ∧ V.mem x J := ⟨h.1,((Nₛ).valid _).mp h.2.1⟩
  have down (p) (pg : p ∈ F) (i) (l : V.mem i t) (x) (pr : Bank13B2.Prefix V p i x) :
      x ∈ F := by
    obtain ⟨k,v,rfl⟩ := sp.onto.2 _ l
    exact (all_prefixes sys.iter ct nx sp z pg.2.1 pg.1 lim).mp pg _ v _ pr
  have old : V.mem J A₁ := by
    have m := nx.data.old
    rw [graph_carrier] at m
    exact m
  apply present_filter o
  refine filter_limit o (cut_projection sys.iter ot ct) (short_entries sys ct top)
    (V.laws.omegaTwo_spec.1.1.1 _ top) lim (fun _ m => ((ct _).mp m).2) inc down ef
    old nx.data.closed nx.data.coords tb ?_ hits
  intro p pa hp all
  exact (all_prefixes sys.iter ct nx sp z (((Nₛ).valid _).mpr hp) pa lim).mpr
    (fun _ m => all _ (sp.onto.1.2 _ m).1)

end IU13B1.Gap
