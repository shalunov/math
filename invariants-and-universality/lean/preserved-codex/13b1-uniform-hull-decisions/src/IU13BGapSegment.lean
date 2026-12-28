import IU13BGapVisible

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

variable (ordr : OrderOn V P L)
    (bk : ReadBack (Cross.graph ordr) E W t j A₁ U₁ f₁ ι α γ δ)
    (col : Fragment.Collapse V H₁ A₁ U₁ f₁ l₁)

include bk col in
theorem back_segment (ct : Cut V P k Q) (ok : V.Ordinal k)
    (ot : V.Ordinal t) (om : V.Ordinal m) (sub : V.sub m t) (bc : BeforeCut V t ι m k)
    (z : Generic (internalOrder ordr) Z)
    (z' : Generic (internalOrder (cut_order ordr ct)) G₀) (eq : segment V Z Q = G₀)
    (nm : Named (Cross.graph (cut_order ordr ct)) E t f₁ ι t α ξ)
    (ep : early V q m) :
    q ∈ Rows (Cross.graph (cut_order ordr ct)) z' E A₁ t ξ ↔
    q ∈ Rows (Cross.graph ordr) z E A₁ t γ := by
  let N := Cross.graph (cut_order ordr ct)
  have co : Cut V P k N.carrier := by rw [graph_carrier]; exact ct
  have es : segment V Z N.carrier = G₀ := by rw [graph_carrier]; exact eq
  obtain ⟨l,fix,h⟩ := join_cut z z' co (fun _ h => z.valid _ h) es ot om ok sub bc
    col.maps.1 bk.slots nm
  exact rows_agree z z' l fix h ep

end IU13B1.Gap
