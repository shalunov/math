import IU13BGapLong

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


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (trn : Translation (Cross.graph ordr) (Cross.graph other) d A U f b π v W j K β μ R S D T σ)

theorem index_before (sp : Spine V A a d W t j) (iw : V.mem i W) :
    BeforeCut V W j i (V.app j i) := by
  intro x u hx xi e
  rw [←map_at sp.onto.1 e]
  exact (sp.order _ _ hx iw).mpr xi

include src trn in
theorem earlier_rows (ct : Cut V P' k Q') (ko : V.Ordinal k)
    (od : V.Ordinal d) (io : V.Ordinal i) (sub : V.sub i d) (bc : BeforeCut V W j i k)
    (g : Generic (internalOrder other) G)
    (g' : Generic (internalOrder (cut_order other ct)) G₀) (eq : segment V G Q' = G₀)
    (nm : Named (Cross.graph (cut_order other ct)) (Cross.graph ordr).carrier W f j d K ξ)
    (ep : early V q i) :
    q ∈ Rows (Cross.graph (cut_order other ct)) g' (Cross.graph ordr).carrier A W ξ ↔
    q ∈ Rows (Cross.graph other) g (Cross.graph ordr).carrier A W β := by
  let N := Cross.graph (cut_order other ct)
  have co : Cut V P' k N.carrier := by rw [graph_carrier]; exact ct
  have es : segment V G N.carrier = G₀ := by rw [graph_carrier]; exact eq
  obtain ⟨l,fix,h⟩ := join_cut g g' co (fun _ m => g.valid _ m) es od io ko sub bc
    src.main.collapse.maps.1 trn.votes nm
  exact rows_agree g g' l fix h ep

end IU13B1.Gap
