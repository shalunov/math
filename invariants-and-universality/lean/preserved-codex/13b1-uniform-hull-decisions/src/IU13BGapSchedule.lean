import IU13BGapCompareLimit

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


variable {U₀ ρ₀ f₀ f' u' g' z' C' h : V.obj} {A₀ : Stock V}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (sys : System V P' L' T' D' φ ψ)
    (s₀ : Cross.Stage V P' L' T' D' Q' R' V.empty)
    (m₀ : Mounted s₀ X₁ Y₁ U₁ H₁)

def Scheduled (ordr : OrderOn V P L) (sys : System V P' L' T' D' φ ψ) (cut : Cut V P' t J)
    (a d p c A U f b π v W j h C' f₀ τ : V.obj) :=
  let M := Cross.graph ordr
  let o' := cut_order sys.iter.orderOn cut
  let N := Cross.graph o'
  ∃ K β μ R S D T σ ι α γ δ m q q'' r q' y₀ x y yes H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁,
    Translation M N d A U f b π v W j K β μ R S D T σ ∧
    ReadBack M N.carrier W t j A₁ U₁ f₁ ι α γ δ ∧
    ChosenAt V φ P' L' T' D' M.carrier W f j d K p t q ∧
    (∀ i w, i ≠ V.empty → V.atPair q i w → V.atPair m i w) ∧
    Refines (internalOrder o') r m ∧ Bank13B2.Prefix V r (V.succ V.empty) q'' ∧
    Next N A U W D t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
    ContainsTests V J L' t A₁ ∧ CompleteAt N A₁ U₁ f₁ ∧
    (∀ i, V.mem i t → Window o' A₁ q' i) ∧
    Rise.Ready V P' L' A₁ ∧ V.mem S A₁ ∧ V.mem T A₁ ∧ V.mem r A₁ ∧
    real V x ∧ real V y ∧ ¬sign yes (V.atPair C' x y) ∧ Contrary N h x r T yes U₁ f₁ ∧
    Refines (internalOrder o') q' r ∧ Refines (internalOrder ordr) y₀ c ∧
    Refines (internalOrder ordr) c p ∧
    Reading.Master V M.carrier M.edges A y₀ ∧ Reading.Master V N.carrier N.edges A₁ q' ∧
    Calendar V J L' S W A A₁ ∧ Timely V J L' A₁ q' t ∧
    Grids ordr o' A W f j a d t K β A₁ y₀ q' τ σ ∧
    (∀ {G}, ∀ g : Generic (internalOrder o') G, q' ∈ G →
      Inner V A S f₁ (Collected V A₁ f₁ G) = Rows N g M.carrier A W β ∧
      ∀ n, V.mem n V.omega → (g.mem (check N g n) (g.name σ) ↔
        Bank13B2.read V (Collected V A₁ f₁ G) (V.app f₁ T) n)) ∧
    (∀ {Z}, ∀ z : Generic (internalOrder ordr) Z, p ∈ Z →
      Reading.Hits V M.carrier M.edges A Z →
      (extension M z).atPair (z.name f₀) (check M z x) (check M z y) →
      ¬Matches M N A S f₁ U₁ r z) ∧
    ∀ {Z}, ∀ z : Generic (internalOrder ordr) Z, y₀ ∈ Z →
      let F := Rows M z N.carrier A₁ t γ
      (extension M z).atPair (z.name f₀) (check M z x) (check M z y) ∧
      Visible (checkInclusion M z) (z.name δ) (Collected V A₁ f₁ F) ∧
      FirstLevels V J L' A₁ F ∧ q'' ∈ F ∧
      (∀ Y, Coherent ordr o' A W f j d K A₁ t f₁ ι α q' Z Y → Matches M N A S f₁ U₁ r z) ∧
      ∃ G, ∃ g : Generic (internalOrder o') G, q' ∈ G ∧ FirstCut M N g Z A W β a ∧
        FirstCut N M z G A₁ t γ V.empty ∧
        JoinedAt ordr o' A W f j d K A₁ t f₁ ι α q' (V.succ a) Z G

end IU13B1.Gap
