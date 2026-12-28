import IU13BHDecChoose

namespace IU13B1.HullDecisions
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

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (trn : Translation (Cross.graph ordr) (Cross.graph other) d A U f b π v W j K β μ R S D T σ)
variable {ι α γ δ η f₀ C' : V.obj}

def Separate (ordr : OrderOn V P L) (other : OrderOn V P' L')
    (A W f j d K A₁ t f₁ ι α q : V.obj) (Z : Set V.obj) :=
  ∀ i, V.mem i W → ∃ k Y, V.mem k W ∧ V.sub i k ∧
    JoinedAt ordr other A W f j d K A₁ t f₁ ι α q k Z Y

def ShortViews (M : Presentation Ω) (other : OrderOn V P' L')
    (A W β j q A₁ : V.obj) (Z F : Set V.obj) :=
  ∀ i, V.mem i W → ∃ G, ∃ g : Generic (internalOrder other) G, q ∈ G ∧
    Agrees V P' A₁ (V.app j i) F G ∧ Fit M (Cross.graph other) g A W β i Z

include src trn in
theorem separate_views [Countable V.obj] (top : V.mem d V.omegaTwo)
    (bk : ReadBack (Cross.graph ordr) (Cross.graph other).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (col : Collapse V H₁ A₁ U₁ f₁ l₁) (z' : Generic (internalOrder ordr) Z)
    (pr : Projections V P' L') (mp : V.mem q P')
    (runs : Separate ordr other A W f j d K A₁ t f₁ ι α q Z) :
    ShortViews (Cross.graph ordr) other A W β j q A₁ Z
      (Rows (Cross.graph ordr) z' (Cross.graph other).carrier A₁ t γ) := by
  intro i iw
  obtain ⟨k,Y,kw,ik,l⟩ := runs _ iw
  obtain ⟨G,g,m,fit,ok⟩ := align ordr other src trn top bk col z' pr mp kw l
  have sp := src.spine
  have ot := ord_mem V.laws.omegaOne_spec.1.1 sp.short
  have sub : V.sub (V.app j i) (V.app j k) := by
    intro y ym
    obtain ⟨x,xw,rfl⟩ := sp.onto.2 _ (ot.1 _ (sp.onto.1.2 _ iw).1 _ ym)
    exact (sp.order _ _ xw kw).mpr (ik _ ((sp.order _ _ xw iw).mp ym))
  exact ⟨_,g,m,fun _ a₀ n e₀ => (ok _ n (early_mono sub e₀)).2 a₀,
    fun _ hp ha ep => fit _ hp ha (early_mono ik ep)⟩

end IU13B1.HullDecisions
