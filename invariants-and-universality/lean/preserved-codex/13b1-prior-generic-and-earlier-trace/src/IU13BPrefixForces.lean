import IU13BPrefixMeaning

namespace IU13B1.Causal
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
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {N : V.obj} {α γ Λ : V.obj} {φ₀ ψ₀ : Formula}

open IU11121.Forcing.Syntax
variable {F' o' i' j' v' d' E₀ K₀ : V.obj}

variable {W' K' : V.obj}


theorem Clear.fits (M : Presentation Ω) (h : Clear V M.carrier M.edges V.omega E W f j d K i v N p w)
    (g : Generic Ω G) (hp : p ∈ G) : Fits M g E W f j d K i v N w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,q,r⟩ := h
  exact (assertion M g q).mp ((satisfaction M g _ _).mpr ⟨_,hp,r⟩)

theorem clear_of_fits [Countable V.obj] (M : Presentation Ω) (hp : Ω.valid p)
    (h : ∀ {G}, ∀ g : Generic Ω G, p ∈ G → Fits M g E W f j d K i v N w) :
    Clear V M.carrier M.edges V.omega E W f j d K i v N p w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,q⟩ := checks V M.carrier E W f j d K i v
  refine ⟨_,_,_,_,_,_,_,_,_,_,q,(interpret_iff M _ _ hp).mpr ?_⟩
  exact forced_not _ _ hp fun g hg => (assertion M g q).mpr (h g hg)

theorem issue [Countable V.obj] (M : Presentation Ω) (d₀ : Describes Condition φ₀)
    (ord : V.Ordinal a) (st : RankStage V a H)
    (pool : Pool V φ₀ M.carrier M.edges V.omega V.empty H N)
    (raw : Belongs V M.edges p n N) (hp : Ω.valid p)
    (o : V.Ordinal d) (m : V.Map f A U) (space : V.Product d A K) (E W j i v : V.obj) :
    ∃ w, V.atPair N w p ∧ Clear V M.carrier M.edges V.omega E W f j d K i v N p w := by
  obtain ⟨I,c⟩ := desk_name M o m space E W j i
  obtain ⟨w,r,h⟩ := guarded_child M d₀ ord st pool raw hp I v
  refine ⟨w,r,clear_of_fits M hp ?_⟩
  intro G g l J q
  rw [←(c g).unique q o space]
  exact h g l

end IU13B1.Causal
