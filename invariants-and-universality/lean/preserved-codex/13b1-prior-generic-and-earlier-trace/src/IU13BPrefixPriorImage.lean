import IU13BPrefixChildIndex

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
variable {φ₀ ψ₀ : Formula} {u₁ v₂ : V.obj}


theorem prior_image (w : Collapse V H A U f l₀) (high : V.isTrans H) (i : missed ∈ l₀)
    (e : Read.Evaluation V T F R v) (l : Listing V T F v b)
    (g : V.mem v A) (t' : V.mem T A) (r' : V.mem R A) (q' : V.mem F A) (bs : V.mem b A) :
    Read.Evaluation V (V.app f T) (V.app f F) (V.app f R) (V.app f v) := by
  obtain ⟨m,h⟩ := table_map w high i e.map g t' r'
  have tr : V.isTrans (V.app f T) := by
    intro a k z u
    obtain ⟨x,c,d',rfl⟩ := (w.graph.image t').mp k
    obtain ⟨y,m',y',rfl⟩ := (w.graph.image c).mp u
    exact (w.reflects m' t').mpr (e.trans _ d' _ y')
  refine ⟨tr,m,?_⟩
  intro u a z
  obtain ⟨x,c,d',rfl⟩ := (w.graph.image t').mp a
  rw [h _ d' c,w.graph.image (lookup w high i e.map g c d')]
  constructor
  · rintro ⟨z',j,k,rfl⟩
    obtain ⟨D,B,m',u',s'⟩ := l
    obtain ⟨a',a₁⟩ := s' _ _ d' k
    have n := (pair_domain m' a').1
    have u := lookup w high i m' bs (w.hull.pairs _ _ c j) n
    have z₁ := (m'.2 _ n).1
    obtain ⟨i',z₂,y,p',j₀,j₁,j₂,j₃⟩ := a₁
    obtain ⟨rfl,rfl⟩ := ordered_inj j₀
    rw [j₁] at u z₁
    obtain ⟨y₀,y₁⟩ := w.unpack u
    obtain ⟨a₂,a₃⟩ := (product_entry u' _ _).mp z₁
    exact ⟨_,⟨_,(w.reflects y₁ q').mpr a₃,(w.graph_entry c y₀ y₁).mpr j₂⟩,
      (h _ a₂ y₀).trans (congrArg (V.app f) (map_at e.map j₃))⟩
  rintro ⟨y,⟨p',j,k⟩,rfl⟩
  obtain ⟨p₁,p₂,p₃,rfl⟩ := (w.graph.image q').mp j
  have y' := Read.stays tr a ⟨_,(w.reflects p₂ q').mpr p₃,k⟩
  obtain ⟨v',b',l',rfl⟩ := (w.graph.image t').mp y'
  exact ⟨_,lookup w high i e.map g b' l',(e.rule _ d' _).mpr
    ⟨_,⟨_,p₃,(w.graph_entry c b' p₂).mp k⟩,rfl⟩,(h _ l' b').symm⟩

end IU13B1.Causal
