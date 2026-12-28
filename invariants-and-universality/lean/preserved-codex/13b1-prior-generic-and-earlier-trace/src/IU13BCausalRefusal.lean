import IU13BCausalComparison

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

theorem reject_at [Countable V.obj] (sys : System V P' L' T' D' φ ψ)
    (s₀ : Cross.Stage V P' L' T' D' Q' R' V.empty)
    (m₀ : Mounted s₀ X₁ Y₁ U₁ H₁)
    (graph : Overlap.Recorded M A₀ U₀ ρ₀ f₀)
    (pair : Pairing V h) (bl : Blocks sys C' h)
    (src : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
    (od : V.Ordinal d) (hk : V.mem k V.omegaOne) (tk : V.mem t k) (cut : Cut V P' k J)
    (mq : V.mem q J)
    (srv : Joined Ω (Cross.graph (cut_order sys.iter.orderOn cut)) A₀
      (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) Q' R' p q A U W k)
    (ml : V.Map l V.omega B) (l₁ : List Formula) :
    ComparedAt M (Cross.graph (cut_order sys.iter.orderOn cut)) p q h C' f₀ Q' R' k
      d A U f b π v W j l l₁ := by
  let N := Cross.graph (cut_order sys.iter.orderOn cut)
  have c := V.laws.omegaTwo_spec
  have k₀ := c.1.1.1 _ c.2.1 _ hk
  have nk := (ord_mem c.1.1 k₀).1 _ tk _ src.spine.positive
  obtain ⟨K,β,μ,R,S,D,T,σ,tr₀⟩ := translate src N od
  obtain ⟨ν,norm⟩ := normalize N pair σ
  obtain ⟨f',eq⟩ := base_graph N Q' R'
  obtain ⟨u',ev⟩ := evaluator N h V.empty (V.succ V.one) V.empty
  obtain ⟨x,y,hx,hy,q',le,no⟩ :=
    bl _ _ s₀.left s₀.right _ _ hk nk cut _ _ q ν eq ev ⟨mq,fun g _ => (norm g).1⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,nx,m,args,j₀,f₁,u,z,I,sv,zp,out⟩ :=
    build sys k₀ cut src tr₀ srv le ml l₁ [x,y]
  refine ⟨K,β,μ,R,S,D,T,σ,ν,x,y,q',f',u',tr₀,norm,le,eq,ev,⟨hx,hy,no⟩,
    _,_,_,_,_,_,_,_,_,_,_,_,nx,m,args _ (by simp),args _ (by simp),j₀,f₁,u,z,I,sv,zp,?_⟩
  intro Z gen hz
  obtain ⟨F,yg,rel,G,g,ug,qg,start,_,can,inner,rd⟩ := out gen hz
  have same (u v) (hu : real V u) (hv : real V v) :=
    (graph gen yg rel u v hu hv).trans ((origin_graph s₀ m₀ yg start u v).trans
      (eq g u v hu hv).symm)
  obtain ⟨a₀,b₀⟩ := no g qg
  exact ⟨(same _ _ hx hy).mpr a₀,G,g,ug,qg,can,inner,rd,same,b₀⟩

end IU13B1.Causal
