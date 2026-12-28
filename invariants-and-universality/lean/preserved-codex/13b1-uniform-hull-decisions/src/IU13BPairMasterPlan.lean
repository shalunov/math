import IU13BPairPlan

namespace IU13B1.PairedCuts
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


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)

variable {α γ δ ι : V.obj}
variable {η f₀ x₀ y₀ h C' : V.obj}
variable (sys : System V P' L' T' D' φ ψ) (ct : Cut V P' t J)


include src in
theorem master_plan [Countable V.obj] (prof : ProfileAt ordr A W c a d)
    (entry : ReadsAll ordr A W η)
    (gr : GraphName (Cross.graph ordr) a I R f₀)
    (slots : ∀ r, V.mem r R → early V r (V.succ a))
    (u : Scheduled ordr sys ct a d p c A U f b π v W j h C' f₀ τ) :
    Plan ordr sys ct a d p c A U f b π v W j h C' f₀ τ := by
  let M := Cross.graph ordr
  let o' := cut_order sys.iter.orderOn ct
  obtain ⟨K,β,μ,R,S,D,T,σ,ι,α,γ,δ,_,_,_,r,q,y₀,x,y,yes,_,A₁,_,f₁,_,_,_,_,_,_,_,_,_,
    tr,bk,_,_,_,_,nx,tb,co,wt,rd,sa,ta,pa,hx,hy,bad,bad₁,qr,yc,cp,my,_,cal,_,gd,
    _,den,realized⟩ := u
  obtain ⟨b₀,pre⟩ := prefix_exists V y₀ (V.succ a)
  have a₁ := V.laws.omegaTwo_spec.1.1.1 _ prof.small _ (prof.limit _ src.position)
  have graph : Regraph M f₀ x y (V.succ a) := restricted_graph gr slots hx hy
  have mb := (prof.proj.restrict _ a₁ _ _ yc.1 pre).1
  have first : ∀ {Z}, ∀ z : Generic (internalOrder ordr) Z, y₀ ∈ Z →
      Original M x y f₀ Z z ∧ RootPair ordr o' A W f j d K A₁ t f₁ ι α q a Z := by
    intro Z z yz
    obtain ⟨g,_,_,_,_,G,l,n,_,_,pair⟩ := realized z yz
    exact ⟨g,G,l,n,pair⟩
  have sp := src.spine
  have lim := spine_limit sp prof.small prof.limit prof.next src.position
  have ht := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short
  have pro := cut_projection sys.iter (ord_mem V.laws.omegaTwo_spec.1.1 ht) ct
  have kk := lim _ sp.positive
  obtain ⟨q',d₀,flex,e',old,new⟩ := remaster sys ct ht lim rd sp.positive nx.data.coords pa qr (wt _ kk)
  have index : V.app j (V.succ a) = V.succ V.empty := by
    have wa := (sp.coords _).mpr ⟨src.low,src.position,not_self⟩
    rw [spine_next sp prof.small prof.limit prof.next src.position wa,sp.first]
  refine ⟨K,β,μ,R,S,D,T,σ,ι,α,γ,δ,b₀,r,q',x,y,yes,_,_,_,_,_,_,_,_,_,_,_,_,_,
    tr,bk,nx,rd,sa,ta,pa,hx,hy,bad,bad₁,e',flex,
    continued ordr sys ct ht lim rd nx.data.coords flex,close_limits ordr src sys ct tr nx bk prof entry q',
    cal,tb,co,mb,prefix_early pre,prof.master,⟨y₀,yc.trans cp,pre,my,q,gd⟩,?_⟩
  intro Z z bz
  obtain ⟨g,root⟩ := after_first ordr o' prof.proj a₁ yc.1 pre graph first z bz
  have root' := root_exchange ordr o' pro (V.laws.omegaTwo_spec.1.1.1 _ ht _ kk)
    old new index e'.1 root
  exact ⟨g,root',fun _ w => unrestricted ordr src sys ct tr nx bk z prof entry
    flex.1.2.1 flex.1.1 flex.1.2.2.1 tb co sa e'.2.1 pa e'.2.2 cal w,fun pz hit => den z pz hit g⟩

end IU13B1.PairedCuts
