import IU13BHDecMatches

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

variable {α γ δ ι : V.obj}
variable {η f₀ x₀ y₀ h C' : V.obj}
variable (sys : System V P' L' T' D' φ ψ) (ct : Cut V P' t J)

def UniformPlan (ordr : OrderOn V P L) (sys : System V P' L' T' D' φ ψ) (ct : Cut V P' t J)
    (a d p c A U f b π v W j h C' f₀ τ : V.obj) :=
  let M := Cross.graph ordr
  let o' := cut_order sys.iter.orderOn ct
  let N := Cross.graph o'
  ∃ K β μ R S D T σ ι α γ δ u r q x y yes H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁,
    Translation M N d A U f b π v W j K β μ R S D T σ ∧
    ReadBack M N.carrier W t j A₁ U₁ f₁ ι α γ δ ∧
    Next N A U W D t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
    Rise.Ready V P' L' A₁ ∧ V.mem S A₁ ∧ V.mem T A₁ ∧ V.mem r A₁ ∧
    real V x ∧ real V y ∧ ¬sign yes (V.atPair C' x y) ∧ Contrary N h x r T yes U₁ f₁ ∧
    Refines (internalOrder o') q r ∧
    UniformAt o' A₁ t q ∧ Adjustable o' A₁ q t ∧ Continues ordr o' A W f j d K A₁ t f₁ ι α q ∧
    LimitRule ordr o' A W f j d K A₁ t f₁ ι α q ∧
    Calendar V J L' S W A A₁ ∧ ContainsTests V J L' t A₁ ∧ CompleteAt N A₁ U₁ f₁ ∧
    V.mem u P ∧ early V u (V.succ a) ∧ Reading.Master V M.carrier M.edges A c ∧
    (∃ y₀, Refines (internalOrder ordr) y₀ p ∧ Bank13B2.Prefix V y₀ (V.succ a) u ∧
      Reading.Master V M.carrier M.edges A y₀ ∧ ∃ old, Grids ordr o' A W f j a d t K β A₁ y₀ old τ σ) ∧
    ∀ {Z}, ∀ z : Generic (internalOrder ordr) Z, u ∈ Z →
      Original M x y f₀ Z z ∧ RootPair ordr o' A W f j d K A₁ t f₁ ι α q a Z ∧
      (Separate ordr o' A W f j d K A₁ t f₁ ι α q Z → Matches M N A S f₁ U₁ r z) ∧
      (p ∈ Z → Reading.Hits V M.carrier M.edges A Z → ¬ Matches M N A S f₁ U₁ r z)


include src in
theorem upgrade [Countable V.obj] (prof : ProfileAt ordr A W c a d) (entries : ReadsAll ordr A W η)
    (m : Plan ordr sys ct a d p c A U f b π v W j h C' f₀ τ) :
    UniformPlan ordr sys ct a d p c A U f b π v W j h C' f₀ τ := by
  obtain ⟨K,β,μ,R,S,D,T,σ,ι,α,γ,δ,u,r,q,x,y,yes,H₁,A₁,U₁,f₁,b₁,π₁,s₁,r₁,v₁,X₁,Y₁,Z₁,l₁,
    tr,bk,nx,rd,sa,ta,pa,hx,hy,bad,rej,qr,adj,_,_,cal,tb,co,up,ue,mc,data,init⟩ := m
  have sp := src.spine
  have lim := spine_limit sp prof.small prof.limit prof.next src.position
  have ht := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short
  have pro := cut_projection sys.iter (ord_mem V.laws.omegaTwo_spec.1.1 ht) ct
  have kk := lim _ sp.positive
  obtain ⟨q',_,flex,unif,e',old,new⟩ :=
    choose_uniform sys ct ht lim rd sp.positive nx.data.coords pa qr (adj.1.2.2.1 _ kk)
  have index : V.app j (V.succ a) = V.succ V.empty := by
    have wa := (sp.coords _).mpr ⟨src.low,src.position,not_self⟩
    rw [spine_next sp prof.small prof.limit prof.next src.position wa,sp.first]
  refine ⟨K,β,μ,R,S,D,T,σ,ι,α,γ,δ,u,r,q',x,y,yes,H₁,A₁,U₁,f₁,b₁,π₁,s₁,r₁,v₁,X₁,Y₁,Z₁,l₁,
    tr,bk,nx,rd,sa,ta,pa,hx,hy,bad,rej,e',unif,flex,
    continued ordr sys ct ht lim rd nx.data.coords flex,
    close_limits ordr src sys ct tr nx bk prof entries q',cal,tb,co,up,ue,mc,data,?_⟩
  intro Z z uz
  obtain ⟨gr,root,_,den⟩ := init z uz
  exact ⟨gr,root_exchange ordr _ pro (V.laws.omegaTwo_spec.1.1.1 _ ht _ kk)
    old new index e'.1 root,
    separate_matches ordr src sys ct tr nx bk z prof entries unif flex.1.1 flex.1.2.2.1
      tb co sa e'.2.1 pa e'.2.2 cal,den⟩

end IU13B1.HullDecisions
