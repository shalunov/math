import IU13BHDecUpgrade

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

variable {C' f₀ : V.obj}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
def UniformComparison (ordr : OrderOn V P L) (sys : System V P' L' T' D' φ ψ)
    (I a d p₀ τ h C' f₀ roster : V.obj) (ls : List Formula) :=
  let M := Cross.graph ordr
  ∃ rules : List Formula, ∃ p c H A U f b π s r v X Y Z₀ W t j K j₀ β,
    Refines (internalOrder ordr) p p₀ ∧ Refines (internalOrder ordr) c p ∧
    Source M a d p τ H A U f b π s r v X Y Z₀ W t j (Causal.missed :: Supports.forms (rules ++ ls)) ∧
    Rise.Ready V P' L' A ∧ V.mem I A ∧ Locked V M.carrier I A f a ∧
    Reading.Master V M.carrier M.edges A c ∧
    Faithful M A W f d K j₀ β b π v τ c ∧
    (∃ I', ∀ {G}, ∀ g : Generic (internalOrder ordr) G, c ∈ G → CandidateAt M A U f p roster I' g) ∧
    Persistent M sys I a d A U f b π v W j t ∧
    ProfileAt ordr A W c a d ∧
    (∃ η, Entries M η ∧ ReadsAll ordr A W η) ∧
    ∀ J, ∀ cut : Cut V P' t J, Joint ordr sys cut a d p c A U f b π v W j h C' f₀ τ ∧
      UniformPlan ordr sys cut a d p c A U f b π v W j h C' f₀ τ


theorem improved [Countable V.obj] (ordr : OrderOn V P L) (sys : System V P' L' T' D' φ ψ)
    (roster : V.obj) (ls : List Formula)
    (c : ComparisonData ordr sys I a d p₀ τ h C' f₀ roster ls) :
    UniformComparison ordr sys I a d p₀ τ h C' f₀ roster ls := by
  obtain ⟨rules,p,c,H,A,U,f,b,π,s,r,v,X,Y,Z₀,W,t,j,K,j₀,β,
    h₀,h₁,src,ready,ia,lock,mc,fy,data,pers,prof,⟨η,ent,rr⟩,both⟩ := c
  refine ⟨rules,p,c,H,A,U,f,b,π,s,r,v,X,Y,Z₀,W,t,j,K,j₀,β,h₀,h₁,src,ready,ia,lock,mc,fy,data,
    pers,prof,⟨η,ent,rr⟩,?_⟩
  intro J ct
  obtain ⟨a,b⟩ := both J ct
  exact ⟨a,upgrade ordr src sys ct prof rr b⟩

variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a)
    (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))
    (mt : Mounted s₀ X Y U H)
variable {X₀ : (s₀.world g).obj}


variable {P₂ L₂ T₂ D₂ : (s₀.world g).obj} {φ' ψ' : Formula}

include sys mt in
theorem original_uniform [Countable V.obj] (s : Comparison s₀ g A₀ z₀ X₀)
    (sys₂ : System (s₀.world g) P₂ L₂ T₂ D₂ φ' ψ')
    (no : ¬AtOne sys₂ X₀) :
    let M := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let I := filterObj s₀.site (s₀.before g)
    ∃ d, V.mem a d ∧ V.mem d V.omegaTwo ∧ V.Cofinality V.omegaOne d ∧
      ∃ J, ∃ k₀ : Cut V P d J, ∃ Y₀, ∃ car : Carrier e J a (segment V G Q) Y₀,
      let o := tail_order e (cut_order s₀.it.orderOn k₀) car
      let B := Cross.graph o
      ∃ z : Generic (internalOrder o) (Tail.projected e (Cross.segment V G J)),
        ∃ f, GraphName B (e.j a) I (e.j R) f ∧
          ∀ h, Pairing M h → ∃ U p τ, Evaluator B h M.empty (M.succ M.one) M.empty U ∧
            p ∈ Tail.projected e (Cross.segment V G J) ∧ Reliable B h p τ ∧
            Short.Trace B X₀ f U τ p ∧ Shorter s₀ g k₀ car z X₀ h τ ∧
              ∀ ls : List Formula, ∀ l₂ B₂, M.Map l₂ M.omega B₂ →
              UniformComparison o sys₂ I (e.j a) (e.j d) p τ h X₀ f l₂ ls := by
  obtain ⟨d,i,j,cf,J,k,Y,car,u,f,gr,all⟩ := PairedCuts.original_comparison sys s₀ g A₀ z₀ mt s sys₂ no
  have := extension_countable s₀.site (s₀.before g)
  refine ⟨d,i,j,cf,J,k,Y,car,u,f,gr,?_⟩
  intro h pair
  obtain ⟨U,p,τ,ev,pg,rel,tra,shr,readings⟩ := all h pair
  exact ⟨U,p,τ,ev,pg,rel,tra,shr,
    fun ls l₂ B₂ ml => improved _ sys₂ l₂ ls
      (readings ls l₂ B₂ ml)⟩


end IU13B1.HullDecisions
