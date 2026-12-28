import IU13BPairMasterPlan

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


variable {U₀ ρ₀ f₀ f' u' g' z' C' h : V.obj} {A₀ : Stock V}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
def ComparisonData (ordr : OrderOn V P L) (sys : System V P' L' T' D' φ ψ)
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
      Plan ordr sys cut a d p c A U f b π v W j h C' f₀ τ

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}


variable {Z₂ : Set (s₀.world g).obj}
  (z₂ : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) car)) Z₂)



include sys k₀ dd ai car in
theorem comparison_data [Countable V.obj]
    (sys₂ : System (s₀.world g) P₂ L₂ T₂ D₂ φ' ψ')
    (gr : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₂)
    (τ₂ l₂ : (s₀.world g).obj) (ls : List Formula) :
    let e := checkInclusion s₀.site (s₀.before g)
    let I := filterObj s₀.site (s₀.before g)
    let o := tail_order e (cut_order s₀.it.orderOn k₀) car
    Simultaneous o sys₂ I (e.j a) (e.j d) p₂ τ₂ h₂ A₂ f₂ l₂ ls →
      ComparisonData o sys₂ I (e.j a) (e.j d) p₂ τ₂ h₂ A₂ f₂ l₂ ls := by
  intro e I o
  have := extension_countable s₀.site (s₀.before g)
  rintro ⟨rules,p,c,H',A',_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,le,cp,w,ready,pf,lock,mc,fy,readings,pers,prof,jt⟩
  obtain ⟨η,v,r⟩ := universal_readings sys s₀ g k₀ dd ai car w
  refine ⟨rules,p,c,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,le,cp,w,ready,pf,lock,mc,fy,readings,pers,prof,
    ⟨η,v,r⟩,?_⟩
  intro J cut
  obtain ⟨l,m⟩ := jt _ cut
  exact ⟨l,master_plan o w sys₂ cut prof r gr (old_slots s₀ g) m⟩

end IU13B1.PairedCuts
