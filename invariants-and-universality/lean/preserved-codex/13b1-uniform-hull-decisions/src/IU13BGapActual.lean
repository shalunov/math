import IU13BGapActualProfile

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
def Gapped (ordr : OrderOn V P L) (sys : System V P' L' T' D' φ ψ)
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
    ∀ J, ∀ cut : Cut V P' t J, Joint ordr sys cut a d p c A U f b π v W j h C' f₀ τ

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

include sys stock mt ai dd in
theorem actual [Countable V.obj] (cf : V.Cofinality V.omegaOne d) (hp : (s₀.world g).mem p₂ Y₀)
    (sys₂ : System (s₀.world g) P₂ L₂ T₂ D₂ φ' ψ')
    (gr : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₂)
    (pair : Pairing (s₀.world g) h₂) (no : ¬AtOne sys₂ A₂)
    (τ₂ : (s₀.world g).obj)
    (U₂ : (s₀.world g).obj)
    (ev₂ : Evaluator (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car))
      h₂ (s₀.world g).empty ((s₀.world g).succ (s₀.world g).one) (s₀.world g).empty U₂)
    (rel₂ : Reliable (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car)) h₂ p₂ τ₂)
    (tra₂ : Short.Trace (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car)) A₂ f₂ U₂ τ₂ p₂)
    (ls : List Formula)
    (l₂ B₂ : (s₀.world g).obj) (ml : (s₀.world g).Map l₂ (s₀.world g).omega B₂) :
    let _M := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let _B := Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) car)

    let I := filterObj s₀.site (s₀.before g)
    Gapped (tail_order e (cut_order s₀.it.orderOn k₀) car) sys₂ I (e.j a) (e.j d) p₂ τ₂ h₂ A₂ f₂ l₂ ls := by
  intro M e B I

  have := extension_countable s₀.site (s₀.before g)
  have bl := blocks sys₂ no h₂ pair
  obtain ⟨rules,law⟩ := source_lifts
  obtain ⟨Q',R',l,r,p,c,H',A',_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,le,cp,w,ready,pf,lock,mc,fy,book,pers,_⟩ :=
    paired_run sys s₀ g stock k₀ dd ai car mt hp sys₂ gr pair bl τ₂ (rules ++ ls) l₂ B₂ ml
  have o := ordinal_up e (ord_mem V.laws.omegaTwo_spec.1.1 dd)
  have loc (x) (m : M.mem x B.carrier) (v : M.mem x A') :=
    Hulls.entries sys.iter k₀ car w.main.collapse.hull x ((B.valid _).mp m) v
  obtain ⟨C₂,u⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ i => (s₀.before g).valid _ i)
  obtain ⟨N⟩ := triple_presentation stock
  obtain ⟨ρ₂,lk⟩ := link_exists s₀ g stock u N
  obtain ⟨op,live⟩ := opened sys s₀ g stock k₀ dd ai car u mt lk cp.1
  have rec' : Overlap.Recorded B stock C₂ ρ₂ f₂ := fun z y eq _ _ hx hy =>
    Overlap.graph_at s₀ g stock k₀ car u mt lk z y eq gr hx hy
  have low : M.mem M.empty M.omegaTwo := M.laws.omegaTwo_spec.1.1.1 _ M.laws.omegaTwo_spec.2.1 _
    (M.laws.omegaOne_spec.1.1.1 _ M.laws.omegaOne_spec.2.1 _ M.laws.infinity.1.1)
  obtain ⟨s',_,_,_,_,mt'⟩ := mount sys₂ low l r
  have pre (x) : M.mem x I ↔ M.mem x B.carrier ∧ early M x (e.j a) :=
    (prior_set s₀ g k₀ dd ai car x).trans (and_congr_left fun _ => (B.valid _).symm)
  have sub : M.sub (M.succ (e.j a)) (e.j (V.succ a)) := by rw [e.succ]; exact fun _ m => m
  have lift := law w (fun _ m => by simp [Supports.forms,m])
  have prof := profile sys s₀ g k₀ dd ai car cf w.spine ready.2.2.2.1 lift mc
    (fun z h => ⟨_,(fy.2 z h).2.2.1⟩)
  refine ⟨rules,p,c,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,le,cp,w,ready,pf,lock,mc,fy,book,pers,prof,?_⟩
  intro J cut
  refine combine sys₂ s' mt' _ w prof cp op live rec' tra₂ ev₂ rel₂ le pair bl o
    loc pre (fun z => forced_prior s₀ g k₀ dd ai car z) pf lock ?_ ?_ cut
  · intro x y m j
    exact viable_value s₀ g stock k₀ car mt ((B.valid _).mp m) j
  intro Z F zz yy eq x m ex
  exact first_order s₀ g stock k₀ car u lk yy zz eq ((B.valid _).mp m) (early_mono sub ex)



end IU13B1.Gap
