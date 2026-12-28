import IU13BGapSchedule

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


variable (ordr : OrderOn V P L)
variable (w₀ : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)

include w₀ m₀ in
theorem scheduled [Countable V.obj] (prof : ProfileAt ordr A W c a d)
    (base : Refines (internalOrder ordr) c p)
    (old : Opens (internalOrder ordr) A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) c)
    (live : Insists (internalOrder ordr) A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) c)
    (graph : Overlap.Recorded (Cross.graph ordr) A₀ U₀ ρ₀ f₀)
    (trace : Short.Trace (Cross.graph ordr) C' f₀ E τ p₀) (ev₀ : Evaluator (Cross.graph ordr) h V.empty (V.succ V.one) V.empty E)
    (rel₀ : Reliable (Cross.graph ordr) h p₀ τ) (le₀ : Refines (internalOrder ordr) p p₀)
    (pair : Pairing V h) (bl : Blocks sys C' h)
    (o : V.Ordinal d) 
    (sply : Supplies (Cross.graph ordr) A₀ I a)
    (wd : ∀ {Z}, ∀ z : Generic (internalOrder ordr) Z, Verdict (Cross.graph ordr) z a)
    (shape : ∀ x, V.mem x (Cross.graph ordr).carrier → V.mem x A → Hulls.Packet V A d x)
    (pre : ∀ x, V.mem x I ↔ V.mem x (Cross.graph ordr).carrier ∧ early V x a)
    (fix : ∀ {Z}, Generic (internalOrder ordr) Z → ∀ x, V.mem x I ↔ x ∈ Z ∧ early V x a)
    (lI : V.mem I A) (lock : Locked V (Cross.graph ordr).carrier I A f a)
    (good : ∀ x u, V.mem x (Cross.graph ordr).carrier → V.atPair x a u → Triple A₀ (interpret V I u))
    (front : ∀ {Z F}, Generic (internalOrder ordr) Z → Generic (tripleOrder A₀) F →
      Pull V U₀ ρ₀ F = Motion.View V U₀ Z →
      ∀ x, V.mem x (Cross.graph ordr).carrier → early V x (V.succ a) →
        (x ∈ Z ↔ ∀ u, V.atPair x a u → interpret V I u ∈ F))
    (cut : Cut V P' t J) :
    Scheduled ordr sys cut a d p c A U f b π v W j h C' f₀ τ := by
  let M := Cross.graph ordr
  have hk := w₀.spine.short
  have tk : V.sub t t := fun _ h => h
  let N := Cross.graph (cut_order sys.iter.orderOn cut)
  have k' := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ hk
  obtain ⟨K,β,μ,R,S,D,T,σ,tr₀⟩ := translate w₀ N o
  obtain ⟨q,ch⟩ := Causal.choose sys M.carrier W f j d K p t
  obtain ⟨m,mm,keep,join⟩ := over_master w₀ sys s₀ m₀ base old live ch k' tk cut
  obtain ⟨ν,norm⟩ := normalize N pair σ
  obtain ⟨f',eq⟩ := base_graph N Q' R'
  obtain ⟨u',ev⟩ := evaluator N h V.empty (V.succ V.one) V.empty
  obtain ⟨x,y,hx,hy,q',le,no⟩ := bl _ _ s₀.left s₀.right _ _ hk (tk _ w₀.spine.positive)
    cut _ _ m ν eq ev ⟨mm,fun g _ => (norm g).1⟩
  obtain ⟨yes,bad,rj⟩ := rejects (M := N) (p := q') hx ev
    (fun g => (norm g).2) (fun g h => (no g h).2)
  obtain ⟨_,A₁,U₁,f₁,_,_,_,_,_,_,_,_,_,u,nx,rd,sa,ta,pa,bad₁,u₀,sv,aq,lq,co,tb,cal,time,wt⟩ :=
    scheduled_hull sys cut w₀ tr₀ (spine_limit w₀.spine prof.small prof.limit prof.next w₀.position) Q' le.1 pair hx rj
  obtain ⟨y₀,zp,supply⟩ := join _ (u₀.trans le)
  have gd := grid_at ordr w₀ sys cut tr₀ prof zp u₀.1 wt
  obtain ⟨ι,α,γ,δ,bk⟩ := back M w₀.spine N.carrier A₁ U₁ f₁
  have lim := spine_limit w₀.spine prof.small prof.limit prof.next w₀.position
  have short := lim _ w₀.spine.positive
  obtain ⟨q'',pq⟩ := prefix_exists V q' (V.succ V.empty)
  have mp := (N.valid _).mpr le.1
  obtain ⟨_,mq⟩ := restricted_back sys.iter cut nx w₀.spine mp pa short pq
  refine ⟨K,β,μ,R,S,D,T,σ,ι,α,γ,δ,m,q,q'',q',u,y₀,x,y,yes,_,_,_,_,_,_,_,_,_,_,_,_,_,
    tr₀,bk,ch,keep,le,pq,nx,tb,co,wt,rd,sa,ta,pa,hx,hy,bad,bad₁,u₀,zp,base,
    strengthened ordr _ prof.master zp,sv,cal,time,gd,
    fun g e => Causal.through w₀ tr₀ nx sa ta g (Reading.master_hits N sv g e),?_,?_⟩
  · intro Z z pz hit gr
    have pg := z.weaker _ pz _ le₀
    rintro ⟨_,_,gen,vis',hp,match'⟩
    have resp := transfer w₀ tr₀ nx sa ta bad₁ z hit (rel₀.2 z pg) gen vis' hp match'
    exact bad (sign_trace z pg hx hy gr ev₀ rel₀ trace resp)
  intro Z z hz F₀
  obtain ⟨F,yg,rel,G',g',ux,st⟩ := supply z hz
  have same (a b) (ha : real V a) (hb : real V b) :=
    (graph z yg rel a b ha hb).trans ((origin_graph s₀ m₀ yg st a b).trans (eq g' a b ha hb).symm)
  have init := first_trace w₀ s₀ m₀ cut k' (tk _ w₀.spine.positive) g' yg st z lock
    good (front z yg rel) shape (basal w₀ tr₀ g' pre fix lI)
  have qg := g'.weaker _ ux _ u₀
  have gr := (same x y hx hy).mpr (no g' qg).1
  have wa := (w₀.spine.coords _).mpr ⟨w₀.low,w₀.position,not_self⟩
  have rev : FirstCut N M z G' A₁ t γ V.empty :=
    back_first sys.iter cut nx w₀.spine bk z s₀ m₀ aq wa sply (wd z) (fix z)
      (front z yg rel) lq st g'
  have s₂ := V.laws.omegaTwo_spec.1.1.1 _ k' _ short
  have ep := (cut_projection sys.iter (ord_mem V.laws.omegaTwo_spec.1.1 k') cut).restrict
    _ s₂ _ _ le.1 pq
  have qz := g'.weaker _ qg q'' ⟨le.1,ep.1,ep.2.1⟩
  refine ⟨gr,back_visible bk nx.data.collapse z,root_filters sys cut nx w₀.spine z g' sv wt ux lim rev,
    (rev _ (prefix_early pq)).mpr ⟨mq,qz⟩,?_,G',g',ux,init,rev,?_⟩
  · intro Y runs
    exact compare_limit ordr w₀ sys cut tr₀ nx bk z prof (z.weaker _ hz _ zp)
      time sv wt tb co sa le.1 pa u₀.2.2 cal runs
  exact initial_pair ordr w₀ sys cut tr₀ nx bk z prof g' ux init rev

end IU13B1.Gap
