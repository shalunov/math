import IU13BPriorCrossing

namespace IU13B1.Prior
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

variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable {U₀ ρ₀ f₀ f' u' g' z' C' h : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (sys : System V P' L' T' D' φ ψ)
    (s₀ : Cross.Stage V P' L' T' D' Q' R' V.empty)
    (m₀ : Mounted s₀ X₁ Y₁ U₁ H₁)
include w₀ m₀ in
theorem crossing [Countable V.obj] (base : Refines Ω c p)
    (old : Opens Ω A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) c)
    (live : Insists Ω A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) c)
    (graph : Overlap.Recorded M A₀ U₀ ρ₀ f₀)
    (trace : Short.Trace M C' f₀ E τ p₀) (ev₀ : Evaluator M h V.empty (V.succ V.one) V.empty E)
    (rel₀ : Reliable M h p₀ τ) (le₀ : Refines Ω p p₀)
    (mc : Reading.Master V M.carrier M.edges A c)
    (seps : ∃ N₀ : Presentation (tripleOrder A₀), Separates N₀ U₀ ρ₀)
    (wd : ∀ {Z}, ∀ z : Generic Ω Z, Verdict M z a) (clip₀ : Trim M a)
    {j₀ : V.obj} (fy : Faithful M A W f d K₁ j₀ ξ b π v τ c)
    (pair : Pairing V h) (bl : Blocks sys C' h)
    (o : V.Ordinal d) (mp : V.mem p M.carrier)
    (shape : ∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x)
    (pre : ∀ x, V.mem x I ↔ V.mem x M.carrier ∧ early V x a)
    (fix : ∀ {Z}, Generic Ω Z → ∀ x, V.mem x I ↔ x ∈ Z ∧ early V x a)
    (lI : V.mem I A) (lock : Locked V M.carrier I A f a)
    (good : ∀ x u, V.mem x M.carrier → V.atPair x a u → Triple A₀ (interpret V I u))
    (front : ∀ {Z F}, Generic Ω Z → Generic (tripleOrder A₀) F →
      Pull V U₀ ρ₀ F = Motion.View V U₀ Z →
      ∀ x, V.mem x M.carrier → early V x (V.succ a) →
        (x ∈ Z ↔ ∀ u, V.atPair x a u → interpret V I u ∈ F))
    (hk : V.mem k V.omegaOne) (tk : V.sub t k) (cut : Cut V P' k J)
    (ml : V.Map l V.omega B) :
    Crossing M sys cut hk a d p c t A U f b π v W j h C' f₀ l τ ξ := by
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
  obtain ⟨_,A₁,U₁,f₁,_,_,_,_,_,_,_,_,_,I',_,nx,rd,sa,ta,pa,bad₁,u₀,sv,hg⟩ :=
    jury w₀ sys hk cut tr₀ le.1 ml pair hx rj
  obtain ⟨y₀,zp,supply⟩ := join _ (u₀.trans le)
  refine ⟨K,β,μ,R,S,D,T,σ,q,m,q',I',y₀,x,y,yes,_,_,_,_,_,_,_,_,_,_,_,_,_,
    tr₀,ch,keep,le,nx,rd,sa,ta,pa,hx,hy,bad,bad₁,zp,?_⟩
  intro Z z hz
  obtain ⟨N₀,sep⟩ := seps
  obtain ⟨_,seen⟩ := recover M N₀ sep
  obtain ⟨F,yg,rel,G'',g'',u'',st''⟩ := supply z hz
  have := extension_countable M z
  obtain ⟨N₁,l',G',J',cc,g',ux,st,vis⟩ :=
    carry_start s₀ (tk _ w₀.spine.positive) k' cut g'' (seen z yg rel) st'' u''
  obtain ⟨e',_,co,_⟩ := embed_extension N g' vis
  obtain ⟨_,vs⟩ := observe vis nx.data.collapse.maps.1
  obtain ⟨G,g,rfl⟩ := enlarge_filter sys.iter k' cut g'
  have same (a b) (ha : real V a) (hb : real V b) :=
    (graph z yg rel a b ha hb).trans ((origin_graph s₀ m₀ yg st a b).trans (eq g' a b ha hb).symm)
  have init := first_trace w₀ s₀ m₀ cut k' (tk _ w₀.spine.positive) g' yg st z lock
    good (front z yg rel) shape (basal w₀ tr₀ g' pre fix lI)
  have qg := g'.weaker _ ux _ u₀
  have mg := g'.weaker _ qg _ le
  have gr := (same x y hx hy).mpr (no g' qg).1
  obtain ⟨can,inner⟩ := hg g' ux
  have cz := z.weaker _ hz _ zp
  have pg := z.weaker _ cz _ (base.trans le₀)
  have hit := master_hits M mc z cz
  have no_match : ¬ Matches M N A S f₁ U₁ q' z := by
    rintro ⟨_,_,gen,vis',hp,match'⟩
    have resp := transfer w₀ tr₀ nx sa ta bad₁ z hit (rel₀.2 z pg) gen vis' hp match'
    exact bad (sign_trace z pg hx hy gr ev₀ rel₀ trace resp)
  obtain ⟨n,mn,ne⟩ := separate_words z l' pair hx hy pg gr ev₀ rel₀ trace bad bad₁ can.1 vs can.2.1
  have fail := misread w₀ tr₀ nx z g' shape hit sa ta (master_hits N sv g' ux) mn ne
  obtain ⟨q₀,i₀,u,fa⟩ := locate w₀ z g' l' e' co o shape (wd z) fail
  obtain ⟨_,cap,full,_⟩ := fy.2 z cz
  have clash := conflicting w₀ tr₀ z g' l' e' co shape cap full fa
  refine ⟨gr,no_match,G,g,can,inner,init,
    afterwards w₀ sys cut k' tk g ch keep mg.1 o (shape _ mp w₀.cond) tr₀,
    N₁,l',e',cc,co,⟨n,mn,ne⟩,q₀,i₀,u,?_,fa,clash⟩
  obtain ⟨mc₀,ma₀,wi,entry,_,vote₀,bad₀⟩ := fa
  obtain ⟨_,d₀,ia⟩ := (w₀.spine.coords _).mp wi
  rcases o.2.2 _ _ w₀.position d₀ with e|r|s
  · subst i₀
    have h := good _ _ mc₀ entry
    have y := ((shape q₀ mc₀ ma₀).location _ _ entry).2.2
    have v := first_vote s₀ m₀ cut k' (tk _ w₀.spine.positive) g' yg st
      (basal w₀ tr₀ g' pre fix lI) y h (lock _ _ mc₀ entry y _ h)
    exact (bad₀ (v.trans (opening z (wd z) clip₀ (front z yg rel) mc₀ entry vote₀))).elim
  · exact r
  exact (ia s).elim

end IU13B1.Prior
