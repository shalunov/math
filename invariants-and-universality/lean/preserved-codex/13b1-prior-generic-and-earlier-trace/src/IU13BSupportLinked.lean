import IU13BSupportRead

namespace IU13B1.Supports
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


variable {A₀ : Stock V} {Rel : Set V.obj → Set V.obj → Prop}
variable (sys : System V P L T D φ ψ)
  (s₀ : Cross.Stage V P L T D Q R V.empty) (m₀ : Mounted s₀ X Y U H)
  (M : Presentation Ω) (w : Cut V P V.omegaOne S)
  (i : V.mem a d) (o : V.Ordinal d)
  (old : Opens Ω A₀ Rel p) (live : Insists Ω A₀ Rel p)

include m₀ i o old live in
theorem linked [Countable V.obj] (τ ν : V.obj) (l₀ : List Formula) (params : List V.obj) :
    let N := Cross.graph (cut_order sys.iter.orderOn w)
    ∃ H' A U' f b π s r v X' Y' Z₀ W t j,
      Source M a d p τ H' A U' f b π s r v X' Y' Z₀ W t j l₀ ∧
      Rise.Ready V P L A ∧ (∀ x ∈ params, V.mem x A) ∧
      ∃ q c π' s' r' v', Reading.Master V S L A q ∧
        Reading.Reader N A b π' ν s' r' v' ∧ V.mem c V.omegaOne ∧ V.mem t c ∧
        ∀ k J, V.sub c k → V.mem k V.omegaOne → ∀ cut : Cut V P k J,
          let O' := internalOrder (cut_order sys.iter.orderOn cut)
          let B := Cross.graph (cut_order sys.iter.orderOn cut)
          V.mem q J ∧
          (∀ {G}, Generic O' G → q ∈ G → Stable N A b π' ν s' r' v' G J) ∧
          ∀ y, Refines O' y q → ∀ σ l₁ (args : List V.obj),
            ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁,
              Next B A U' W V.omega k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
              Rise.Ready V P L A₁ ∧ V.mem y A₁ ∧ (∀ x ∈ args, V.mem x A₁) ∧
              ∃ l z, Serves B A₁ b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ y l ∧ Refines Ω z p ∧
                ∀ {Z}, Generic Ω Z → z ∈ Z → ∃ F, Generic (tripleOrder A₀) F ∧ Rel Z F ∧
                  ∃ G, Generic O' G ∧ l ∈ G ∧ y ∈ G ∧ Starts V Q R G F ∧
                    Hits V B.carrier B.edges A₁ G ∧ Stable N A b π' ν s' r' v' G J := by
  intro N
  obtain ⟨H',A,U',f,b,π,s,r,v,X',Y',Z₀,W,t,j,h,e,m,q,c,π',s',r',v',mt,read,hc,tc,apply'⟩ :=
    firm sys s₀ m₀ A₀ i o old live M w τ ν l₀ params
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,e,m,_,_,_,_,_,_,mt,read,hc,tc,?_⟩
  intro k J ck hk cut O' B
  obtain ⟨q₀,lift,st⟩ := apply' _ _ ck hk cut
  refine ⟨q₀,st,?_⟩
  intro y hy σ l₁ args
  have ord := V.laws.omegaTwo_spec
  obtain ⟨_,_,H₁,A₁,U₁,f₁,b₁,π₁,s₁,r₁,v₁,X₁,Y₁,Z₁,u,data,a₁,e₁,_,serve⟩ :=
    cut_reader sys (ord.1.1.1 _ ord.2.1 _ hk) cut B k σ (below_one hk)
      l₁ (A :: U' :: W :: y :: args)
  have m₁ := data.collapse.hull.elements
  have h₁ := h.main.collapse
  have next : Next B A U' W V.omega k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ :=
    ⟨⟨_,_,u⟩,data,⟨a₁ _ (by simp),a₁ _ (by simp),a₁ _ (by simp),data.collapse.hull.nat⟩,
      ⟨m₁ _ (a₁ _ (by simp)) h₁.hull.count,m₁ _ (a₁ _ (by simp)) h₁.count,
        m₁ _ (a₁ _ (by simp)) h.spine.small,data.collapse.hull.digits⟩,
      fun p hp => serve p ((B.valid _).mp hp)⟩
  obtain ⟨l,sv⟩ := serve y hy.1 (a₁ _ (by simp))
  obtain ⟨z,zp,supply⟩ := lift l (sv.2.1.trans hy)
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,next,e₁,a₁ _ (by simp),
    fun x m => a₁ _ (by simp [m]),l,z,sv,zp,?_⟩
  intro Z z' hz
  obtain ⟨F,fy,rel,G,g,hl,started⟩ := supply z' hz
  have yg := g.weaker _ hl _ sv.2.1
  exact ⟨F,fy,rel,G,g,hl,yg,started,master_hits B sv.1 g hl,st g (g.weaker _ yg _ hy)⟩

end IU13B1.Supports
