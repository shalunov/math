import IU13BSupportStable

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


variable (sys : System V P L T D φ ψ) (s₀ : Cross.Stage V P L T D Q R V.empty)
    (m₀ : Mounted s₀ X Y U H) (A₀ : Stock V)

variable {Rel : Set V.obj → Set V.obj → Prop}

include m₀ in
/-- The first hull is served on the entire ω₁ order. Every later
intermediate height and every refinement inherit all decisions. -/
theorem firm [Countable V.obj] (i : V.mem a d) (o : V.Ordinal d)
    (old : Opens Ω A₀ Rel p) (live : Insists Ω A₀ Rel p)
    (M : Presentation Ω) (w : Cut V P V.omegaOne S)
    (τ ν : V.obj) (l₀ : List Formula) (params : List V.obj) :
    let N := Cross.graph (cut_order sys.iter.orderOn w)
    ∃ H' A U' f b π s r v X' Y' Z₀ W t j,
      Source M a d p τ H' A U' f b π s r v X' Y' Z₀ W t j l₀ ∧
      Rise.Ready V P L A ∧ (∀ x ∈ params, V.mem x A) ∧
      ∃ q c π' s' r' v', Reading.Master V S L A q ∧
        Reading.Reader N A b π' ν s' r' v' ∧ V.mem c V.omegaOne ∧ V.mem t c ∧
        ∀ k J, V.sub c k → V.mem k V.omegaOne → ∀ cut : Cut V P k J,
          let O' := internalOrder (cut_order sys.iter.orderOn cut)
          V.mem q J ∧ (∀ l, Refines O' l q → Overlap.Joins Ω O' A₀ Rel Q R p l) ∧
          ∀ {G}, Generic O' G → q ∈ G → Stable N A b π' ν s' r' v' G J := by
  intro N
  obtain ⟨c,hc,slot⟩ := old
  obtain ⟨r,u,hr,h₀,h₁⟩ := every_slot s₀ m₀ c hc
  obtain ⟨D',dh⟩ := Cross.digits N V.omega ν
  obtain ⟨_,_,Z',sch⟩ := Reading.schedule V N.carrier N.edges D'
  obtain ⟨H',A,U',f,b,π,s,r',v,X',Y',Z₀,W,t,j,src,e,m,serve⟩ :=
    Overlap.common sys M i o p τ l₀ (V.omegaOne :: r :: Z' :: params)
  have ord := V.laws.omegaTwo_spec
  have one := ord_mem ord.1.1 ord.2.1
  have h₀' := one.1 _ src.spine.short _ src.spine.positive
  have sub : V.sub (V.succ V.empty) V.omegaOne := fun _ h =>
    ((V.mem_succ _ _).mp h).elim (one.1 _ h₀' _) (fun a => a.symm ▸ h₀')
  obtain ⟨q,l,mt⟩ := serve _ S (m _ (by simp)) ord.2.1 w _
    (cut_inside s₀.right w sub _ hr) (m _ (by simp))
  obtain ⟨π',s',r₀,v',read⟩ := Reading.reader N dh sch
    (src.main.collapse.hull.elements _ (m _ (by simp)) sch.2.2.1)
    src.main.read.domain src.main.read.full
  obtain ⟨z,hz,tz,bq,ba⟩ := bound sys.iter w e src.main.collapse.hull.count mt.1 src.spine.short
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,src,e,fun x h => m x (by simp [h]),
    _,_,_,_,_,_,mt,read,hz,tz,?_⟩
  intro k J sk hk cut O'
  have hi := ord.1.1.1 _ ord.2.1 _ hk
  have nk := (ord_mem ord.1.1 hi).1 _ (sk _ tz) _ src.spine.positive
  refine ⟨(cut _).mpr ⟨((w _).mp mt.1).1,fun x h => sk x (bq x h)⟩,?_,?_⟩
  · intro y hy
    apply Overlap.transfer sys s₀ m₀ A₀ cut hi nk c slot live hy.1
    intro G F g h' started
    have j' := ((meeting_iff _).mp g).weak _ _ h' ((w _).mp mt.1).1 hy.2.2
    have m' := ((meeting_iff _).mp g).weak _ _ j' ((s₀.right _).mp hr).1 l
    exact h₁ ▸ (started _ hr).mp m' u h₀
  exact fun g h => stable sys.iter hk cut w N mt read
    (fun y y₀ y₁ x hx => sk _ (ba y y₀ y₁ x hx)) g h

end IU13B1.Supports
