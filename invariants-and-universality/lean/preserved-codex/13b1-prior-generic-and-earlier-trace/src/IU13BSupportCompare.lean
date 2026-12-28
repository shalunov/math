import IU13BSupportGuard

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


variable {U₀ ρ₀ h f₀ : V.obj}
variable (sys : System V P L T D φ ψ) (M : Presentation Ω) (A₀ : Stock V)
  (i : V.mem a d) (o : V.Ordinal d)
  (old : Opens Ω A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) p)
  (live : Insists Ω A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) p)
  (graph : Recorded M A₀ U₀ ρ₀ f₀)
  (pair : Pairing V h) (bl : Blocks sys C₀ h)

include i o old live graph pair bl in
theorem compare [Countable V.obj] (w : Cut V P V.omegaOne S)
    (τ ν : V.obj) (l₀ l₁ : List Formula) (params : List V.obj) :
    let N := Cross.graph (cut_order sys.iter.orderOn w)
    ∃ H' A U' f b π s r v X' Y' Z₀ W t j,
      Source M a d p τ H' A U' f b π s r v X' Y' Z₀ W t j l₀ ∧
      Rise.Ready V P L A ∧ (∀ x ∈ params, V.mem x A) ∧
      ∃ q c π' s' r' v' ν', Reading.Master V S L A q ∧
        Reading.Reader N A b π' ν' s' r' v' ∧ V.mem c V.omegaOne ∧ V.mem t c ∧
        (∀ {G}, ∀ z : Generic (internalOrder (cut_order sys.iter.orderOn w)) G,
          Admits N z h ν' ∧ (Admits N z h ν → z.name ν' = z.name ν)) ∧
        ∀ k J, V.sub c k → V.mem k V.omegaOne → ∀ cut : Cut V P k J,
          let O' := internalOrder (cut_order sys.iter.orderOn cut)
          let B := Cross.graph (cut_order sys.iter.orderOn cut)
          ∃ σ x y q' f' u' Q R, Accurate B N J h q σ ν' ∧ Refines O' q' q ∧
            BaseGraph B Q R f' ∧ Evaluator B h V.empty (V.succ V.one) V.empty u' ∧
            Denial B C₀ f' u' q' σ x y ∧
            ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁,
              Next B A U' W V.omega k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
              V.mem x A₁ ∧ V.mem y A₁ ∧ V.mem q' A₁ ∧
              ∃ l z, Serves B A₁ b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ q' l ∧ Refines Ω z p ∧
                ∀ {Z}, ∀ gen : Generic Ω Z, z ∈ Z →
                  (extension M gen).atPair (gen.name f₀) (check M gen x) (check M gen y) ∧
                  ∃ G, ∃ g : Generic O' G, l ∈ G ∧ q' ∈ G ∧
                    Hits V B.carrier B.edges A₁ G ∧ Stable N A b π' ν' s' r' v' G J ∧
                    ¬((extension B g).atPair (g.name u') (g.name σ) (check B g x) ↔ V.atPair C₀ x y) ∧
                    (∀ u v, real V u → real V v →
                      ((extension M gen).atPair (gen.name f₀) (check M gen u) (check M gen v) ↔
                        (extension B g).atPair (g.name f') (check B g u) (check B g v))) := by
  intro N
  obtain ⟨ν',test⟩ := normalize N pair ν
  obtain ⟨Q,c⟩ := cut_exists V P V.empty
  obtain ⟨R,k'⟩ := cut_exists V P (V.succ V.empty)
  have ord := V.laws.omegaTwo_spec
  have z := V.laws.infinity.1.1
  have low : V.mem V.empty V.omegaTwo :=
    ord.1.1.1 _ ord.2.1 _ (V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ z)
  obtain ⟨s₀,_,_,_,_,mt⟩ := mount sys low c k'
  obtain ⟨H',A,U',f,b,π,s,r,v,X',Y',Z₀,W,t,j,src,e,m,q,c₀,π',s',r',v',mq,rd,hc,tc,build⟩ :=
    linked sys s₀ mt M w i o old live τ ν' l₀ params
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,src,e,m,_,_,_,_,_,_,_,mq,rd,hc,tc,test,?_⟩
  intro k J ck hk cut O' B
  have nk := (ord_mem V.laws.omegaOne_spec.1.1 hk).1 _ (ck _ tc) _ src.spine.positive
  obtain ⟨qJ,st,step⟩ := build _ _ ck hk cut
  obtain ⟨σ,acc⟩ := read_cut B N rd.domain pair (q := q)
    ⟨mq.1,fun g _ => (test g).1⟩ qJ st
  obtain ⟨f',b'⟩ := base_graph B Q R
  obtain ⟨u',ev⟩ := evaluator B h V.empty (V.succ V.one) V.empty
  obtain ⟨x,y,hx,hy,q',le,no⟩ := bl _ _ c k' _ _ hk nk cut _ _ _ _ b' ev acc.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,next,_,qm,args,l,z',sv,lp,supply⟩ :=
    step q' le σ l₁ [x,y]
  refine ⟨σ,x,y,q',f',u',Q,R,acc,le,b',ev,⟨hx,hy,no⟩,
    _,_,_,_,_,_,_,_,_,_,_,_,next,args _ (by simp),args _ (by simp),qm,_,_,sv,lp,?_⟩
  intro Z gen hz
  obtain ⟨F,y',eq,G,g,lg,qg,start,hits,stable'⟩ := supply gen hz
  have eq' (u v) (hu : real V u) (hv : real V v) :=
    (graph gen y' eq u v hu hv).trans ((origin_graph s₀ mt y' start u v).trans
      (b' g u v hu hv).symm)
  obtain ⟨at_xy,neg⟩ := no g qg
  exact ⟨(eq' _ _ hx hy).mpr at_xy,G,g,lg,qg,hits,stable',neg,eq'⟩

end IU13B1.Supports
