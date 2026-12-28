import IU13BSupportCompare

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


def Compared (sys : System V P L T D φ ψ) (M : Presentation Ω) (a d p τ h C₀ f₀ : V.obj)
    (w : Cut V P V.omegaOne S) (ν : V.obj)
    (l₀ l₁ : List Formula) (params : List V.obj) :=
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
                        (extension B g).atPair (g.name f') (check B g u) (check B g v)))

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g))
variable {Y₀ A' h' p' : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (i : V.mem a d)
  (v' : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (m : Mounted s₀ X Y U H)
variable {P' L' T' D' f' : (s₀.world g).obj} {φ' ψ' : Formula}

include sys A₀ m i dd in
theorem original [Countable V.obj] (h : (s₀.world g).mem p' Y₀)
    (sys' : System (s₀.world g) P' L' T' D' φ' ψ')
    (graph : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) v'))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f')
    (pair : Pairing (s₀.world g) h') (bl : Blocks sys' A' h')
    (τ' : (s₀.world g).obj) :
    let K' := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let B' := Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) v')
    ∃ S', ∃ w : Cut K' P' K'.omegaOne S', ∀ ν l₀ l₁ params,
      Compared sys' B' (e.j a) (e.j d) p' τ' h' A' f' w ν l₀ l₁ params := by
  intro K' e B'
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨V₀,v₀⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ j' => (s₀.before g).valid _ j')
  obtain ⟨N⟩ := triple_presentation A₀
  obtain ⟨ρ₀,link⟩ := link_exists s₀ g A₀ v₀ N
  obtain ⟨op,ins⟩ := opened sys s₀ g A₀ k₀ dd i v' v₀ m link h
  have gr : Recorded B' A₀ V₀ ρ₀ f' := fun z y eq _ _ hx hy =>
    Overlap.graph_at s₀ g A₀ k₀ v' v₀ m link z y eq graph hx hy
  obtain ⟨S',w⟩ := cut_exists K' P' K'.omegaOne
  exact ⟨S',w,fun ν l₀ l₁ params => compare sys' B' A₀ ((e.mem _ _).mpr i)
    (ordinal_up e (ord_mem V.laws.omegaTwo_spec.1.1 dd))
    op ins gr pair bl w τ' ν l₀ l₁ params⟩

end IU13B1.Supports
