import IU13BOverlapReturn

namespace IU13B1.Overlap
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


open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g))
variable {Y₀ V₀ ρ₀ p₀ c₀ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v' : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
  (m : Mounted s₀ X Y U H) (link : Link s₀ g A₀ V₀ ρ₀)
variable {Z' F' : Set (s₀.world g).obj}

variable {P' L' T' D' f' : (s₀.world g).obj} {φ' ψ' : Formula}
include sys m i d₀ in
theorem actual [Countable V.obj] (h : (s₀.world g).mem p₀ Y₀)
    (sys' : System (s₀.world g) P' L' T' D' φ' ψ')
    (graph : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) v'))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f')
    (τ' : (s₀.world g).obj) (l₀ : List Formula) (params : List (s₀.world g).obj) :
    let e := checkInclusion s₀.site (s₀.before g)
    let B' := Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) v')
    ∃ V₀ ρ₀, Carrier e R a (segment V G Q) V₀ ∧ Link s₀ g A₀ V₀ ρ₀ ∧
      Recorded B' A₀ V₀ ρ₀ f' ∧
      Across B' A₀ sys' (e.j a) (e.j d) p₀ τ' V₀ ρ₀ l₀ params := by
  intro e B'
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨V₀,v₀⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ j' => (s₀.before g).valid _ j')
  obtain ⟨N⟩ := triple_presentation A₀
  obtain ⟨ρ₀,link⟩ := link_exists s₀ g A₀ v₀ N
  obtain ⟨op,ins⟩ := opened sys s₀ g A₀ k₀ d₀ i v' v₀ m link h
  exact ⟨V₀,ρ₀,v₀,link,fun z y eq _ _ hx hy =>
    graph_at s₀ g A₀ k₀ v' v₀ m link z y eq graph hx hy,
    across sys' ((e.mem _ _).mpr i) (ordinal_up e (ord_mem V.laws.omegaTwo_spec.1.1 d₀))
      op ins B' τ' l₀ params⟩

end IU13B1.Overlap
