import RiseAgency
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll
variable {φ₀ : Formula} (M : Presentation O) (h : Generic O G)

theorem request_mem (k : DescribesRequest φ₀) :
    Request (extension M h) (h.name u) (h.name v) (h.name w) ↔
      ∃ p ∈ G, Interpret V M.edges (Arg V u v w) φ₀ p :=
  (k (extension M h) (h.name ∘ Arg V u v w)).symm.trans (satisfaction M h _ _)

theorem monotone_offer (o : Offer V φ₀ M.edges a R D₀ r w p x) (k : Refines O q p) :
    Offer V φ₀ M.edges a R D₀ r w q x := by
  obtain ⟨_,_,_,u,v,b,d⟩ := o
  exact ⟨_,_,_,u,v,(M.edge _ _).mpr (k.trans ((M.edge _ _).mp b)),
    (interpret_iff M _ _ k.1).mpr (monotone O _ _ ((interpret_iff M _ _ k.2.1).mp d) k)⟩

include h in
theorem in_hull (ops : Agency V φ₀ M.carrier M.edges a R A)
    (hit : Reading.Hits V M.carrier M.edges A G)
    (i : V.mem D₀ A) (j : V.mem r A) (l : V.mem w A)
    (hp : p ∈ G) (o : Offer V φ₀ M.edges a R D₀ r w p x) :
    ∃ q ∈ G, ∃ y, V.mem y A ∧ Offer V φ₀ M.edges a R D₀ r w q y := by
  obtain ⟨⟨X,hx,d⟩,c⟩ := ops _ _ _ i j l
  have dense : DenseOn V M.carrier M.edges X := by
    refine ⟨fun _ m => ((d _).mp m).1,?_⟩
    intro b u
    by_cases z : ∃ t, V.atPair M.edges t b ∧ ∃ x, Offer V φ₀ M.edges a R D₀ r w t x
    · obtain ⟨t,b,l⟩ := z
      exact ⟨_,(d _).mpr ⟨(M.valid _).mpr ((M.edge _ _).mp b).1,.inl l⟩,b⟩
    exact ⟨_,(d _).mpr ⟨u,.inr fun _ a f => z ⟨_,a,f⟩⟩,(Cross.graph_order M).refl _ u⟩
  obtain ⟨q,g,m,e⟩ := hit X hx dense
  refine ⟨q,g,c _ m (((d _).mp e).2.resolve_right ?_)⟩
  intro no
  obtain ⟨_,_,u,v⟩ := h.directed _ hp _ g
  exact no _ ((M.edge _ _).mpr v) ⟨_,monotone_offer M o u⟩

end IU13B2.Dyadic.InternalTree.Rise
