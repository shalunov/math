import TreeLimitTest
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension Cross StemCode
namespace Reading
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
variable {π τ ρ₀ δ₀ γ₀ : V.obj}

variable {Z : V.obj} {forms : List Formula}

theorem closed_cut (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (g : Generic (internalOrder it.orderOn) G) :
    ∀ p ∈ segment V G Q, ∀ q, Short V a p q → q ∈ segment V G Q := by
  rintro p h q ⟨i,m,u⟩
  have b := V.laws.omegaTwo_spec.1.1.1 _ ha _ m
  obtain ⟨v,l,_⟩ := it.projections.restrict _ b _ _ (g.valid _ h.1) u
  exact ⟨g.weaker _ h.1 _ ⟨g.valid _ h.1,v,l⟩,(c _).mpr
    ⟨v,fun _ w => (ord_mem V.laws.omegaTwo_spec.1.1 ha).1 _ m _ (prefix_early u _ w)⟩⟩

theorem run_reader (it : Iteration V P L T D₀) (ha : V.mem a V.omegaOne)
    (c : Cut V P a Q) (τ : V.obj) (forms : List Formula) (params : List V.obj) :
    let M := Cross.graph (cut_order it.orderOn c)
    ∃ k χ H A U f b π d r v X Y Z, Fragment.Universe V k χ H ∧
      Setup M H A U f a b π τ d r v X Y Z forms ∧ (∀ x ∈ params, V.mem x A) ∧
      ∀ {G} (g : Generic (internalOrder it.orderOn) G),
        let h := segment_generic it (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ ha) c g
        let I := Stream V b (segment V G Q)
        let J := Shorter V π X Z I
        (Meets V Q L (allShorter V G a Q) ↔ segment V G Q = allShorter V G a Q) ∧
        (∃ t, (extension M h).mem t (C (extension M h)) ∧
          ∀ i, V.mem i V.omega → ((extension M h).mem (check M h i) t ↔ i ∈ I)) ∧
        (Pass V π d r X Y I ↔ Hits V M.carrier M.edges A (segment V G Q)) ∧
        (Pass V π d r X Y J ↔ LocalFilter V M.carrier M.edges A (Listed V A M.carrier a (segment V G Q))) ∧
        (Pass V π d r X Y J →
          ((Hits V M.carrier M.edges A (segment V G Q) ↔ I = J) ∧
          (Hits V M.carrier M.edges A (segment V G Q) → ∀ i, V.mem i V.omega →
            ((extension M h).mem (check M h i) (h.name τ) ↔ Scan V π v J i)))) := by
  intro M
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,z,m,w⟩ := setup M a τ (below_one ha) forms params
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,z,m,w,?_⟩
  intro G g h I J
  have i := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ ha
  exact ⟨limit_test it i c g,stream_real M h m.read.domain,m.check h (closed_cut it i c g)⟩
end Reading

end IU13B2.Dyadic.InternalTree
