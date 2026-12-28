import WeftUniform
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}
variable {δ : V.obj}

theorem actual_small_reading [Countable V.obj] (o : V.Ordinal δ) (i : V.mem V.omega δ)
    (strong : ∀ a, V.mem a δ → ∃ b, V.mem b δ ∧ V.AtMost (V.power a) b) :
    (∃ b, V.mem b δ ∧ V.AtMost (pres V).carrier b) ∧
    ∃ G, ∃ z : Generic (first V) G,
      let W := Ext z
      ck z V.omegaOne = W.omegaOne ∧ ck z (C V) = C W ∧ CH W ∧ W.mem W.omegaTwo (ck z δ) ∧
      ∃ P L T D φ ψ, ∃ sys : System W P L T D φ ψ, GroundResults sys ∧
        (∀ M : Presentation (internalOrder sys.iter.orderOn), FullReading sys M) ∧
        ∃ X, ∃ d : DenseOn W P L X,
          let N := Cross.graph (restricted_order sys.iter.orderOn d)
          let M := Cross.graph sys.iter.orderOn
          W.AtMost N.carrier W.omegaTwo ∧ (∃ b, W.mem b (ck z δ) ∧ W.AtMost N.carrier b) ∧
          ∃ I, ∃ h : Generic (internalOrder (restricted_order sys.iter.orderOn d)) I,
            ∃ g : Generic (internalOrder sys.iter.orderOn) (Up W P L I),
              let E := extension M g
              let e := checkInclusion M g
              segment W (Up W P L I) X = I ∧ SameExtension N h M g ∧
              E.mem E.omegaTwo (e.j (ck z δ)) ∧ Countable E.obj ∧ FinalResults sys M g := by
  obtain ⟨l,G,z,k,u,m,a,P,L,T,D,φ,ψ,sys,w,r⟩ := Rise.actual_small_run o i strong
  have : Countable (Ext z).obj := extension_countable (pres V) z
  exact ⟨l,G,z,k,u,m,a,P,L,T,D,φ,ψ,sys,w,borel_reading sys,r⟩

end IU13B2.Dyadic.InternalTree.Loom
