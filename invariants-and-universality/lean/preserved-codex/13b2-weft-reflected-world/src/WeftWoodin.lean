import WeftStrength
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

open IU13B1.Large
variable {δ α κ η ρ : V.obj}

def WithWoodin (V : ZFCModel.{0}) (δ : V.obj) :=
    (∃ b, V.mem b δ ∧ V.AtMost (pres V).carrier b) ∧
    ∃ G, ∃ z : Generic (first V) G,
      let W := Ext z
      Woodin W (ck z δ) ∧ ck z V.omegaOne = W.omegaOne ∧ ck z (C V) = C W ∧ CH W ∧ W.mem W.omegaTwo (ck z δ) ∧
      ∃ P L T D φ ψ, ∃ sys : System W P L T D φ ψ, GroundResults sys ∧
        (∀ M : Presentation (internalOrder sys.iter.orderOn), FullReading sys M) ∧
        (∀ J Q, W.mem J W.omegaOne → ∀ c : Cut W P J Q,
          ∀ M : Presentation (internalOrder (cut_order sys.iter.orderOn c)), PrefixReading sys c M) ∧
        ∃ X, ∃ d : DenseOn W P L X,
          let N := Cross.graph (restricted_order sys.iter.orderOn d)
          let M := Cross.graph sys.iter.orderOn
          W.AtMost N.carrier W.omegaTwo ∧ (∃ b, W.mem b (ck z δ) ∧ W.AtMost N.carrier b) ∧
          ∃ I, ∃ h : Generic (internalOrder (restricted_order sys.iter.orderOn d)) I,
            ∃ g : Generic (internalOrder sys.iter.orderOn) (Up W P L I),
              let E := extension M g
              let e := checkInclusion M g
              segment W (Up W P L I) X = I ∧ SameExtension N h M g ∧
              Woodin (extension N h) ((checkInclusion N h).j (ck z δ)) ∧
              Woodin E (e.j (ck z δ)) ∧ E.mem E.omegaTwo (e.j (ck z δ)) ∧ Countable E.obj ∧ FinalResults sys M g

/-- The Woodin is on the full iteration extension itself. The size estimate
is used only on the dense presentation. -/
theorem woodin_run [Countable V.obj] (v : Woodin V δ) : WithWoodin V δ := by
  obtain ⟨l,G,z,a,b,c,d,P,L,T,D,φ,ψ,sys,s,o,X,w,q,h,I,m,g,j,r,t,u,f⟩ :=
    actual_small_reading v.1.1.1 v.1.2.1 v.1.2.2.2
  let W := Ext z
  let N := Cross.graph (restricted_order sys.iter.orderOn w)
  have wy : Woodin W (ck z δ) := IU13B1.SmallNames.woodin_upward (pres V) z v l
  have wz := IU13B1.SmallNames.woodin_upward N m wy h
  have : Countable W.obj := extension_countable (pres V) z
  refine ⟨l,G,z,wy,a,b,c,d,P,L,T,D,φ,ψ,sys,s,o,?_,X,w,q,h,I,m,g,j,r,wz,?_,t,u,f⟩
  · intro a Q j₀ c M
    exact prefix_reading sys c (W.laws.omegaTwo_spec.1.1.1 _ W.laws.omegaTwo_spec.2.1 _ j₀)
      (below_one j₀) M
  obtain ⟨e,p,k,_⟩ := r
  have u := iso_woodin e p wz
  rw [show e.j (IU11121.Extension.check N m (ck z δ)) = _ from k (ck z δ)] at u
  exact u

theorem woodin_agreement [Countable V.obj] (v : Woodin V δ) :
    ∃ E : ZFCModel.{0}, ∃ δ, Woodin E δ ∧ E.mem E.omegaTwo δ ∧ AssertionI E ∧ DyadicAgreement E := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,t,_,u⟩ := woodin_run v
  exact ⟨_,_,w,t,u.2.2.2.1,u.2.2.2.2.1⟩

end IU13B2.Dyadic.InternalTree.Loom
