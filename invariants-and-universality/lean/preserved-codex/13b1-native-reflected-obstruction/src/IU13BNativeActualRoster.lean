import IU13BSparseActual
import IU13BNativePlayRoster

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open RealRun IU13B1.Large Rank
/-- The original real-play carrier, indexed internally below the retained
measurable cardinal in the very same final model. -/
def PlayRoster (E : ZFCModel.{0}) (κ : E.obj) : Prop :=
  ∃ K Q code roster,
    E.Product (E.power E.omega) (E.power E.omega) K ∧ E.Product K K Q ∧
    E.mem E.omegaTwo κ ∧ E.Map code Q E.omegaTwo ∧ E.InjOn code Q ∧
    E.Map roster E.omegaTwo Q ∧ E.Onto roster E.omegaTwo Q ∧
    ∀ q, E.mem q Q → E.app roster (E.app code q) = q

/-- Preserve the actual complete play roster alongside the two original
outstanding alternatives; the model, long generic and payoffs do not change. -/
theorem actual_with_play_roster (h₀ : IU16410.Consistent Premise) :
    ∃ (V : ZFCModel.{0}) (δ κ : V.obj), Countable V.obj ∧ Woodin V δ ∧
      V.mem δ κ ∧ Large.Measurable V κ ∧ Large.Small V δ (pres V).carrier ∧
      ∃ G, ∃ z : Generic (IU13B2.Dyadic.first V) G,
        let W := Ext z
        Countable W.obj ∧ ck z V.omegaOne = W.omegaOne ∧ ck z (C V) = C W ∧ CH W ∧
        W.mem W.omegaTwo (ck z δ) ∧ Woodin W (ck z δ) ∧ W.mem (ck z δ) (ck z κ) ∧
        Large.Measurable W (ck z κ) ∧
        ∃ P L T D φ ψ, ∃ sys : System W P L T D φ ψ, GroundResults sys ∧
          ∃ X, ∃ d : DenseOn W P L X,
            let N := Cross.graph (restricted_order sys.iter.orderOn d)
            let M := Cross.graph sys.iter.orderOn
            W.AtMost N.carrier W.omegaTwo ∧ Large.Small W (ck z δ) N.carrier ∧
            ∃ I, ∃ h : Generic (internalOrder (restricted_order sys.iter.orderOn d)) I,
              ∃ g : Generic (internalOrder sys.iter.orderOn) (Up W P L I),
                let E := extension M g
                let e := checkInclusion M g
                segment W (Up W P L I) X = I ∧ SameExtension N h M g ∧
                Countable E.obj ∧ FinalResults sys M g ∧ E.mem E.omegaTwo (e.j (ck z δ)) ∧
                Woodin E (e.j (ck z δ)) ∧ E.mem (e.j (ck z δ)) (e.j (ck z κ)) ∧
                Large.Measurable E (e.j (ck z κ)) ∧
                (∀ R, Prescriptions E R → Successor.Captured E R) ∧
                Agreements E ∧ Derived.Abundant E (e.j (ck z δ)) ∧
                PlayRoster E (e.j (ck z κ)) ∧
                (Conclusion E ∨ Outstanding sys M g (e.j (ck z δ)) (e.j (ck z κ))) := by
  obtain ⟨V,δ,κ,c,w,i,m,b,G,z,d,u,e,ch,h,w',i',m',P,L,T,D,φ,ψ,sys,grounds,
    X,r,size,sm,I,g₀,g,seg,iso,c',final,b₀,w₀,i₀,m₀,cap,both,abundant,res⟩ := actual h₀
  have roster := IU13B1.RealRun.Native.stage_four_play_roster sys ch _ g m₀.1.1 b₀ i₀
  exact ⟨V,δ,κ,c,w,i,m,b,G,z,d,u,e,ch,h,w',i',m',P,L,T,D,φ,ψ,sys,grounds,
    X,r,size,sm,I,g₀,g,seg,iso,c',final,b₀,w₀,i₀,m₀,cap,both,abundant,roster,res⟩

end IU13B1.Sparse
