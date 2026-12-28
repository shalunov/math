import IU13BRunBound
import RiseOriginalHeight
import IU13BTraceExact

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


open IU13B1.Large IU13B1.SmallNames Rank

/-- The actual composition from the original consistency assumption,
including the image of both cardinals, properness, the two chain/size
bounds, actual filters and the exact residual alternatives. -/
theorem run (h₀ : IU16410.Consistent Premise) :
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
                (Conclusion E ∨ Residual sys M g) := by
  obtain ⟨V,c,δ,κ,w,l,u⟩ := Ground.countable_premise h₀
  obtain ⟨sm,G,z,one,real,ch,height,P,L,T,D,φ,ψ,sys,grounds,X,d,size,small,I,h,g,
    seg,same,above,count,final⟩ := actual_small_run w.1.1.1 w.1.2.1 w.1.2.2.2
  have cw : Countable (Ext z).obj := extension_countable (pres V) z
  obtain ⟨w',l',u'⟩ := small_extension_full (pres V) z w l u sm
  let N := Cross.graph (restricted_order sys.iter.orderOn d)
  let M := Cross.graph sys.iter.orderOn
  obtain ⟨w'',l'',u''⟩ := small_extension_full N h w' l' u' small
  refine ⟨V,δ,κ,c,w,l,u,sm,G,z,cw,one,real,ch,height,w',l',u',P,L,T,D,φ,ψ,sys,grounds,
    X,d,size,small,I,h,g,seg,same,count,final,above,?_⟩
  obtain ⟨j,onto,eq,_⟩ := same
  have a := IU13B1.Transport.retained j onto w'' l'' u''
  change ∀ t, j.j (check N h t) = check M g t at eq
  have move {E : ZFCModel.{0}} {x y s t : E.obj} (a : x = s) (b : y = t)
      (z : Woodin E x ∧ E.mem x y ∧ Large.Measurable E y) :
      Woodin E s ∧ E.mem s t ∧ Large.Measurable E t := by
    cases a
    cases b
    exact z
  obtain ⟨m₁,m₂,m₃⟩ := move (E := extension M g) (eq (ck z δ)) (eq (ck z κ)) a
  exact ⟨m₁,m₂,m₃,captured sys ch M g,diagnose sys ch M g⟩

end IU13B1.RealRun
