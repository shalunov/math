import IU13BRunSeparate

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.Large Rank

def Obstructions (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :=
  let E := extension M g
  ∃ t B P' F d W I, (∀ U, E.mem U t ↔ CantorOpen E U) ∧ Generated E (C E) t B ∧
    E.Product (C E) (C E) P' ∧ words E F ∧ E.Map d F E.omega ∧ E.InjOn d F ∧ E.Onto d F E.omega ∧
    WF E F d W ∧ complement E (C E) W I ∧
    ∃ A D' Q H, E.sub A P' ∧ Sections E (C E) B A ∧ Traces E t B A ∧
      complement E P' A D' ∧ Sections E (C E) B D' ∧ JointTrace E B A D' ∧
      coded_payoff E P' I A Q ∧ coded_payoff E P' I D' H ∧
      ¬toSquare E P' t W A ∧ ¬toSquare E P' t W D' ∧ ¬BorelSquare E P' t A ∧
      (¬determined E I A ∨ ¬determined E I D') ∧
      (Rupture sys M g A D' ∨ ∃ k, Numbering E k ∧ BadGames E F d k I A D' Q H)

theorem refine_case (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (r : Residual sys M g) : Obstructions sys M g := by
  obtain ⟨t,B,P',F,d,W,I,top,σ,o,h₁,h₂,h₃,h₄,h₅,h₆,A,D',Q,H,a,b,c,e,f,k,q,w,l,m,n,u,v⟩ := r
  exact ⟨t,B,P',F,d,W,I,top,σ,o,h₁,h₂,h₃,h₄,h₅,h₆,A,D',Q,H,a,b,c,e,f,k,q,w,l,m,n,u,
    v.imp_left (separate sys hc M g top σ)⟩

/-- The exact small run from the printed premise, with the two
remaining alternatives at their own stages and the same cardinals.
The disjunction is not an assertion of the printed conclusion. -/
theorem actual_cases (h₀ : IU16410.Consistent Premise) :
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
                Agreements E ∧ (Conclusion E ∨ Obstructions sys M g) := by
  obtain ⟨V,δ,κ,c,w,i,m,b,G,z,d,u,e,ch,h,w',i',m',P,L,T,D,φ,ψ,sys,grounds,
    X,r,size,sm,I,g₀,g,seg,iso,c',final,b₀,w₀,i₀,m₀,cap,res⟩ := run h₀
  exact ⟨V,δ,κ,c,w,i,m,b,G,z,d,u,e,ch,h,w',i',m',P,L,T,D,φ,ψ,sys,grounds,
    X,r,size,sm,I,g₀,g,seg,iso,c',final,b₀,w₀,i₀,m₀,cap,Successor.both cap,
    res.imp_right (refine_case sys ch _ g)⟩

end IU13B1.RealRun
