import IU13BNativeReflectedFinish
import IU13BNativeBinaryWadgeTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
open IU13B1.Large IU13B1.RealRun IU13B.ModelBT.Wadge.Rank
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
open IU13B1.Reflection IU16410.ZFCModel.Columns13B1
open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open InternalTree.SyntaxAll IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.Sparse

variable {V : ZFCModel.{0}} {P L T D : V.obj} {φ ψ : Formula} {G : Set V.obj}

def NativeBinaryObstruction (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (δ κ : (extension M g).obj) :=
  let E := extension M g
  ∃ t B P' F d W I, (∀ U, E.mem U t ↔ CantorOpen E U) ∧ Generated E (C E) t B ∧
    E.Product (C E) (C E) P' ∧ words E F ∧ E.Map d F E.omega ∧ E.InjOn d F ∧ E.Onto d F E.omega ∧
    WF E F d W ∧ complement E (C E) W I ∧
    ∃ A D' Q H, E.sub A P' ∧ Sections E (C E) B A ∧ Traces E t B A ∧
      complement E P' A D' ∧ Sections E (C E) B D' ∧ JointTrace E B A D' ∧
      coded_payoff E P' I A Q ∧ coded_payoff E P' I D' H ∧
      ¬toSquare E P' t W A ∧ ¬toSquare E P' t W D' ∧ ¬BorelSquare E P' t A ∧
      (¬determined E I A ∨ ¬determined E I D') ∧
      (∃ k, Numbering E k ∧ Games E δ κ F d k I A D' Q H) ∧
      ∃ d₀ a b P₀ T₀ pad pack f g h R S,
        MicroRealCodec E d₀ a b P₀ T₀ pad pack f g h ∧
        E.Rel (C E) (C E) R (BinaryWadgeLead E d₀ f g h I A) ∧
        E.Rel (C E) (C E) S (BinaryWadgeLead E d₀ f g h I D') ∧
        (¬won E R ∨ ¬won E S)


/-- Both binary payoffs use the identical internal clock and decode
the exact two original game predicates on the same actual final model. -/
theorem only_native_binary_games (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {δ κ : (extension M g).obj} (r : NativeGameOutstanding sys M g δ κ) :
    NativeBinaryObstruction sys M g δ κ := by
  obtain ⟨t,B,P',F,d,W,I,top,σ,x,h₁,h₂,h₃,h₄,h₅,h₆,A,D',Q,H,a,b,c,e,f,k,q,w',l,m,n,y,z⟩ := r
  let E := extension M g
  obtain ⟨d₀,a₀,b₀,P₀,T₀,pad,pack,f₀,g₀,h₀,codec⟩ := micro_real_codec E
  obtain ⟨R,red⟩ := native_binary_wadge_payoff E d₀ f₀ g₀ h₀ I A
  obtain ⟨S,blue⟩ := native_binary_wadge_payoff E d₀ f₀ g₀ h₀ I D'
  exact ⟨t,B,P',F,d,W,I,top,σ,x,h₁,h₂,h₃,h₄,h₅,h₆,A,D',Q,H,a,b,c,e,f,k,q,w',l,m,n,y,z,
    d₀,a₀,b₀,P₀,T₀,pad,pack,f₀,g₀,h₀,R,S,codec,red,blue,
    y.imp (fun failure won => failure (native_binary_winner codec red won))
      (fun failure won => failure (native_binary_winner codec blue won))⟩

/-- The original printed premise gives the original final-model
conclusion, or an actual unresolved ordinary binary game in that
exact model. No strategy existence is assumed in this reduction. -/
theorem actual_binary_obstruction (h₀ : IU16410.Consistent Premise) :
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
                (Conclusion E ∨ NativeBinaryObstruction sys M g (e.j (ck z δ)) (e.j (ck z κ))) := by
  obtain ⟨V,δ,κ,c,w,i,m,b,G,z,d,u,e,ch,h,w',i',m',P,L,T,D,φ,ψ,sys,grounds,
    X,r,size,sm,I,g₀,g,seg,iso,c',final,b₀,w₀,i₀,m₀,cap,both,abundant,roster,res⟩ := actual_after_reflection h₀
  exact ⟨V,δ,κ,c,w,i,m,b,G,z,d,u,e,ch,h,w',i',m',P,L,T,D,φ,ψ,sys,grounds,
    X,r,size,sm,I,g₀,g,seg,iso,c',final,b₀,w₀,i₀,m₀,cap,both,abundant,roster,
    res.imp_right (only_native_binary_games sys _ g)⟩

end IU13B1.Sparse
