import IU13BRunDefect

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


open Rank

def Residual (sys : System V P L T D φ ψ)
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
      (Defect sys M g A D' B ∨ ∃ k, Numbering E k ∧ BadGames E F d k I A D' Q H)

theorem diagnose [Countable V.obj] (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :
    Conclusion (extension M g) ∨ Residual sys M g := by
  apply or_iff_not_imp_left.mpr
  intro bad
  let E := extension M g
  obtain ⟨L₀,l⟩ := Line.Cuts.line E
  obtain ⟨t,B,top,s⟩ := cantor_events E
  obtain ⟨P',prod⟩ := E.cartesian (C E) (C E)
  obtain ⟨F,d,W,I,w,m,i,o,y,c,_⟩ := square_games prod top
  have a := Successor.cover top (captured sys hc M g)
  obtain ⟨A,D',Q,H,sub,sec,tr,neg,q,h,j,k,z,u⟩ :=
    joint_obstruction w m i y c top s prod a.piece l bad
  have t' := joint_trace top s prod neg tr
  refine ⟨t,B,P',F,d,W,I,top,s,prod,w,m,i,o,y,c,A,D',Q,H,sub,sec,tr,neg,
    Short.sections_neg s prod sec neg,t',q,h,j,k,z,u,?_⟩
  apply or_iff_not_imp_right.mpr
  intro no
  exact bad_row sys hc M g top s prod sec neg t' fun _ _ _ _ e f b p n =>
    (row_or_game w m y c prod sub neg q h u e f b p n).resolve_right (fun r => no ⟨_,n,r⟩)

end IU13B1.RealRun
