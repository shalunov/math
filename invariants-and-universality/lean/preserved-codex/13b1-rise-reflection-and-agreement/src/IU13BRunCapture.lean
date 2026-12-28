import IU13BRunIssue
import IU13BTransportCoordinates
import RiseSameStage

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
theorem captured (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :
    ∀ R, Prescriptions (extension M g) R → Successor.Captured (extension M g) R := by
  intro R h
  obtain ⟨x,y,m,n,b⟩ := IU13B1.Transport.split h
  obtain ⟨a,_,_,_,_,s,_,_,_,_,d,j,_,v,card,_,_,f,rfl,t,rfl⟩ :=
    same_stage sys hc M g m n (whole V)
  obtain ⟨A⟩ := stock_exists (s.world g)
  obtain ⟨z,w⟩ := active_tower s d M g j v A
  obtain ⟨_,early,_,_,N,edge,k,later,_,_⟩ := w
  obtain ⟨Q,e⟩ := IU13B1.Transport.restore j card h f t b
  exact ⟨_,A,N,edge,_,factor_first z,_,factor_second z,k,
    (later _).trans ((early _).trans card),Q,(later _).trans ((early _).trans e)⟩

end IU13B1.RealRun
