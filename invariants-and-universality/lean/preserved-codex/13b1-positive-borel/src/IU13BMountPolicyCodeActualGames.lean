import IU13BMountPolicyCodeTwoWinners
import IU13BMountCompress
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 18000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
open IU13B1.Large IU13B1.RealRun IU13B.ModelBT.Wadge.Rank
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
open IU13B1.Reflection IU16410.ZFCModel.Columns13B1
open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Neeman.Arena.Policies.NodeCode
open IU13B1.Neeman.Arena.Policies.NodeCode.Witness.Near.Branch.Duo.Sheet.Reader
namespace IU13B1.Sparse

variable {V : ZFCModel.{0}} {P L T D : V.obj} {φ ψ : Formula} {G : Set V.obj}

theorem no_native_game_obstruction (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {δ κ : (extension M g).obj} [Countable (extension M g).obj]
    (below : (extension M g).mem (extension M g).omegaTwo δ) (wd : Woodin (extension M g) δ)
    (dk : (extension M g).mem δ κ) (mk : Large.Measurable (extension M g) κ) :
    ¬ NativeGameOutstanding sys M g δ κ := by
  intro r
  obtain ⟨t,B,P',F,d,W,I,_,_,pair,_,dm,di,_,_,_,A,D',Q,H,_,_,_,_,_,_,pos,neg,_,_,_,bad,
    k,num,_,_,l,r',rl,rr,first,second,_⟩ := r
  have answer := original_determined_games (extension_default M g) wd below dk mk
    pair num dm di rl rr first second pos neg
  exact bad.elim (fun no => no answer.1) (fun no => no answer.2)

end IU13B1.Sparse
