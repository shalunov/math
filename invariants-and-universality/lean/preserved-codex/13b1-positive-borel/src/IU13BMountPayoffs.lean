import IU13BMountSigned
import IU13BNativeBinaryPayoffClass
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.RankClock.Rule5
variable {Clock K Tree θ Tower νL Pool Par Subtype High Cap : M.obj}
open IU13B1.Skipped IU13B.ModelBT IU13B2.Dyadic.InternalTree.Rise
variable {V I k : M.obj}

def Pairing (M : ZFCModel.{0}) (δ κ I A D : M.obj) :=
  ∃ d a b P T pad pack f g h R S V Clock,
    MicroRealCodec M d a b P T pad pack f g h ∧
    M.Rel (M.power M.omega) (M.power M.omega) R (BinaryWadgeLead M d f g h I A) ∧
    M.Rel (M.power M.omega) (M.power M.omega) S (BinaryWadgeLead M d f g h I D) ∧
    levels M δ V ∧ HistoryMark.GStarBinaryClock M Clock ∧
    Signed M δ κ V Clock R ∧ Signed M δ κ V Clock S

theorem original_two_programs (wd : Woodin M δ) (below : M.mem M.omegaTwo δ)
    (dk : M.mem δ κ) (mk : Large.Measurable M κ)
    (pair : M.Product (M.power M.omega) (M.power M.omega) P)
    (num : Numbering M k) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (rl : real M l) (rr : real M r)
    (first : Outcomes M F d k l r Q) (second : Outcomes M F d k r l H)
    (pos : coded_payoff M P I A Q) (neg : coded_payoff M P I D H) :
    Pairing M δ κ I A D := by
  obtain ⟨d₀,a,b,P₀,T₀,pad,pack,f,g,h,codec⟩ := micro_real_codec M
  obtain ⟨R,red⟩ := native_binary_wadge_payoff M d₀ f g h I A
  obtain ⟨S,blue⟩ := native_binary_wadge_payoff M d₀ f g h I D
  obtain ⟨π,grid⟩ := Cross.grid_exists M
  have inj s t c (hs : M.mem s F) (ht : M.mem t F) (sc : M.atPair d s c) (tc : M.atPair d t c) :=
    di s t hs ht ((map_at dm sc).trans (map_at dm tc).symm)
  obtain ⟨p,q⟩ := native_binary_payoff_both_classes grid num dm inj rl rr first codec red pair pos
  obtain ⟨s,t⟩ := native_binary_payoff_both_classes grid num dm inj rr rl second codec blue pair neg
  obtain ⟨V,lev⟩ := levels.exists_of_ordinal wd.1.1.1
  obtain ⟨Clock,clk⟩ := alternating M
  exact ⟨d₀,a,b,P₀,T₀,pad,pack,f,g,h,R,S,V,Clock,codec,red,blue,lev,clk,
    both_signs wd below dk mk lev clk p q, both_signs wd below dk mk lev clk s t⟩

end Arena
end IU13B1.Neeman
