import IU13BMountCurrentMeet
import IU13BMountCurrentGround
import IU13BMountPayoffs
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
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000
open IU13B1.Skipped IU13B.ModelBT IU13B2.Dyadic.InternalTree.Rise

variable {I : M.obj}

/-- A single clock, label alphabet and real codec for the two original
Wadge payoffs. Each of the four trees is fixed in M. -/
def Four (M : ZFCModel.{0}) (δ κ I A D : M.obj) :=
  ∃ d a b P T pad pack f g h R S V Clock Γ Z Y X N,
    MicroRealCodec M d a b P T pad pack f g h ∧
    M.Rel (M.power M.omega) (M.power M.omega) R (BinaryWadgeLead M d f g h I A) ∧
    M.Rel (M.power M.omega) (M.power M.omega) S (BinaryWadgeLead M d f g h I D) ∧
    levels M δ V ∧ GStarBinaryClock M Clock ∧ Alphabet M κ Γ ∧
    Dual M δ κ Clock Γ R Z Y ∧ Dual M δ κ Clock Γ S X N

theorem four (p : Pairing M δ κ I A D) : Four M δ κ I A D := by
  obtain ⟨d,a,b,P,T,pad,pack,f,g,h,R,S,V,Clock,codec,red,blue,lev,clk,left,right⟩ := p
  obtain ⟨Γ,abc⟩ := alphabet M κ
  have c : GStarBinaryClock M Clock := clk
  obtain ⟨Z,Y,u⟩ := from_signed left c abc
  obtain ⟨X,N,v⟩ := from_signed right c abc
  exact ⟨d,a,b,P,T,pad,pack,f,g,h,R,S,V,Clock,Γ,Z,Y,X,N,codec,red,blue,lev,c,abc,u,v⟩

theorem both_payoffs (wd : Woodin M δ) (below : M.mem M.omegaTwo δ)
    (dk : M.mem δ κ) (mk : Large.Measurable M κ)
    (pair : M.Product (M.power M.omega) (M.power M.omega) P)
    (num : Numbering M k) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (rl : real M l) (rr : real M r)
    (first : Outcomes M F d k l r Q) (second : Outcomes M F d k r l H)
    (pos : coded_payoff M P I A Q) (neg : coded_payoff M P I D H) :
    Four M δ κ I A D :=
  four (original_two_programs wd below dk mk pair num dm di rl rr first second pos neg)
end Current
end Arena
end IU13B1.Neeman
