import IU13BMountPolicyCodeProducedMove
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {Worlds νH τ ξ ψ : M.obj}

variable {p₀ : Policy e Clock νH} {r₀ : GStarRound M}

variable {hist : M.obj}
def OnTheMove (M : ZFCModel.{0}) (δ κ W Clock Γ B : M.obj) :=
  ∃ Z Y D O X N, Current.Dual M δ κ Clock Γ B Z Y ∧
    Current.Delay M D X Γ Z ∧ Current.Delay M O N Γ Y ∧ Current.Advance M D ∧ Current.Stay M O ∧
    ∃ θ Tower νL νH, ∃ a : Materials M δ W θ Tower νL (M.app W δ) M.empty,
      M.mem Z (M.app Tower νL) ∧ M.mem Y (M.app Tower νL) ∧
      M.mem (M.succ (triple M νL)) νH ∧ M.mem (M.succ νH) (M.succ θ) ∧
      AgreesAt M (M.pair Z Y) Γ a.codes Tower a.sats νL νH ∧
      ∀ Sub Sub', FirstMove a Z Clock Sub νH ∨ FirstMove a Y Clock Sub' νH


theorem FirstPackets.on_move (p : FirstPackets M δ κ W Clock Γ B) (wood : Woodin M δ) :
    OnTheMove M δ κ W Clock Γ B := by
  obtain ⟨Z,Y,D,O,X,N,dual,delay,delay',adv,stay,t,r,n,m,a,z,y,gap,ht,ag,both⟩ := p
  exact ⟨Z,Y,D,O,X,N,dual,delay,delay',adv,stay,t,r,n,m,a,z,y,gap,ht,ag,fun A B =>
    (both A B).imp (fun b => b.move wood) (fun b => b.move wood)⟩

open IU13B1.Skipped IU13B.ModelBT IU13B2.Dyadic.InternalTree.Rise
theorem two_first_transports [Countable M.obj] (wd : Woodin M δ) (below : M.mem M.omegaTwo δ)
    (dk : M.mem δ κ) (mk : Large.Measurable M κ)
    (pair : M.Product (M.power M.omega) (M.power M.omega) P)
    (num : Numbering M k) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (rl : real M l) (rr : real M r)
    (first : Outcomes M F d k l r Q) (second : Outcomes M F d k r l H)
    (pos : coded_payoff M P I A Q) (neg : coded_payoff M P I D H) :
    ∃ d₀ a b P₀ T₀ pad pack f g h R S V Clock Γ,
      MicroRealCodec M d₀ a b P₀ T₀ pad pack f g h ∧
      M.Rel (M.power M.omega) (M.power M.omega) R (BinaryWadgeLead M d₀ f g h I A) ∧
      M.Rel (M.power M.omega) (M.power M.omega) S (BinaryWadgeLead M d₀ f g h I D) ∧
      levels M δ V ∧ IU13B1.NativeGstar.GStarBinaryClock M Clock ∧ Current.Alphabet M κ Γ ∧
      OnTheMove M δ κ V Clock Γ R ∧ OnTheMove M δ κ V Clock Γ S := by
  obtain ⟨d₀,a,b,P₀,T₀,pad,pack,f,g,h,R,S,V,Clock,Γ,codec,red,blue,lev,clk,abc,left,right⟩ :=
    original_first_packets wd below dk mk pair num dm di rl rr first second pos neg
  exact ⟨d₀,a,b,P₀,T₀,pad,pack,f,g,h,R,S,V,Clock,Γ,codec,red,blue,lev,clk,abc,
    left.on_move wd,right.on_move wd⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
