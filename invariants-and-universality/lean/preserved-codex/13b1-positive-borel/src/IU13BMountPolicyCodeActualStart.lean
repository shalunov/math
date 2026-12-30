import IU13BMountPolicyCodeTwoSides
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

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {η bank : M.obj}

variable {Tree' Subtype' High' Cap' θ' Tower' νL' Pool' Par' D' T' : M.obj}
variable {a₁ : Materials M δ W θ' Tower' νL' Pool' Par'}

/-- Produce syntax, satisfaction and room for both trees in a common rank.
The bound used here only guarantees room. No indiscernibility follows. -/
theorem common_stock (inc : Inaccessible M δ) (lev : levels M δ W) (Z Y : M.obj) :
    ∃ θ Tower νL, ∃ _a : Materials M δ W θ Tower νL (M.app W δ) M.empty,
      M.mem Z (M.app Tower νL) ∧ M.mem Y (M.app Tower νL) := by
  obtain ⟨ν,θ,R,o,h,b,dv,cap⟩ := Arena.above inc.1.1 (M.pair Z Y)
  have small := h.trans o (below_top (below_le o b (at_top _ _))) _ cap
  have z := lev.ordinals inc.1.1 (at_top _ _) _ (inc.1.1.1 _ inc.2.1 _ M.laws.infinity.1.1)
  obtain ⟨m⟩ := materials inc lev o h b dv (show M.sub (M.app W δ) (M.app W δ) from fun _ i => i) z
  exact ⟨θ,R,ν,m,small _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    small _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

def GroundPair (M : ZFCModel.{0}) (δ κ W Clock Γ B : M.obj) :=
  ∃ Z Y D O X N, Current.Dual M δ κ Clock Γ B Z Y ∧
    Current.Delay M D X Γ Z ∧ Current.Delay M O N Γ Y ∧ Current.Advance M D ∧ Current.Stay M O ∧
    ∃ θ Tower νL, ∃ a : Materials M δ W θ Tower νL (M.app W δ) M.empty,
      M.mem Z (M.app Tower νL) ∧ M.mem Y (M.app Tower νL) ∧
      ∀ Sub Sub', HasOpening a Z Clock Sub ∨ HasOpening a Y Clock Sub'

theorem ground_pair [Countable M.obj] (wd : Woodin M δ) (dk : M.mem δ κ) (lev : levels M δ W)
    (src : Signed M δ κ W Clock B)
    (clk : IU13B1.NativeGstar.GStarBinaryClock M Clock) (abc : Current.Alphabet M κ Γ) :
    GroundPair M δ κ W Clock Γ B := by
  obtain ⟨Z,Y,D,O,X,N,dual,delay,delay',adv,stay⟩ := retained src clk abc
  obtain ⟨t,r,n,a,z,y⟩ := common_stock wd.1 lev Z Y
  exact ⟨Z,Y,D,O,X,N,dual,delay,delay',adv,stay,t,r,n,a,z,y,
    openings a a wd dk z y delay delay' dual⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
