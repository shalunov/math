import IU13BMountPolicyCodeStart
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

theorem select_sign (f : Equipped a₁ Tree' Subtype' High' Cap')
    (wood : Woodin M δ) (dk : M.mem δ κ) (seven : RuleSeven e) (seven' : RuleSeven f)
    (low : M.mem Tree (M.app Tower νL)) (low' : M.mem Tree' (M.app Tower' νL'))
    (d : Current.Delay M D T Γ Tree) (d' : Current.Delay M D' T' Γ Tree')
    (orig : Current.Dual M δ κ Clock Γ B Tree Tree')
    {𝒢 : Set M.obj} (gen : Generic (levyOrder M δ) 𝒢) :
    Nonempty (Start e Clock) ∨ Nonempty (Start f Clock) := by
  obtain ⟨clk,abc⟩ : IU13B1.NativeGstar.GStarBinaryClock M Clock ∧ Current.Alphabet M κ Γ := by
    obtain ⟨_,_,_,_,_,gnd,_⟩ := orig
    exact ⟨gnd.1,gnd.2.1⟩
  rcases e.open_or_stable wood clk low d.start with win|⟨a,q,c,ha,hp,hr⟩
  · exact .inl win
  rcases f.open_or_stable wood clk low' d'.start with win|⟨b,r,i,ka,kp,kr⟩
  · exact .inr win
  obtain ⟨F,av,h⟩ := same_extension gen a₀.inc a₀.stages orig q r
  rcases h with l|l
  · exact (e.no_live ha hp hr wood seven c abc dk d d.start av l).elim
  exact (f.no_live ka kp kr wood seven' i abc dk d' d'.start av l).elim

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
