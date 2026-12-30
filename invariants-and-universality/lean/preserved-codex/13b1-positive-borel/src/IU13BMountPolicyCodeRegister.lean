import IU13BMountPolicyCodeTable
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

variable (a₀ : Parser M δ W Prod Raw F EncName Pool Names Var namedδ Global Par Codes Free
    EL ER ML MR Mk Fl Fr Bdy Window)
include a₀

omit a₀ in
def Registry (M : ZFCModel.{0}) (Raw Free z Window Codes Requests Marks : M.obj) :=
  (∀ key, M.mem key Requests ↔ Words M M.omega M.two key) ∧ M.Map Marks Requests Codes ∧
    ∀ key, M.mem key Requests →
      Record M M.omega M.empty M.two Raw Free z Window key (M.app Marks key)

theorem Parser.register :
    ∃ Requests Marks, Registry M Raw Free (M.app EncName M.empty) Window Codes Requests Marks := by
  obtain ⟨Requests,R,req,reg⟩ := graph_exists M Raw Free (M.app EncName M.empty) Window Codes
  have total : ∀ key, M.mem key Requests → ∃ p, M.mem p Codes ∧
      Record M M.omega M.empty M.two Raw Free (M.app EncName M.empty) Window key p := by
    intro key h
    obtain ⟨q,s,t,rfl,qw,sm,tm⟩ := (req _).mp h
    obtain ⟨ζ,zd,visible⟩ := Current.names_below a₀.inc a₀.lev qw sm tm
    have e := Rule5.inaccessible_no_last_rank a₀.inc _ zd
    have kd := a₀.lev.mono a₀.inc.1.1 (at_top _ _) e _ (visible _ (at_top _ _) e).2.2
    obtain ⟨p,pc,free,⟨c,cr,eq⟩,all⟩ := a₀.emit qw kd
    refine ⟨p,pc,c,_,_,q,s,t,_,cr,rfl,rfl,eq,rfl,qw,sm,tm,rfl,free,?_⟩
    exact fun _ _ us _ gm => (all _ _ us _ gm).trans evaluates.symm
  obtain ⟨marks,m,h⟩ := select reg total
  exact ⟨Requests,marks,req,m,h⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
