import IU13BMountPolicyCodeOddComparison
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

variable {Worlds νH τ ξ ψ : M.obj}

theorem Equipped.issue_odd (wood : Woodin M δ) (seven : RuleSeven e)
    (agree : AgreesAt M Worlds Γ a₀.codes Tower a₀.sats νL νH)
    (present : M.mem Tree Worlds) (gap : M.mem (M.succ (triple M νL)) νH)
    (ht : M.mem (M.succ νH) (M.succ θ))
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (vm : M.Map X k Γ) (node : M.mem (M.ordered (M.ordered s t) X) Tree)
    (ut : M.mem u e.atoms.types) (el : M.mem u e.atoms.elastic)
    (ud : M.atPair e.atoms.domain u d) (ua : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (row : Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree k X u νL) :
    ∃ x τ w g h, OddComparison e νH k X s t u d x τ w g h := by
  obtain ⟨g,gm,slot,truth⟩ := e.read_entry (e.double agree present kw vm row)
  obtain ⟨x,xt,xd,xa,eq,cut,old⟩ := e.short_type wood ut ud ua kw truth
  have gel := e.elastic_short ut el kw ua truth xt xa cut
  have lt := (ordinal_le a₀.ord ht).1 _ (below_top gap) _ (at_top _ _)
  obtain ⟨τ,w,h,dt,td,ina,wt,wd,wa,token,elastic,hm,hs,new,hi,cap,rt,cur⟩ :=
    e.odd_row wood seven (below_top (below_le a₀.ord ht lt)) a₀.high tree empty kw sm tm vm node
      (pair_domain e.dm ud).2
  exact ⟨x,τ,w,g,h,xt,xd,xa,eq,cut,gel,gm,slot,truth,old,dt,td,ina,wt,wd,wa,token,elastic,hm,hs,
    new,hi,cap,rt,cur,e.exceeds_cut xt wt xa wa xd wd dt kw vm gap ht gm slot old hm hs new⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
