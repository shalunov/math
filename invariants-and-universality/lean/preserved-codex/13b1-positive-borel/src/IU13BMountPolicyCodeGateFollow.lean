import IU13BMountPolicyCodeGateRoots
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
variable {νH : M.obj} (gate : Gate e νH E)

variable {σ d₁ d₂ η args : M.obj}

variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable {host : Ground M δ W Clock}
variable {enumE indexE leadE histE playE moveE labE : 𝓔.obj}
variable (ha : host.atoms = OfferedAt e A E) (hp : host.payload = e.payload) (hr : host.marks = a₀.marks)
    (ex : Expansion ι host enumE moveE indexE leadE) (tr : Track ι host moveE histE playE)
    (av : Policies.Available ι δ W enumE)
include gate ha hp hr ex tr av
theorem Gate.follow
    (wood : Woodin M δ) (ht : M.mem (triple M β) (M.succ θ)) (db : M.mem δ β)
    (wt : M.mem w e.atoms.types) (wa : M.atPair e.atoms.arity w (M.succ (M.succ k)))
    (p : Perm M (M.succ (M.succ k)) σ)
    (kw : M.mem k M.omega) (vm : M.Map V (M.succ k) Γ)
    (gm : M.Map g M.omega (M.app Tower (triple M β)))
    (hm : M.Map h M.omega (M.app Tower (M.succ β)))
    (fm : M.Map f M.omega (M.app Tower (triple M β)))
    (prev : NativeRule6Tuple M Tree V k β g) (next : NativeRule6Tuple M Tree V (M.succ k) β h)
    (shift : ∀ i, M.mem i (M.succ (M.succ k)) → M.app f i = M.app g (M.app σ i))
    (old : typeTruth M (M.app e.lang w) (M.app a₀.sats (triple M β)) f (M.app e.payload w))
    (sm : M.Map s (M.succ k) M.two) (tm : M.Map t (M.succ k) M.omega)
    (low : M.mem Tree (M.app Tower β)) (hit : Current.NodeAt M (M.succ k) s t h)
    (pr : Previous ι host histE moveE j k t' u w)
    (sp : 𝓔.sub (ι.j s) playE) (pred : GStarPred M (M.succ k) k t t')
    (vl : 𝓔.sub (ι.j V) labE) :
    Appears ι host Tower a₀.sats e.lang Tree Γ β histE labE := by
  have bt := below_top (below_le a₀.ord (below_top (below_le a₀.ord ht (at_top _ _))) (at_top _ _))
  have sat := (a₀.satMap.2 _ bt).2
  have us := (a₀.atRank _ _).mpr ⟨β,bt,db,sat,rfl⟩
  obtain ⟨mp,_,_,_,read⟩ := a₀.reg.read (M.laws.infinity.1.2 _ kw) sm tm
  obtain ⟨_,lm⟩ := a₀.lev.1
  have transitive := a₀.lev.trans a₀.ord (below_top (below_le a₀.ord bt (at_top _ _)))
  have node := (Current.node_iff vm hm next).mp hit
  have fl := (Current.fields transitive (transitive _ low _ node)).2
  have sw := M.laws.infinity.1.2 _ kw
  have kept := native_rule6_kept_values sw vm hm next low (fun _ jk => transitive _ fl _ (vm.2 _ jk).2)
  obtain ⟨ξ,xd,ready⟩ := e.threshold sw sm tm
  refine host.lower ex tr a₀.inc a₀.stages av (Codes := a₀.codes) (by rw [ha]; exact e.lm)
    (by rw [hp,ha]; exact e.pm) (by rw [ha,hp,hr]; exact e.auth) pr sm sp tm pred vm vl
    (lm.2 _ bt).2 sat hm next (by rw [hr]; exact mp) ((read _ _ us _ hm).mpr hit) ?_
  intro z zd
  obtain ⟨a,ad,za,xa⟩ := IU13B1.Dom.above_both a₀.inc zd xd
  obtain ⟨b,bd,ab,wb⟩ := IU13B1.Dom.above_both a₀.inc ad (e.dm.2 _ wt).1
  obtain ⟨d,u,bs,dd,ut,ud,ua,el,new⟩ := gate.issue wood bt db (M.laws.infinity.1.2 _ sw) hm kept bd
  have od := ord_mem a₀.inc.1.1 dd
  have ad' := od.1 _ bs _ ab
  refine ⟨d,u,dd,od.1 _ ad' _ za,?_⟩
  unfold Policies.Issued
  rw [ha,hp]
  exact ⟨ut,ud,ua,el,
    e.cross ut wt ua wa ud (e.dm.2 _ wt).2 (od.1 _ bs _ wb) ht p kw vm gm hm fm prev next shift old new,
    ready d u (od.1 _ ad' _ xa) ut ud _ ua (fun _ h => below_top h),new⟩


end NodeCode
end Policies
end Arena
end IU13B1.Neeman
