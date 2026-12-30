import IU13BMountSlotRoots
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


variable {J₀ J₁ I₀ I₁ Q₀ F₀ A₀ f₀ S₀ B₀ g₀ A₁ f₁ S₁ B₁ g₁ : M.obj}


open IU13B1.NativeGstar.Rule5Mount
variable {B₀₀ : Rule5Mount.Book M} {I Z₀ O append raw₀ typed : M.obj}
variable {E' : M.obj}

variable (gate : Gate e νH E) (st : Stock e E E')
include gate st

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {κ t' : M.obj}
variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable {host : Ground M δ W Clock}
variable {enumE indexE leadE histE playE moveE labE : 𝓔.obj}
variable (ha : host.atoms = OfferedAt e A E') (hp : host.payload = e.payload) (hr : host.marks = a₀.marks)
    (ex : Expansion ι host enumE moveE indexE leadE) (tr : Track ι host moveE histE playE)
    (av : Policies.Available ι δ W enumE)
include ha hp hr ex tr av

theorem paired_descent
    (wood : Woodin M δ) (live : Current.Every 𝓔 (ι.j Γ) (ι.j Tree) playE labE)
    (pr : Previous ι host histE moveE j k t u w)
    (wt : M.mem w e.atoms.types) (wa : M.atPair e.atoms.arity w (M.succ (M.succ k)))
    (vm : M.Map X k Γ) (vl : 𝓔.sub (ι.j X) labE)
    (gm : M.Map g M.omega U) (tu : NativeRule6Tuple M Tree X k α g)
    (ht : M.mem (triple M β) (M.succ θ)) (db : M.mem δ β) (low : M.mem Tree (M.app Tower β))
    (fm : M.Map f M.omega (M.app Tower (triple M β))) (p : Perm M (M.succ (M.succ k)) σ)
    (front : ∀ i, M.mem i (M.succ k) → M.app args i = M.app g i)
    (order : ∀ i, M.mem i (M.succ (M.succ k)) → M.app f i = M.app args (M.app σ i))
    (last : M.app args (M.succ k) = β)
    (old : Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats (triple M β)) f (M.app e.payload w)) :
    Appears ι host Tower a₀.sats e.lang Tree Γ β histE labE := by
  have bt := below_top (below_le a₀.ord (below_top (below_le a₀.ord ht (at_top _ _))) (at_top _ _))
  have sat := (a₀.satMap.2 _ bt).2
  have us := (a₀.atRank _ _).mpr ⟨β,bt,db,sat,rfl⟩
  have tree := a₀.lev.mono a₀.ord bt (at_top M β) _ low
  have trans := a₀.lev.trans a₀.ord bt
  obtain ⟨s,t',V,h,sm,sp,tm,pred,vm',vl',hm,next,hit,_⟩ :=
    host.current tr live pr trans tree (a₀.lev.ordinals a₀.ord bt _ (at_top M β))
  have sw := M.laws.infinity.1.2 _ pr.2.1
  have node := (Current.node_iff vm' hm next).mp hit
  have fl := (Current.fields trans (trans _ tree _ node)).2
  have inc := a₀.lev.mono a₀.ord ht (below_top (at_top M (M.succ β)))
  have sk : M.sub k (M.succ k) := fun _ x => below_top x
  obtain ⟨g',m,prev,_⟩ := native_rule6_assignment_with_padding pr.2.1 vm' sk (inc _ tree)
    (fun i ik => inc _ (trans _ fl _ (vm'.2 i (sk _ ik)).2))
    (inc _ (a₀.lev.ordinals a₀.ord bt _ (at_top M β))) (inc _ tree)
  have shift := align_shift pr.2.1 vm vm' (relabel ι live.1 vm vm' vl vl') gm m tu prev p front order last
  have small := a₀.lev.trans a₀.ord (below_top (below_le a₀.ord bt (at_top _ _)))
  have vals := (Current.fields small (small _ low _ node)).2
  have kept := native_rule6_kept_values sw vm' hm next low (fun _ jk => small _ vals _ (vm'.2 _ jk).2)
  obtain ⟨mp,_,_,_,read⟩ := a₀.reg.read sw sm tm
  obtain ⟨_,lm⟩ := a₀.lev.1
  obtain ⟨ξ,xd,ready⟩ := e.threshold sw sm tm
  refine host.lower ex tr a₀.inc a₀.stages av (Codes := a₀.codes) (by rw [ha]; exact e.lm)
    (by rw [hp,ha]; exact e.pm) (by rw [ha,hp,hr]; exact e.auth) pr sm sp tm pred vm' vl'
    (lm.2 _ bt).2 sat hm next (by rw [hr]; exact mp) ((read _ _ us _ hm).mpr hit) ?_
  intro z zd
  obtain ⟨a,ad,za,xa⟩ := IU13B1.Dom.above_both a₀.inc zd xd
  obtain ⟨b,bd,ab,wb⟩ := IU13B1.Dom.above_both a₀.inc ad (e.dm.2 _ wt).1
  obtain ⟨d,v,bs,dd,vt,vd,va,el,new⟩ := stock_issue gate st wood bt db sw hm vm' next kept bd
  have od := ord_mem a₀.inc.1.1 dd
  have ad' := od.1 _ bs _ ab
  refine ⟨d,v,dd,od.1 _ ad' _ za,?_⟩
  unfold Policies.Issued
  rw [ha,hp]
  exact ⟨vt,vd,va,el,
    e.cross vt wt va wa vd (e.dm.2 _ wt).2 (od.1 _ bs _ wb) ht p pr.2.1 vm' m hm fm prev next shift old new,
    ready d v (od.1 _ ad' _ xa) vt vd _ va (fun _ h => below_top h),new⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
