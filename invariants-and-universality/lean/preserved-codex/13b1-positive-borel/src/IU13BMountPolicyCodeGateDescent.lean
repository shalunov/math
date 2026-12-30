import IU13BMountPolicyCodeGateFollow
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
theorem Gate.advance
    (wood : Woodin M δ) (live : Current.Every 𝓔 (ι.j Γ) (ι.j Tree) playE labE)
    (pr : Previous ι host histE moveE j k t u w)
    (wt : M.mem w e.atoms.types) (wa : M.atPair e.atoms.arity w (M.succ (M.succ k)))
    (vm : M.Map X k Γ) (vl : 𝓔.sub (ι.j X) labE)
    (gm : M.Map g M.omega U) (tu : NativeRule6Tuple M Tree X k α g)

    (ht : M.mem (triple M β) (M.succ θ)) (db : M.mem δ β)
    (low : M.mem Tree (M.app Tower β))
    (fm : M.Map f M.omega (M.app Tower (triple M β)))
    (p : Perm M (M.succ (M.succ k)) σ)
    (front : ∀ i, M.mem i (M.succ k) → M.app args i = M.app g i)
    (order : ∀ i, M.mem i (M.succ (M.succ k)) → M.app f i = M.app args (M.app σ i))
    (last : M.app args (M.succ k) = β)
    (old : typeTruth M (M.app e.lang w) (M.app a₀.sats (triple M β)) f (M.app e.payload w)) :
    Appears ι host Tower a₀.sats e.lang Tree Γ β histE labE := by
  have cut := below_top (below_le a₀.ord (below_top (below_le a₀.ord ht (at_top _ _))) (at_top _ _))
  have bet := a₀.lev.ordinals a₀.ord cut _ (at_top M β)
  have up := a₀.lev.mono a₀.ord cut (at_top M β) _ low
  obtain ⟨s,t',V,h,sm,sp,tm,pred,v₁,vl₁,hm,next,hit,_⟩ :=
    host.current tr live pr (a₀.lev.trans a₀.ord cut) up bet
  have matchAt := relabel ι live.1 vm v₁ vl vl₁
  have tr₀ := a₀.lev.trans a₀.ord cut
  have fl := (Current.fields tr₀ (tr₀ _ up _ ((Current.node_iff v₁ hm next).mp hit))).2
  have inc := a₀.lev.mono a₀.ord ht (below_top (at_top M (M.succ β)))
  have sk : M.sub k (M.succ k) := fun _ x => below_top x
  obtain ⟨g',m,prev,_⟩ := native_rule6_assignment_with_padding pr.2.1 v₁ sk (inc _ up)
    (fun i ik => inc _ (tr₀ _ fl _ (v₁.2 _ (sk _ ik)).2)) (inc _ bet) (inc _ up)
  have shift := align_shift pr.2.1 vm v₁ matchAt gm m tu prev p front order last
  exact gate.follow ha hp hr ex tr av wood ht db wt wa p pr.2.1 v₁ m hm fm prev next shift old
    sm tm low hit pr sp pred vl₁

theorem Gate.drop {r : GStarRound M}
    (wood : Woodin M δ) (seven : RuleSeven e) (live : Current.Every 𝓔 (ι.j Γ) (ι.j Tree) playE labE)
    (pr : Previous ι host histE moveE j r.k r.t r.u r.w) (leg : GStarI host.atoms r)
    (vm : M.Map X r.k Γ) (vl : 𝓔.sub (ι.j X) labE)
    (gm : M.Map g M.omega U) (tu : NativeRule6Tuple M Tree X r.k α g)
    (tree : M.mem (Policies.blank M) Tree) (ad : M.mem α θ)
    (old : Projected e r.k r.w α g) (marked : e.atoms.node r.w M.empty M.empty) :
    ∃ β, M.mem β α ∧ Appears ι host Tower a₀.sats e.lang Tree Γ β histE labE := by
  rw [ha] at leg
  obtain ⟨wt,wa,_,hi,cap⟩ := leg
  obtain ⟨η,args,σ,f,smaller,dh,_,fm,p,front,order,truth⟩ := old
  have ht : M.mem η (M.succ θ) := by
    rcases (M.mem_succ _ _).mp smaller with h|h
    · exact below_top (a₀.ord.1 _ ad _ h)
    exact h.symm ▸ below_top ad
  obtain ⟨a,b⟩ := e.seven seven wt wa (M.laws.infinity.1.2 _ pr.2.1) ht dh fm truth
  obtain ⟨last,db,bound⟩ := a.mp hi
  have bw := M.laws.infinity.1.2 _ pr.2.1
  have be := Rule5.ordinal_in_actual_rank a₀.ord a₀.lev ht last (fm.2 _ bw).1
  have low := bound.sound a₀.ord a₀.lev (below_top (below_le a₀.ord ht be))
  obtain ⟨lt,eq,_,top,back⟩ := read_height tree pr.2.1 vm gm tu a₀.ord a₀.lev ad smaller fm p front order last (b.mp cap).2
  subst η
  have node := (e.current M.laws.infinity.1.1 (Calculus.empty_map M M.two)
    (Calculus.empty_map M M.omega) ht (below_top (below_top db)) fm truth).mp marked
  obtain ⟨_,eq⟩ := force_tree pr.2.1 vm gm tu fm p front order top node.2
  rw [eq] at low
  exact ⟨_,lt,gate.advance ha hp hr ex tr av wood live pr wt wa vm vl gm tu ht db low
    fm p front order back truth⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
