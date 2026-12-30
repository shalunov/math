import IU13BMountNearColumn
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


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

theorem base_law
    (delay : Current.Delay M D S Γ Tree)
    (jw : M.mem j M.omega) (vm : M.Map V j Γ)
    (gm : M.Map g M.omega (M.app Tower (triple M νL))) (tu : NativeRule6Tuple M Tree V j νL g)
    (ht : M.mem (triple M νL) (M.succ θ))
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (mark : M.atPair a₀.marks (M.ordered s t) m)
    (td : M.mem τ δ) (inc : Inaccessible M τ) (kt : M.mem (key a₀ k) (M.app W τ))
    (old : Loom.typeTruth M L (M.app a₀.sats (triple M νL)) g y)
    (high : AcrossCovers a₀ (M.succ (M.succ j)) c (Face.oneDown query))
    (col : Column M (M.app W τ) c (M.app a₀.enc M.empty) (key a₀ k) y R) :
    Law M M.empty M.omega Tower a₀.sats e.lang e.payload Tree Γ νL k s t V R e.atoms.types m := by
  intro v vr vt B bv mb
  obtain ⟨vtau,px⟩ := (col v).mp vr
  obtain ⟨W',lev⟩ := a₀.stages.restrict a₀.inc.1.1 td
  have eq := a₀.stages.agree lev a₀.inc.1.1 (below_top td) (at_top _ _)
  have pair := Rule5.rank_limit_closed_ordered lev inc.1.1 (Rule5.inaccessible_no_last_rank inc)
    (show M.mem (key a₀ k) (M.app W' τ) from eq ▸ kt) (show M.mem v (M.app W' τ) from eq ▸ vtau)
  rw [←eq] at pair
  have kd := a₀.stages.mono a₀.inc.1.1 (at_top _ _) td _ pair
  have dh := below_top (below_top a₀.high)
  have c0 := (old _).mp px
  have w := (high.2 _ ht (below_top dh) _ kd _ gm).mp c0.2
  have form := (Face.down_iff a₀ ht dh kd).mp w
  have node := (e.auth v s t).mpr ⟨m,mark,by rw [map_at e.pm bv]; exact mb⟩
  obtain ⟨X,xm,sub,hit,η,H,Sat,C,b,h,eq',rh,ss,lc,pb,hm,sl,truth⟩ :=
    backward delay jw vm gm tu (below_top (below_le a₀.ord ht (at_top _ _))) kw sm tm vt node form
  have bb := (map_at e.pm bv).symm.trans (map_at e.pm pb)
  exact ⟨X,_,_,xm,sub,rfl,rfl,hit,η,H,Sat,C,b,h,eq',rh,ss,lc,pb,hm,sl,truth,m,bb ▸ mb⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
