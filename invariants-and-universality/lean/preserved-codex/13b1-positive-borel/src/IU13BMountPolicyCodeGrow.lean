import IU13BMountPolicyCodeExtendTable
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

theorem Materials.grow (a₀ : Materials M δ W θ Tower νL Pool Par)
    (o : M.Ordinal α) (ta : M.mem θ α) (lev : levels M α U) :
    ∃ a₁ : Materials M δ W α U νL Pool Par,
      a₁.codes = a₀.codes ∧ a₁.free = a₀.free ∧ a₁.rawStock = a₀.rawStock ∧
      a₁.enc = a₀.enc ∧ a₁.var = a₀.var ∧ a₁.glob = a₀.glob ∧
      a₁.largest = a₀.largest ∧ a₁.inside = a₀.inside ∧ a₁.inacc = a₀.inacc ∧ a₁.stretch = a₀.stretch ∧
      ∀ i, M.mem i (M.succ θ) → M.app a₁.sats i = M.app a₀.sats i := by
  have sub := taller o ta
  obtain ⟨s,bound,sm,fresh⟩ := frozen_global_bank a₀.sy a₀.prod a₀.dec lev Par a₀.var a₀.glob
  obtain ⟨p,Y,pm,old,new⟩ := extend_table sub a₀.satMap sm
  have same i (it : M.mem i (M.succ θ)) := lev.agree a₀.lev o (below_top ta) it
  have ev ν S (va : M.mem ν (M.succ α)) (edge : M.atPair p ν S) :
      FrozenGlobal M (M.app U ν) a₀.codes a₀.el a₀.er a₀.ml a₀.mr a₀.mkTag Par a₀.var a₀.glob
        a₀.fl a₀.fr a₀.bd S := by
    rw [← map_at pm edge]
    by_cases v : M.mem ν (M.succ θ)
    · rw [old ν v,same ν v]
      exact a₀.ev _ _ v (a₀.satMap.2 _ v).2
    rw [new ν va v]
    exact fresh _ _ va (sm.2 _ va).2
  have ht := sub _ a₀.anchor
  have nt := below_top (below_le a₀.ord a₀.anchor (at_top _ _))
  obtain ⟨win,req,marks,worlds,reg⟩ := all_ranks a₀.inc a₀.stages o lev ht a₀.high a₀.sy
    a₀.rawFree a₀.finite a₀.pool a₀.addr a₀.gl a₀.prod a₀.lift a₀.dec (pm.2 _ ht).2
    (fun _ _ i _ => ev _ _ i)
  have tests := a₀.tables
  rw [← same _ a₀.anchor,← same _ nt,← old _ a₀.anchor] at tests
  exact ⟨⟨a₀.PP,a₀.rawStock,a₀.F,a₀.enc,a₀.names,a₀.var,a₀.main,a₀.glob,a₀.codes,a₀.free,
    a₀.el,a₀.er,a₀.ml,a₀.mr,a₀.mkTag,a₀.fl,a₀.fr,a₀.bd,p,Y,win,req,marks,
    a₀.largest,a₀.inside,a₀.inacc,a₀.stretch,a₀.inc,a₀.stages,o,lev,ht,a₀.high,
    a₀.sy,a₀.rawFree,a₀.finite,a₀.pool,a₀.addr,a₀.gl,a₀.parδ,a₀.varδ,a₀.encδ,a₀.prod,
    a₀.lift,a₀.dec,pm,ev,worlds,reg,tests⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,old⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
