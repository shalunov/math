import IU13BMountPolicyCodeCutSmall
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

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

variable {Signed Lq v : M.obj}

variable {i₀ α₀ K₀ R' Y' j₀ E' F' H' l₀ r' : M.obj}

variable {ρ i' a'₀ r₀ f₀ t₀ T' G' Y₀ U' j' : M.obj}

variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}
variable (reg : Regional M δ W (M.app Tower θ) P d ρ f)

variable {μ f' z₀ P' : M.obj}

variable {r₁ : GStarRound M}

namespace Cut
open Rule5 Rule5.Scope

theorem target_stock (env : Envelope a₀ α ρ d T j f U μ V P' f') (dt : M.mem δ θ) :
    LocalStock M P' := by
  have wm := env.cf.1.1.1 _ env.above _ (a₀.ord.1 _ dt _ a₀.inc.2.1)
  have src := initial_stock env.cf wm env.lev
  have part := src.toFragment.up env.arrow env.trans
  have bound := (bounds_transfer env.arrow src.trans env.trans src.nat).mp src.bounds
  refine ⟨part,?_,finite_up env.lev env.cf.1.1 env.arrow env.trans env.keeps⟩
  obtain ⟨W',j₀,E',F',H',K,l,r,T',R',G,h,_,_,_,m⟩ := env.tables
  have iss := m.source
  have p := m.plane
  obtain ⟨N,v⟩ := h.restrict iss.cut.1.1 iss.below
  have load := h.agree v iss.cut.1.1 (below_top iss.below) (at_top _ _)
  have labels : HasLists M P' ρ := by
    intro g mg
    apply m.covered
    rw [load]
    exact all_lists_below (regular_lists iss.regular.2.2.1 iss.regular.2.1 v)
      (v.ordinals iss.regular.1.1 (at_top _ _)) g mg
  obtain ⟨c,cq,id',same⟩ := p.loc.choice (fun _ _ i y => y = i) (equal M 5 4)
    _ p.crit _ p.crit _ p.crit (fun i ik => ⟨i,ik,rfl⟩)
  exact p.lists src.lists part bound labels iss.regular.2.1 cq id' same
    (p.seed_value iss.tables.normal cq id' same)

end Cut
end NodeCode
end Policies
end Arena
end IU13B1.Neeman
