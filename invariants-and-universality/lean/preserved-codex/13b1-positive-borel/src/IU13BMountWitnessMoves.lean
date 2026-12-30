import IU13BMountWitnessAnswer
import IU13BMountWitnessFiltered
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

open IU13B2.Dyadic.InternalTree
theorem moves
    (stage : Staged e₁ (offered M U A e₁.atoms.subtype r₁.u) α ρ d T j f μ V P' f' τ w r₁)
    (cmp : OddComparison e₁ νH r₁.k X r₁.s r₁.t r₁.u d x τ w g h)
    (link : Attached e₁) (kw : M.mem r₁.k M.omega)
    (ut : M.mem r₁.u e₁.atoms.types) (ud : M.atPair e₁.atoms.domain r₁.u d)
    (ua : M.atPair e₁.atoms.arity r₁.u (M.succ (M.succ r₁.k)))
    (full : AcrossRanks a₁ (M.succ r₁.k) p query)
    (rm : M.mem R (M.app V μ)) (hit : M.mem w (M.app f' R))
    (ok : ∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (choices : Choices e₁ A) :
    IU13B2.Dyadic.InternalTree.Loom.GStarI (shiftedAtoms e₁ f') (shiftAnswer M f' r₁ w) ∧
    IU13B2.Dyadic.InternalTree.Loom.GStarI (shiftedAtoms (e₁.selected A) f') (shiftAnswer M f' r₁ w) := by
  have real := answer stage cmp link kw ut ud ua full rm hit ok
  refine ⟨real,stage.entry.1,stage.entry.2.2.1,?_,stage.high,stage.cap⟩
  obtain ⟨_,reg⟩ := stage.held.original.region cf dt ad
  obtain ⟨_,_,_,_,_,bz,_⟩ := reg.tables e₁ cf
  have bm := stage.held.includes _ bz
  have tr := stage.held.lev.trans stage.held.cf.1.1 (at_top _ _)
  obtain ⟨_,ax,_,ux⟩ := offered_parts tr stage.keeps
  obtain ⟨l,hkey,hl⟩ := (e₁.auth _ _ _).mp cmp.root
  have ld := (reg.mark_rank (a₁ := a₁) hkey).2
  have fix := stage.held.fixed reg ld
  have dd := a₁.inc.1.1.1 _ reg.small _ reg.past
  have lm := stage.held.includes _ (reg.src.trans _ reg.rank _
    (reg.lev.mono reg.inc.1.1 (at_top _ _) dd _ ld))
  have val := stage.entry.2.2.2
  have xb := (ordered_parts stage.held.trans (stage.held.trans _
    (stage.held.arrow.1.2 _ bm).1 _ val)).2
  refine pass_filter stage.held.arrow tr stage.held.trans rm bm ax ux lm ?_ e₁.pm hit xb val
    (by rwa [fix])
  intro v vr vl
  have vt := (ok v vr).1
  have sub := linked cmp link kw ut ud ua full (ok v vr)
  exact (choices _ _ vt ut).mpr ⟨sub,(e₁.auth _ _ _).mpr ⟨_,hkey,vl⟩,valid_link link ut vt sub⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
