import IU13BMountNearDuoSheetReaderBond
import IU13BMountNearDuoSheetReaderSaving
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

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}

def PowerAt (N : ZFCModel.{0}) (Ht Ω Zero One Par Var Stamp q d PowerP Child Masks EncName namedδ δ g : N.obj) :=
  ∃ t, N.mem t Ht ∧ Bond N Ht Ω Zero One Par Var Stamp t q d PowerP Child Masks EncName namedδ δ ∧
    ∀ i, N.mem i q → ∃ x, N.mem x Ht ∧ N.atPair g i x ∧ Saving N Ht Stamp Zero One t i x

theorem powerAt_code (Ht Ω Zero One Par Var Stamp q d PowerP Child Masks EncName namedδ δ g : Nat) :
    Scope.codesIn (fun N _ r => PowerAt N (r Ht) (r Ω) (r Zero) (r One) (r Par) (r Var) (r Stamp) (r q) (r d) (r PowerP) (r Child) (r Masks) (r EncName) (r namedδ) (r δ) (r g)) := by
  exact Scope.changeCode (Scope.ciBex Ht (Scope.ciAnd (bond_code (Ht+1) (Ω+1) (Zero+1) (One+1) (Par+1) (Var+1) (Stamp+1) 0 (q+1) (d+1) (PowerP+1) (Child+1) (Masks+1) (EncName+1) (namedδ+1) (δ+1))
    (Scope.ciBall (q+1) (Scope.ciBex (Ht+2) (Scope.ciAnd (Scope.ciEntry (g+3) 1 0)
    (saving_code (Ht+3) (Stamp+3) (Zero+3) (One+3) 2 1 0)))))) (fun _ _ _ => Iff.rfl)

theorem power_at (a₀ : Materials M δ W θ Tower νL Pool Par)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (dd : M.mem d δ) (qw : M.mem q M.omega) (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (move : MovesAt a₀ β d q g) :
    PowerAt M (M.app Tower (M.succ β)) M.omega M.empty M.one Par a₀.var (M.app W M.omega)
      q d (M.power a₀.PP) (Frame.child M) (Frame.masks M) a₀.enc a₀.main δ g := by
  have tr := a₀.lev.trans a₀.ord bt
  have du := a₀.lev.ordinals a₀.ord bt δ (below_top db)
  have inc : M.sub (M.app W δ) (M.app Tower (M.succ β)) := by
    rw [←a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt (below_top db))) (at_top _ _)]
    exact a₀.lev.mono a₀.ord bt (below_top db)
  have om := inc _ (Rule5.rank_omega_mem a₀.inc a₀.stages)
  have st := inc _ ((a₀.stages.2 _ (at_top _ _) (M.app W M.omega)).mpr
    ⟨M.omega,a₀.inc.2.1,fun _ i => i⟩)
  obtain ⟨P,prod,pw,ch,ma⟩ := Rule5.derived_masks_rank a₀.inc a₀.stages
  have eq : P = a₀.PP := M.laws.ext _ _ (fun t => (prod t).trans (a₀.sy.1 t).symm)
  subst P
  obtain ⟨t,tu,keep,bound⟩ := move
  have zero := tr _ om _ M.laws.infinity.1.1
  have one := tr _ om _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  refine ⟨t,tu,⟨tr,⟨om,zero,one,inc _ a₀.parδ,inc _ a₀.varδ,st,tu,tr _ om _ qw,tr _ du _ dd,
    inc _ pw,inc _ ch,inc _ ma,inc _ a₀.encδ,tr _ om _ a₀.addr.globalNat,du⟩,bound⟩,?_⟩
  intro i iq
  have iw := M.omega_ord.1 _ qw _ iq
  obtain ⟨xu,ix⟩ := gm.2 _ iw
  exact ⟨_,xu,ix,tr,⟨st,zero,one,tu,tr _ om _ iw,xu⟩,keep _ iq⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
