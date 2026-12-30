import IU13BMountPolicyCodeComparedGames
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

def MovesAt (a₀ : Materials M δ W θ Tower νL Pool Par) (β d q g : M.obj) :=
  OriginalStretch M (M.app Tower (M.succ β)) Par a₀.var (M.app W M.omega) q d (M.power a₀.PP)
    (Rule5.Frame.child M) (Rule5.Frame.masks M) a₀.enc a₀.main δ g

theorem Materials.move_graph (a₀ : Materials M δ W θ Tower νL Pool Par)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) :
    ∃ A, Catalogue.Reads M δ (M.app Tower (M.succ β)) A
      (fun d q g => MovesAt a₀ β d q g) := by
  have tr := a₀.lev.trans a₀.ord bt
  have du := a₀.lev.ordinals a₀.ord bt δ (below_top db)
  have inc : M.sub (M.app W δ) (M.app Tower (M.succ β)) := by
    rw [← a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt (below_top db))) (at_top _ _)]
    exact a₀.lev.mono a₀.ord bt (below_top db)
  have om := inc _ (Rule5.rank_omega_mem a₀.inc a₀.stages)
  have st := inc _ ((a₀.stages.2 _ (at_top _ _) (M.app W M.omega)).mpr
    ⟨M.omega,a₀.inc.2.1,fun _ i => i⟩)
  obtain ⟨P,prod,pw,ch,ma⟩ := Rule5.derived_masks_rank a₀.inc a₀.stages
  have eq : P = a₀.PP := M.laws.ext _ _ (fun t => (prod t).trans (a₀.sy.1 t).symm)
  subst P
  exact Catalogue.stretch tr du om (inc _ a₀.parδ) (inc _ a₀.varδ) st
    (inc _ pw) (inc _ ch) (inc _ ma) (inc _ a₀.encδ) (tr _ om _ a₀.addr.globalNat)

def ExactAt (e : Equipped a₀ Tree Subtype High Cap) (β u : M.obj) :=
  ∀ d q g, M.atPair e.atoms.domain u d → M.mem q M.omega → M.atPair e.atoms.arity u (M.succ q) →
    M.Map g M.omega (M.app Tower (M.succ β)) →
      typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u) →
        MovesAt a₀ β d q g

def NamedAt (M : ZFCModel.{0}) (Ω Dom Ar U Lang Pay Sat A u : M.obj) :=
  ∀ d q m g C B, M.atPair Dom u d → M.mem q Ω → m = M.succ q → M.atPair Ar u m →
    M.Map g Ω U → M.atPair Lang u C → M.atPair Pay u B →
      (∀ p, M.mem p B ↔ M.mem p C ∧ M.atPair Sat p g) →
        ∃ z, z = M.ordered d q ∧ M.atPair A z g

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
