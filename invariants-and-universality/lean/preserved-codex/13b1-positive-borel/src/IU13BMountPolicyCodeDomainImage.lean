import IU13BMountPolicyCodeOmitImage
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

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

theorem LowerImage.jump (h : LowerImage a₀ β g q d i α E P T c j a C₀ x C B)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (ad : M.mem α δ) (id : M.mem i δ) : M.sub i (M.app j d) := by
  have da := h.map.table.2.1
  have dd := a₀.inc.1.1.1 _ ad _ da
  have xt := a₀.stages.trans a₀.inc.1.1 (below_top ad)
  have tx : M.isTrans (M.power (M.app W α)) :=
    fun _ hu _ hv => (M.laws.power_spec _ _).mpr (xt _ ((M.laws.power_spec _ _).mp hu _ hv))
  have dx := (M.laws.power_spec _ _).mpr (xt _ (a₀.stages.ordinals a₀.inc.1.1 (below_top ad) _ da))
  have old : OmitDomain M d x := by
    intro c m cm l b lb db'
    obtain ⟨c',m',eq,ok⟩ := ((h.oldLanguage _).mp ((h.oldTruth _).mp cm).1).1.2
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    rcases ok _ _ lb with bd|rfl
    · exact Rule5.ordinal_outside_own_rank a₀.inc.1.1 a₀.stages (below_top dd)
        (a₀.stages.trans a₀.inc.1.1 (below_top dd) _ bd _ db')
    exact not_self M _ db'
  have upper := omit_image h.map.elementary tx h.map.transitive dx h.oldBound old
  obtain ⟨r,n,l,rc,rb,nl⟩ := a₀.named_true bt db id h.padded.1 h.newLanguage h.newTruth
  have ne := upper _ _ ((h.projected _ rc).mp rb) _ _ nl
  have ord := h.map.elementary.map_ordinal h.map.transitive dx (ord_mem a₀.inc.1.1 dd)
  exact (ord_compare ord (ord_mem a₀.inc.1.1 id)).resolve_right ne

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
