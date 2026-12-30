import IU13BMountPolicyCodeLanguageBounds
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

structure Transport (a₀ : Materials M δ W θ Tower νL Pool Par)
    (β g q d i α E P T c j a C₀ x C B y J : M.obj) : Prop where
  lower : LowerImage a₀ β g q d i α E P T c j a C₀ x C B
  bound : M.sub i (M.app j d)
  top : typeTruth M C₀ (M.app a₀.sats (M.succ β)) g y
  source : M.mem y (M.power (M.app W α))
  map : M.Map J C₀ C₀
  small : M.mem J (M.power (M.app W α))
  localCut : Rule5.MinusCut M C₀ J y x
  work : ∀ p, M.mem p C₀ → Minus.Works M M.omega a₀.rawStock a₀.names
    (M.app Tower (M.succ β)) (M.app Tower β) (M.app a₀.sats (M.succ β)) (M.app a₀.sats β)
    a₀.F p (M.app J p)
  imageCut : Rule5.MinusCut M (M.app j C₀) (M.app j J) (M.app j y) (M.app j x)
  test : ∀ p, M.mem p C → (M.atPair (M.app a₀.sats β) p a ↔
    M.mem p (M.app j C₀) ∧ ∃ r, M.atPair (M.app j J) p r ∧ M.mem r (M.app j y))

theorem LowerImage.transport (h : LowerImage a₀ β g q d i α E P T c j a C₀ x C B)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) (ad : M.mem α δ)
    (ina : Inaccessible M α) (ia : M.mem i α) (qw : M.mem q M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (top : typeTruth M C₀ (M.app a₀.sats (M.succ β)) g y) :
    ∃ J, Transport a₀ β g q d i α E P T c j a C₀ x C B y J := by
  have dd := a₀.inc.1.1.1 _ ad _ h.map.table.2.1
  obtain ⟨J,jm,cut,work⟩ := h.minus bt db dd gm top
  have sub := (h.language_bounds bt db ad ina ia qw).1
  have sm := small_endomorphism a₀.inc a₀.stages ad ina sub jm
  have ym : M.mem y (M.power (M.app W α)) := (M.laws.power_spec _ _).mpr (fun _ v => sub _ ((top _).mp v).1)
  have xt := a₀.stages.trans a₀.inc.1.1 (below_top ad)
  have tx : M.isTrans (M.power (M.app W α)) :=
    fun _ hu _ hv => (M.laws.power_spec _ _).mpr (xt _ ((M.laws.power_spec _ _).mp hu _ hv))
  have ic := cut_image h.map.elementary tx h.map.transitive ((M.laws.power_spec _ _).mpr sub)
    sm ym h.oldBound cut
  refine ⟨J,h,h.jump bt db ad (a₀.inc.1.1.1 _ ad _ ia),top,ym,jm,sm,cut,work,ic,?_⟩
  intro p pc
  exact ((h.newTruth _).trans (and_iff_right pc)).symm.trans ((h.projected p pc).trans (ic p))

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
