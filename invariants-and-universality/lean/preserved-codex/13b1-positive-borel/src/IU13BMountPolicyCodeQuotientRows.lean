import IU13BMountPolicyCodeShortReflect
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

theorem TowerRead.languages (h : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) (qw : M.mem q M.omega)
    (ta : M.mem t α) : M.sub (M.app Lq t) (M.app W α) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,w,_,_,u⟩ := a₀.reference bt db h.below h.regular h.past ta qw h.padded
  rw [(h.language _ (a₀.inc.1.1.1 _ h.below _ ta)).unique w]
  exact u.2.2.1
theorem TowerRead.short_read (h : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r)
    (m : ShortIssuer M (M.app R θ) Y j W d α E F H T U P G f c)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) (qw : M.mem q M.omega)
    (dt : M.mem δ θ)
    (upper : typeTruth M (M.app Lq d) (M.app a₀.sats (M.succ β)) g y)
    (jm : M.Map J (M.app Lq d) (M.app Lq d)) (cut : Rule5.MinusCut M (M.app Lq d) J y (M.app B d)) :
    IndexedRead a₀ β a α Lq B f d y J := by
  obtain ⟨win,sub⟩ := h.window dt
  have dd := a₀.inc.1.1.1 _ h.below _ h.past
  have sm := small_endomorphism a₀.inc a₀.stages h.below h.regular sub jm
  have ym : M.mem y (M.power (M.app W α)) :=
    (M.laws.power_spec _ _).mpr (fun _ v => sub _ ((upper _).mp v).1)
  have bm : M.mem (M.app B d) (M.power (M.app W α)) :=
    (M.laws.power_spec _ _).mpr (fun _ v => sub _ ((h.row _ dd _).mp v).1)
  have ic := cut_image m.arrow (h.source.height.trans a₀.ord (at_top _ _)) m.plane.trans
    (win _ ((M.laws.power_spec _ _).mpr sub)) (win _ sm) (win _ ym) (win _ bm) cut
  refine ⟨ic,?_⟩
  intro t ta p pc
  have td := a₀.inc.1.1.1 _ h.below _ ta
  exact ((h.row t td p).trans (and_iff_right pc)).symm.trans
    (((h.source.reading t ta p).trans (and_iff_right pc)).trans
      ((m.reflect (win _ bm) (h.languages bt db qw ta _ pc)).symm.trans (ic p)))

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
