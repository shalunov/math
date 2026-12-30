import IU13BMountPolicyCodeDomainImage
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

theorem LowerImage.minus (h : LowerImage a₀ β g q d i α E P T c j a C₀ x C B)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) (dd : M.mem d δ)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (upper : typeTruth M C₀ (M.app a₀.sats (M.succ β)) g y) :
    ∃ J, M.Map J C₀ C₀ ∧ Rule5.MinusCut M C₀ J y x ∧
      ∀ p, M.mem p C₀ → Minus.Works M M.omega a₀.rawStock a₀.names
        (M.app Tower (M.succ β)) (M.app Tower β) (M.app a₀.sats (M.succ β)) (M.app a₀.sats β)
        a₀.F p (M.app J p) := by
  have bθ := below_top (below_le a₀.ord bt (at_top _ _))
  obtain ⟨L,_,full⟩ := Rule5.original_rank_languages a₀.stages a₀.codes
  have clip z : M.mem z C₀ ↔ M.mem z (M.app L d) ∧ Rule5FreeInPrefix M a₀.free z q := by
    rw [full _ dd]; exact h.oldLanguage _
  obtain ⟨J,jm,work⟩ := Minus.frozen_map a₀.inc a₀.stages a₀.ord a₀.lev bt db dd a₀.prod
    a₀.finite a₀.lift a₀.sy a₀.rawFree a₀.addr a₀.gl a₀.dec
    (a₀.ev _ _ bθ (a₀.satMap.2 _ bθ).2) (a₀.ev _ _ bt (a₀.satMap.2 _ bt).2) (full _ dd) clip
  obtain ⟨_,cut,rfl⟩ := Rule5.minus_eq_lower jm upper h.oldTruth (by
    intro z zc
    exact ⟨_,(jm.2 _ zc).1,(jm.2 _ zc).2,
      Minus.read_prefix a₀.lift (work z zc) gm h.padded ((clip _).mp zc).2⟩)
  exact ⟨J,jm,cut,work⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
