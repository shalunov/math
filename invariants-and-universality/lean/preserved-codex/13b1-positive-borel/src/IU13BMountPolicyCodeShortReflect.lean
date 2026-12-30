import IU13BMountPolicyCodeShortIssuer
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

variable (src : ShortIssuer M X Y j W d α E F H T U P G f c)

include src in
theorem ShortIssuer.reflect (xx : M.mem x X) (ya : M.mem y (M.app W α)) :
    M.mem y (M.app f x) ↔ M.mem y (M.app j x) := by
  have t := src.factor.member _ _ (src.covered _ ya) (src.arrow.1.2 _ xx).1
  rw [src.fixed _ ya,src.square _ xx] at t
  exact t.symm

include src in
theorem ShortIssuer.critical (inc : Inaccessible M δ) (v : levels M δ W) (ad : M.mem α δ)
    (da : M.mem d α) (inX : M.sub (M.app W δ) X)
    (fix : ∀ b, M.mem b d → M.app j b = b) (jump : M.sub α (M.app j d)) :
    (∀ b, M.mem b d → M.app f b = b) ∧ M.sub α (M.app f d) := by
  have mem i (ia : M.mem i α) := v.ordinals inc.1.1 (below_top ad) _ ia
  have sub := v.mono inc.1.1 (at_top _ _) ad
  constructor
  · intro b bd
    have ba := mem _ ((ord_mem inc.1.1 ad).1 _ da _ bd)
    have bx := inX _ (sub _ ba)
    exact src.factor.inj _ _ (src.arrow.1.2 _ bx).1 (src.covered _ ba)
      ((src.square _ bx).trans ((fix _ bd).trans (src.fixed _ ba).symm))
  intro i ia
  exact (src.reflect (inX _ (sub _ (mem _ da))) (mem _ ia)).mpr (jump _ ia)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
