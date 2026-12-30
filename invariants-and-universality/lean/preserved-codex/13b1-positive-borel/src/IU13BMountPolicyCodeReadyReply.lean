import IU13BMountPolicyCodeUniformIssuers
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

def ReadyReply (e : Equipped a₀ Tree Subtype High Cap)
    (νH k X s t u d x τ w g h : M.obj) :=
  OddComparison e νH k X s t u d x τ w g h ∧
  FullStretch e w τ (M.succ (M.succ k)) ∧
  WithIssuers a₀ (M.succ (M.succ νL)) h (M.succ (M.succ k)) τ (M.app e.payload w) ∧
  ∀ z, M.mem z δ → Moved e νH k d x τ w g z

theorem OddComparison.replies (cmp : OddComparison e νH k X s t u d x τ w g h)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (wood : Woodin M δ) (seven : RuleSeven e) (gap : M.mem (M.succ (triple M νL)) νH)
    (ht : M.mem (M.succ νH) (M.succ θ)) (dh : M.mem δ νH)
    (tree : M.mem Tree (M.app Tower νL)) (kw : M.mem k M.omega)
    (vm : M.Map X k Γ) (node : M.mem (M.ordered (M.ordered s t) X) Tree)
    (moves : MovesAt a₀ νH d (M.succ k) g) (zd : M.mem z δ) :
    ∃ ξ v, M.mem z ξ ∧ M.mem τ ξ ∧ M.sub (M.app e.payload w) (M.app e.payload v) ∧
      ReadyReply e νH k X s t u d x ξ v g h := by
  obtain ⟨ξ,v,zx,tx,sub,new,full,bank⟩ := cmp.renew wood seven gap ht tree kw vm node zd
  have lt := (ordinal_le a₀.ord ht).1 _ (below_top gap) _ (at_top _ _)
  have bt := below_top (below_le a₀.ord ht lt)
  have issuers := bank.uniform cf dt new.small new.inc bt (below_top (below_top a₀.high))
    new.lowerMap (show LanguageRow a₀ (M.succ (M.succ k)) ξ (M.app e.lang v)
      from e.langs _ _ _ new.ready new.dom new.arity) new.lowerTruth
  exact ⟨ξ,v,zx,tx,sub,new,full,issuers,fun _ b => new.moved wood gap ht dh kw vm moves b⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
