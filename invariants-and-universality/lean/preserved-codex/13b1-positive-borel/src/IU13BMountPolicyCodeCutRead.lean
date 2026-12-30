import IU13BMountPolicyCodeCutSmall
import IU13BMountPolicyCodeCutFamily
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
theorem LocalStock.read (h : LocalStock M U) (xu : M.mem X U) (yu : M.mem Y U)
    (ea : ElementaryAt M U M.omega X Y j) : Elementary M X Y j := by
  obtain ⟨jm,inj,all⟩ := ea
  refine ⟨jm,?_,?_⟩
  · intro x y xx yy eq
    exact inj _ xx _ yy _ (jm.2 _ xx).1 (jm.2 _ xx).2 (by rw [eq]; exact (jm.2 _ yy).2)
  intro n nw S R sx ry D E least s t ss rt point
  obtain ⟨S',su,R',ru,P,pu,Q,qu,H,_,sc,rc,sp,rp,c,read⟩ := all _ nw
  have seq := h.support xu nw su sc sx
  have req := h.support yu nw ru rc ry
  subst S' R'
  have tr := h.stock.trans
  obtain ⟨F,cl,sub⟩ := close_family sx ry (tr _ xu) (tr _ yu) (tr _ h.stock.nat _ nw)
    (PS := P) (PR := Q) ⟨h.cut,tr,su,pu,sp⟩ ⟨h.cut,tr,ru,qu,rp⟩ c
  obtain ⟨dp,eq,hit⟩ := sub _ _ (least _ cl)
  refine read _ dp _ eq _ ss _ rt hit ?_
  have s₀ := (sx _).mp ss
  have t₀ := (ry _).mp rt
  intro i hi
  exact ⟨_,(s₀.2 _ hi).1,_,(t₀.2 _ hi).1,(s₀.2 _ hi).2,(t₀.2 _ hi).2,
    by rw [point _ hi]; exact (jm.2 _ (s₀.2 _ hi).1).2⟩
end Cut
end NodeCode
end Policies
end Arena
end IU13B1.Neeman
