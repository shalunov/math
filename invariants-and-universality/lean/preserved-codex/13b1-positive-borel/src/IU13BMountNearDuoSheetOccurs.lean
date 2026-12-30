import IU13BMountNearDuoSheetCoimage
import IU13BMountNearDuoSheetCert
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
set_option maxHeartbeats 2400000
theorem Rows.occurs (cmp : Rows e₁ νH k X d x τ w g h)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (bt : M.mem (M.succ νH) (M.succ θ)) (db : M.mem δ νH)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (wr : M.mem w (M.app W ρ)) (ta : M.mem τ ρ)
    (trans : Transport a₁ νH g (M.succ k) d i α E P T c j a C₀ y C B (M.app e₁.payload x) J)
    (raised : Raised a₁ α ρ d T j f)
    (read : ReadsUntil a₁ νH (M.succ k) ρ a C₀ y (M.app e₁.payload x) J f)
    (kw : M.mem k M.omega) (vm : M.Map X k Γ)
    (full : AcrossRanks a₁ (M.succ k) p Witness.query) :
    ∃ R, M.sub R (M.app W d) ∧ M.mem w (M.app f R) ∧
      ∀ v, M.mem v R → M.mem v e₁.atoms.types ∧ Witness.RecordAt a₁ k v νH a := by
  obtain ⟨_,reg⟩ := raised.region cf dt ad
  have dd := a₁.inc.1.1.1 _ reg.small _ reg.past
  have sw := M.laws.infinity.1.2 _ kw
  have kd := fixed_key stable dd reg.strong sw
  obtain ⟨R,col,_,iffR⟩ := coimage cmp kw ta raised cf dt ad full.1 kd wr trans.lower.oldBound read
  have b := below_top (below_le a₁.ord bt (at_top _ _))
  have rc := cmp.certified kw vm bt gap reg.small reg.reg ta trans.lower.padded
  have low v (h : M.mem v R) := col.query full trans.lower.oldLanguage b db dd trans.lower.padded.1 trans.lower.oldTruth kd h
  refine ⟨R,fun _ h => (low _ h).2.1,iffR.mpr ((full.lift b db trans.lower.padded.1
    (a₁.stages.mono a₁.inc.1.1 (at_top _ _) dd _ kd) (e₁.sub _ cmp.ready)).mpr
      (rc.pack b db kw)),?_⟩
  intro v vr
  obtain ⟨vt,_,test⟩ := low _ vr
  exact ⟨vt,sound a₁ b db kw test⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
