import IU13BMountNearDuoSheetReaderConjoined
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
theorem crossing_column
    (cr : Crossing e₁ w u p (M.succ (M.succ k)) (triple M β) (M.succ β) args σ g h)
    (stable : Stable a₁) (names : ExactNames e₁) (cf : M.Cofinality θ θ)
    (dt : M.mem δ θ) (ad : M.mem α δ) (ai : Inaccessible M α) (ia : M.mem i α)
    (db : M.mem δ β) (pw : M.mem p M.omega) (kw : M.mem k M.omega)
    (ut : M.mem u e₁.atoms.types) (ud : M.atPair e₁.atoms.domain u d)
    (ua : M.atPair e₁.atoms.arity u (M.succ (M.succ k)))
    (ind : Indexed M k h) (last : M.app h (M.succ k) = β)
    (dr : M.mem d ρ) (ur : M.mem u (M.app W ρ))
    (moved : Transport a₁ (M.succ (M.succ β)) g p τ i α E P T c j a (M.app e₁.lang w)
      y C B (M.app e₁.payload w) J)
    (raised : Raised a₁ α ρ τ T j f)
    (localRead : ReadsUntil a₁ (M.succ (M.succ β)) p ρ a (M.app e₁.lang w)
      y (M.app e₁.payload w) J f)
    (high : AcrossCovers a₁ p r (Face.oneDown Branch.query)) :
    ∃ R, M.sub R (M.app W τ) ∧ M.mem u (M.app f R) ∧
      Column M (M.app W τ) r (M.app a₁.enc M.empty) (key a₁ k) (M.app e₁.payload w) R := by
  obtain ⟨Y,reg⟩ := raised.region cf dt ad
  obtain ⟨μ,V,P',f',env⟩ := raised.enclose cf dt ad M.empty
  have dh := below_top (below_top db)
  have test := env.read moved cr.oldLevel dh ad ai ia pw dt localRead
  have td := reg.inc.1.1.1 _ reg.small _ reg.past
  have kt := fixed_key stable td reg.strong kw
  have cap := below_top (below_le a₁.ord cr.oldLevel (at_top _ _))
  obtain ⟨l,low⟩ := Branch.compile a₁ pw
  obtain ⟨R,col⟩ := make_column M (M.app W τ) l (M.app a₁.enc M.empty) (key a₁ k) y
  have pad := moved.lower.padded
  have up := old_column low high td reg.strong kt cr.oldLevel dh cr.fm pad
    moved.lower.oldLanguage moved.lower.oldTruth cr.oldTruth col
  obtain ⟨_,entry⟩ := image_column env reg ad low.1 kt ur moved.lower.oldBound test col
  have kd := Rule5.rank_limit_closed_ordered a₁.stages a₁.inc.1.1 (Rule5.inaccessible_no_last_rank a₁.inc)
    (key_small a₁ kw) (e₁.sub _ ut)
  have val := Branch.forward cr ut ud ua db kw ind last reg.small reg.reg dr pad
  have shape := names _ _ _ ut ud ua
  rw [←shape] at val
  have hit := entry.mpr ((low.2 _ cap dh _ kd _ pad.1).mpr val)
  have sub : M.sub R (M.app W τ) := fun v vr => ((up v).mp vr).1
  have rx := reg.inside a₁ (A := R) (fun _ vr => reg.lev.mono reg.inc.1.1 (at_top _ _) td _ (sub _ vr))
  rw [←env.eq _ rx] at hit
  exact ⟨R,sub,hit,up⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
