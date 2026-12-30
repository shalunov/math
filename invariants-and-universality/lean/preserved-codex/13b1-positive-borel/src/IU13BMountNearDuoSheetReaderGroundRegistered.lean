import IU13BMountNearDuoSheetReaderRegisteredLift
import IU13BMountNearDuoSheetReaderActualOverlap
import IU13BMountNearDuoSheetReaderInsideRegister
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
theorem ground_registered_offers (names : ExactNames e₁) (wood : Woodin M δ)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (bt : M.mem (M.succ νH) (M.succ θ)) (db : M.mem δ νH)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (kw : M.mem k M.omega) (full : AcrossRanks a₁ (M.succ k) p Witness.query)
    (tbl : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g))
    (o : M.Ordinal μ) (v : levels M μ V) (dm : M.mem δ μ) :
    RegisteredOffers M (M.app V μ) M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Table Catalog Tree k
      νH (M.succ νH) νL (triple M νL) (M.succ k) (M.succ (M.succ k)) δ e₁.atoms.types e₁.atoms.domain
      e₁.atoms.arity Γ a₁.codes p (M.app a₁.enc M.empty) (key a₁ (M.succ k)) := by
  intro X _ vm x xt d _ xd xa D _ hi w wt ξ sd ds wd wa C _ a _ eq eq' lo z zd dz ina A _ B _ ra rb
  subst a
  have hx : M.app e₁.payload x = D := by
    obtain ⟨_,_,_,_,_,_,_,_,pb,_⟩ := hi
    exact map_at e₁.pm pb
  subst D
  obtain ⟨g,h,cmp⟩ := rows kw tbl xt xd xa hi ds sd wt wd wa eq lo
  have tr := v.trans o (at_top _ _)
  have small := v.mono o (at_top _ _) dm
  rw [v.agree a₁.stages o (below_top dm) (at_top _ _)] at small
  have cut := actual_inaccessible a₁.inc a₁.stages tr small zd ina
  obtain ⟨F,lev⟩ := a₁.stages.restrict a₁.inc.1.1 zd
  have zm := o.1 _ dm _ zd
  have ea := ((wide_iff o v (at_top _ _)).mp ra).2.trans (v.agree lev o (below_top zm) (at_top _ _))
  have eb := ((wide_iff o v (at_top _ _)).mp rb).2.trans (v.agree lev o (below_top zm) (below_top dz))
  subst A B
  obtain ⟨β,bd,bi,zb,_,xb,_⟩ := cover_inputs wood (pair_domain e₁.dm cmp.shortDom).2 cmp.dom zd
  obtain ⟨ρ,rd,reg,bρ,_,xr,wr⟩ := cover_inputs wood (pair_domain e₁.dm cmp.shortDom).2 cmp.dom bd
  have zr := reg.1.1.1 _ bρ _ zb
  obtain ⟨Y,j,l,t,R,yd,jd,br,rx,hit,link⟩ :=
    slice_at_height cmp names wood stable cf dt bt db gap kw vm full cut lev dz rd reg zr xr wr
  obtain ⟨lx,tx,diagram⟩ := encode a₁.inc a₁.stages tr small zd yd br
  have lu : M.mem (M.app W ρ) (M.app W δ) :=
    (a₁.stages.2 _ (at_top _ _) _).mpr ⟨ρ,rd,fun _ q => q⟩
  obtain ⟨H',lev'⟩ := a₁.stages.restrict a₁.inc.1.1 rd
  have same := a₁.stages.agree lev' a₁.inc.1.1 (below_top rd) (at_top _ _)
  have encl : Encloses M (M.app V μ) M.omega ρ (M.app W ρ) := by
    have wr' := (below_rank a₁.inc a₁.stages tr small rd).2
    have region := tr _ (small _ lu)
    rw [same] at wr' region ⊢
    exact ⟨native_rank_inaccessible_true reg lev' region,wr',
      fun g _ mg => regular_lists reg.2.2.1 reg.2.1 lev' g mg⟩
  refine ⟨ρ,rd,_,small _ lu,Y,small _ yd,j,small _ jd,l,lx,t,tx,R,rx,_,(br.elem.1.2 _ rx).1,
    zr,wr,diagram,(br.elem.1.2 _ rx).2,hit,link,encl,xr,?_⟩
  intro H _ I _ rec₀
  exact ⟨actual_overlap a₁.inc a₁.stages tr small br rd reg xb bi bρ (small _ yd) rec₀,
    inside_register a₁.inc a₁.stages small br rd reg rec₀⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

