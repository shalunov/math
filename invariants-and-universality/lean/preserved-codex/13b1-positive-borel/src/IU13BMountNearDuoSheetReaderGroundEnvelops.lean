import IU13BMountNearDuoSheetReaderEnvelops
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
theorem ground_envelops (names : ExactNames e₁) (wood : Woodin M δ)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (qw : M.mem q M.omega) (kw : M.mem k M.omega)
    (cpl : Coupled a₁ q c (tuning a₁ q) run_test)
    (high : AcrossCovers a₁ (M.succ q) b (Face.oneDown Branch.query))
    (o : M.Ordinal μ) (v : levels M μ V) (dm : M.mem δ μ) :
    Envelops M (M.app V μ) M.empty M.omega δ Tower a₁.sats e₁.lang e₁.payload e₁.atoms.domain
      e₁.atoms.arity e₁.atoms.types (M.succ q) (M.succ (M.succ k)) k
      (M.app a₁.enc M.empty) (M.app a₁.enc M.one) (tuning a₁ q) c b (key a₁ k) := by
  intro w wt τ td u ut d _ wd wa ud ua D _ s _ t _ paid hit scene z zd dz ina A _ B _ ra rb
  have eq := map_at e₁.pm paid
  subst D
  obtain ⟨β,args,σ,g,h,db,cr,old,ind,last⟩ := scene_cross qw cpl td hit scene
  have tr := v.trans o (at_top _ _)
  have small := v.mono o (at_top _ _) dm
  rw [v.agree a₁.stages o (below_top dm) (at_top _ _)] at small
  have cut := actual_inaccessible a₁.inc a₁.stages tr small zd ina
  obtain ⟨F,lev⟩ := a₁.stages.restrict a₁.inc.1.1 zd
  have zm := o.1 _ dm _ zd
  have ea := ((wide_iff o v (at_top _ _)).mp ra).2.trans (v.agree lev o (below_top zm) (at_top _ _))
  have eb := ((wide_iff o v (at_top _ _)).mp rb).2.trans (v.agree lev o (below_top zm) (below_top dz))
  subst A B
  obtain ⟨ρ,Y,j,l,t,R,η,dη,lg,ηr,reg,zr,rd,ur,yd,jd,br,rx,uj,col⟩ :=
    higher_cut cr stable names cf dt wood db (M.laws.infinity.1.2 _ qw) kw
      ut ud ua wt wd wa old ind last high cut lev dz zd
  obtain ⟨lx,tx,diagram⟩ := encode a₁.inc a₁.stages tr small zd yd br
  have lu : M.mem (M.app W ρ) (M.app W δ) :=
    (a₁.stages.2 _ (at_top _ _) _).mpr ⟨ρ,rd,fun _ h => h⟩
  rw [a₁.stages.agree lev a₁.inc.1.1 (below_top zd) (below_top dz)] at col
  obtain ⟨H',lev'⟩ := a₁.stages.restrict a₁.inc.1.1 rd
  have same := a₁.stages.agree lev' a₁.inc.1.1 (below_top rd) (at_top _ _)
  have ins := a₁.stages.mono a₁.inc.1.1 (at_top _ _) rd
  rw [same] at ins
  have encl : Encloses M (M.app V μ) M.omega ρ (M.app W ρ) := by
    have wr := (below_rank a₁.inc a₁.stages tr small rd).2
    rw [same] at wr ⊢
    exact ⟨native_rank_inaccessible_true reg lev' (fun _ h => small _ (ins _ h)),wr,
      fun g _ mg => regular_lists reg.2.2.1 reg.2.1 lev' g mg⟩
  exact ⟨ρ,rd,_,small _ lu,Y,small _ yd,j,small _ jd,l,lx,t,tx,R,rx,_,(br.elem.1.2 _ rx).1,
    zr,ur,diagram,(br.elem.1.2 _ rx).2,uj,col,encl,fun _ _ _ _ rec₀ =>
      ⟨actual_overlap a₁.inc a₁.stages tr small br rd reg dη lg ηr (small _ yd) rec₀,
       inside_register a₁.inc a₁.stages small br rd reg rec₀⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
