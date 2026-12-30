import IU13BMountNearDuoSheetReaderOverlap
import IU13BMountNearDuoSheetReaderRecords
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
theorem agreement_entry (reg : Inaccessible M ρ) (lev : levels M ρ W)
    (tx : M.isTrans X) (sub : M.sub (M.app W ρ) X) (ir : M.mem i ρ) :
    M.mem (M.ordered i (M.app W i)) (M.app W ρ) ∧
    M.mem (M.app W i) X ∧ WideRank M X i (M.app W i) := by
  have vr := (lev.2 _ (at_top _ _) (M.app W i)).mpr ⟨i,ir,fun _ h => h⟩
  exact ⟨Rule5.rank_limit_closed_ordered lev reg.1.1 (Rule5.inaccessible_no_last_rank reg)
    (lev.ordinals reg.1.1 (at_top _ _) _ ir) vr,below_rank reg lev tx sub ir⟩

theorem actual_overlap (inc : Inaccessible M δ) (st : levels M δ W)
    (tr : M.isTrans U) (sub : M.sub (M.app W δ) U)
    (br : Derived.Bridge M z F Y j τ ρ (M.app W ρ) l t)
    (rd : M.mem ρ δ) (reg : Inaccessible M ρ)
    (db : M.mem d β) (bi : Inaccessible M β) (br₀ : M.mem β ρ)
    (yu : M.mem Y U)
    (rec₀ : RegisterAt M (M.app F z) τ H C) :
    Overlap M U δ H C j (M.app W ρ) ρ d := by
  have klein := (br.levels.2 _ (at_top _ _) (M.app F τ)).mpr ⟨τ,br.small,fun _ h => h⟩
  have suby : M.sub (M.app W ρ) Y :=
    fun _ h => br.trans _ (br.elem.1.2 _ klein).1 _ (br.region_image _ h)
  obtain ⟨H',lev⟩ := st.restrict inc.1.1 rd
  have eq := st.agree lev inc.1.1 (below_top rd) (at_top _ _)
  have subu : M.sub (M.app W ρ) U := fun _ h => sub _ (st.mono inc.1.1 (at_top _ _) rd _ h)
  rw [eq] at suby subu ⊢
  have dr := reg.1.1.1 _ br₀ _ db
  obtain ⟨pa,au,ra⟩ := agreement_entry reg lev tr subu br₀
  obtain ⟨pb,bu,rb⟩ := agreement_entry reg lev tr subu dr
  obtain ⟨_,ay,ry⟩ := agreement_entry reg lev br.trans suby br₀
  obtain ⟨_,by₀,sy⟩ := agreement_entry reg lev br.trans suby dr
  obtain ⟨tx,⟨ta,ha,ca⟩,law⟩ := rec₀
  have up := lift_register br.elem tx br.trans ta ha ca law
  obtain ⟨V,v⟩ := lev.restrict reg.1.1 br₀
  have vv := lev.mono reg.1.1 (at_top _ _) br₀
  rw [lev.agree v reg.1.1 (below_top br₀) (at_top _ _)] at vv
  have ia := native_rank_inaccessible_true bi v (show M.sub (M.app V β) Y from
    fun _ h => suby _ (vv _ h))
  have l₀ := up _ (br.jump _ br₀)
  have l₁ := up _ (br.jump _ dr)
  exact ⟨β,inc.1.1.1 _ rd _ br₀,db,br₀,_,au,_,bu,ra,rb,_,pa,_,pb,rfl,rfl,
    _,tr _ yu _ (br.elem.1.2 _ ha).1,_,tr _ yu _ (br.elem.1.2 _ ca).1,
    (br.elem.1.2 _ ha).2,(br.elem.1.2 _ ca).2,l₀.1.mpr ia,
    (l₀.2 _ ay).mpr ry,(l₁.2 _ by₀).mpr sy⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
