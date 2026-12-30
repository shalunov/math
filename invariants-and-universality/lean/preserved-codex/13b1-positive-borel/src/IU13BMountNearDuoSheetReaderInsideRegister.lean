import IU13BMountNearDuoSheetReaderEncloses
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
theorem inside_register (inc : Inaccessible M δ) (st : levels M δ W)
    (sub : M.sub (M.app W δ) U)
    (br : Derived.Bridge M z F Y j τ ρ (M.app W ρ) l t)
    (rd : M.mem ρ δ) (reg : Inaccessible M ρ)
    (rec₀ : RegisterAt M (M.app F z) τ H C) :
    RegistersInside M U ρ j C := by
  have klein := (br.levels.2 _ (at_top _ _) (M.app F τ)).mpr ⟨τ,br.small,fun _ h => h⟩
  have suby : M.sub (M.app W ρ) Y :=
    fun _ h => br.trans _ (br.elem.1.2 _ klein).1 _ (br.region_image _ h)
  obtain ⟨H',lev⟩ := st.restrict inc.1.1 rd
  have eq := st.agree lev inc.1.1 (below_top rd) (at_top _ _)
  have subu : M.sub (M.app W ρ) U := fun _ h => sub _ (st.mono inc.1.1 (at_top _ _) rd _ h)
  rw [eq] at suby subu
  obtain ⟨tx,⟨ta,ha,ca⟩,law⟩ := rec₀
  have up := lift_register br.elem tx br.trans ta ha ca law
  intro S _ js β br₀ hit
  rw [←map_at br.elem.1 js] at hit
  have ia := (up _ (br.jump _ br₀)).1.mp hit
  have bi := actual_inaccessible reg lev br.trans suby br₀ ia
  obtain ⟨V,v⟩ := lev.restrict reg.1.1 br₀
  have vv := lev.mono reg.1.1 (at_top _ _) br₀
  rw [lev.agree v reg.1.1 (below_top br₀) (at_top _ _)] at vv
  exact native_rank_inaccessible_true bi v fun _ h => subu _ (vv _ h)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
