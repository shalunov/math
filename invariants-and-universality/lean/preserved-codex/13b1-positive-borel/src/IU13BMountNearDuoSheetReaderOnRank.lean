import IU13BMountNearDuoSheetReaderRegister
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
theorem register_on_rank (cut : Inaccessible M z) (lev : levels M z F) (tz : M.mem τ z)
    (h : levels M τ H) (c : ∀ i, M.mem i τ → (M.mem i C ↔ Inaccessible M i))
    (o : M.Ordinal μ) (v : levels M μ V) (zm : M.mem z (M.succ μ)) :
    Register M (M.app V μ) τ H C := by
  have low : M.sub (M.app F z) (M.app V μ) := by
    rw [←v.agree lev o zm (at_top _ _)]
    rcases (M.mem_succ _ _).mp zm with hz|hz
    · exact v.mono o (at_top _ _) hz
    rw [hz]
    exact fun _ a => a
  intro i it
  have iz := cut.1.1.1 _ tz _ it
  constructor
  · rw [c i it]
    refine ⟨?_,actual_inaccessible cut lev (v.trans o (at_top _ _)) low iz⟩
    intro hi
    obtain ⟨J,r⟩ := lev.restrict cut.1.1 iz
    have inc := lev.mono cut.1.1 (at_top _ _) iz
    rw [lev.agree r cut.1.1 (below_top iz) (at_top _ _)] at inc
    exact native_rank_inaccessible_true hi r (fun _ a => low _ (inc _ a))
  intro B _
  have tb : M.mem (nativeRankFour M i) μ :=
    below_le o zm (Rule5.inaccessible_succ_mem cut (Rule5.inaccessible_succ_mem cut
      (Rule5.inaccessible_succ_mem cut (Rule5.inaccessible_succ_mem cut iz))))
  have eq := v.agree h o (below_top (below_le o zm tz)) (below_top it)
  obtain ⟨_,map⟩ := h.1
  rw [wide_iff o v (at_top _ _),and_iff_right tb,eq]
  exact ⟨fun entry => (map_at map entry).symm,fun b => b.symm ▸ (map.2 _ (below_top it)).2⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
