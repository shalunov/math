import IU13BMountNearDuoSheetReaderDesk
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
variable {D₁ D₂ Picker Out Q N row : M.obj}
variable {X₂ A₂ B₂ f₂ : M.obj} (fold : Counted M X₂ A₂ B₂ f₂)
variable (desk : Desk M δ L A D₁ D₂ Picker) (keep : M.mem Picker A₂)

include fold desk keep in
theorem Desk.pick
    (x : UnderRank M A₂ D₁ X) (p : UnderRank M A₂ D₁ P) (c : UnderRank M A₂ D₁ K)
    (n : UnderRank M A₂ D₁ N) (j : UnderRank M A₂ D₁ g)
    (a : UnderRank M A₂ D₁ τ) (b : UnderRank M A₂ D₁ η) (q : UnderRank M A₂ D₁ Q)
    (w : UnderRank M A₂ D₁ W) (valid : ∃ row, Entry M δ X P K N g τ η Q W row) :
    ∃ row, UnderRank M A₂ D₂ row ∧ Entry M δ X P K N g τ η Q W row := by
  have join {x y} := Counted.join_rank (x := x) (y := y) fold desk.low
  have h : UnderRank M A₂ D₁ (key₉ M X P K N g τ η Q W) :=
    join (join (join (join (join (join (join (join w q) b) a) j) n) c) p) x
  obtain ⟨Out,out,m,choice⟩ := desk.select
  obtain ⟨row,t⟩ := valid
  have u := choice _ h.2 ⟨row,FileEntry.equal.mpr t⟩
  exact ⟨_,⟨fold.value keep h.1 m h.2,desk.high.trans _ out _ (m.2 _ h.2).1⟩,FileEntry.equal.mp u⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


