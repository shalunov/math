import IU13BMountNearDuoSheetReaderKeyEntry
import IU13BMountNearDuoSheetReaderPartialPick
import IU13BMountNearDuoSheetReaderBothRanks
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

structure Desk (M : ZFCModel.{0}) (δ L A D₁ D₂ Picker : M.obj) : Prop where
  low : Local M D₁
  high : Local M D₂
  le : M.mem D₁ D₂
  del : M.mem δ D₁
  models : M.mem L D₁
  arrows : M.mem A D₁
  select : ∃ Out, M.mem Out D₂ ∧ M.Map Picker D₁ Out ∧
    ∀ i, M.mem i D₁ → (∃ row, FileEntry M δ i row) → FileEntry M δ i (M.app Picker i)

theorem desk_exists (ok : DefaultEmpty M) (od : M.Ordinal δ) (L A : M.obj) :
    ∃ D₁ D₂ Picker, Desk M δ L A D₁ D₂ Picker := by
  obtain ⟨D₁,low,h⟩ := large_desk M (M.ordered δ (M.ordered L A))
  obtain ⟨d,h'⟩ := ordered_parts low.trans h
  obtain ⟨l,a⟩ := ordered_parts low.trans h'
  obtain ⟨Out,Picker,fn,use⟩ := choose_partial (P := FileEntry M δ) D₁ (code_file ok od)
  obtain ⟨D₂,high,u⟩ := large_desk M (M.ordered D₁ Out)
  obtain ⟨le,inside⟩ := ordered_parts high.trans u
  exact ⟨_,_,_,low,high,le,d,l,a,Out,inside,fn,use⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


