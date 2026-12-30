import IU13BMountNearDuoSheetReaderCertificateAt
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
variable {D₁ D₂ Picker selector Out Q N row : M.obj}

def SupportBank (M : ZFCModel.{0}) (δ D₁ D₂ selector : M.obj) :=
  ∃ Out, M.mem Out D₂ ∧ M.Map selector D₁ Out ∧
    ∀ i, M.mem i D₁ → (∃ packet, CertificateAt M δ i packet) → CertificateAt M δ i (M.app selector i)

theorem support_bank (ok : DefaultEmpty M) (od : M.Ordinal δ) (L A : M.obj) :
    ∃ D₁ D₂ Picker selector, Desk M δ L A D₁ D₂ Picker ∧ SupportBank M δ D₁ D₂ selector := by
  obtain ⟨D₁,D,Picker,file⟩ := desk_exists ok od L A
  obtain ⟨Out,selector,fn,use⟩ := choose_partial (P := CertificateAt M δ) D₁ (code_certificate_at ok od)
  obtain ⟨D₂,high,z⟩ := large_desk M (M.ordered D Out)
  obtain ⟨le,inside⟩ := ordered_parts high.trans z
  have inc := high.trans _ le
  obtain ⟨U,ud,p,s⟩ := file.select
  exact ⟨_,_,_,_,⟨file.low,high,inc _ file.le,file.del,file.models,file.arrows,U,inc _ ud,p,s⟩,
    Out,inside,fn,use⟩

variable {X₂ A₂ B₂ f₂ : M.obj} (fold : Counted M X₂ A₂ B₂ f₂)
variable (desk : Desk M δ L A D₁ D₂ Picker)
variable (bank : SupportBank M δ D₁ D₂ selector) (sa : M.mem selector A₂)

include fold desk bank sa in
theorem SupportBank.retrieve
    (key : UnderRank M A₂ D₁ (key₉ M X P K N g τ η Q W))
    (valid : ∃ row, CertifiedEntry M δ X P K N g τ η Q W row) :
    ∃ row, UnderRank M A₂ D₂ row ∧ CertifiedEntry M δ X P K N g τ η Q W row := by
  obtain ⟨Out,out,m,choice⟩ := bank
  obtain ⟨row,t⟩ := valid
  have u := choice _ key.2 ⟨row,CertificateAt.equal.mpr t⟩
  exact ⟨_,⟨fold.value sa key.1 m key.2,desk.high.trans _ out _ (m.2 _ key.2).1⟩,CertificateAt.equal.mp u⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


