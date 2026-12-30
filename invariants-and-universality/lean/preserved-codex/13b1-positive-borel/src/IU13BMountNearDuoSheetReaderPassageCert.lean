import IU13BMountNearDuoSheetReaderPassageRanks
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
variable {r₂ r₃ : Loom.GStarRound M}
variable (way : Passage p₀ I₀ E₀ d u R Z X P f h g h₀ r₁ i)
include way

theorem Passage.cert (entry : Tabled e₁ f T (M.app (M.app f W) i) j r₃) :
    ImageCert e₁ h r₃.k r₃.w := by
  have m₀ := way.now.stage.cut
  have tx := m₀.target
  have m₁ := way.next.cut
  have tp := m₁.target
  have k := way.now.stage.kit
  have fw := way.fixes _ entry.lower
  have reg := image_mem way.step tx tp (m₀.arrow.1.2 _ m₀.types).1 entry.cert.registered
  have ar := image_entry way.step tx tp (m₀.arrow.1.2 _ m₀.arity).1 entry.cert.arity
  have hi := image_entry way.step tx tp (m₀.arrow.1.2 _ m₀.high).1 entry.cert.high
  have cp := image_entry way.step tx tp (m₀.arrow.1.2 _ m₀.cap).1 entry.cert.cap
  have qw := M.laws.infinity.1.2 _ entry.arity
  rw [←way.comp _ m₀.types,fw] at reg
  rw [←way.comp _ m₀.arity,fw,way.natural (M.laws.infinity.1.2 _ qw)] at ar
  rw [←way.comp _ m₀.high,fw,way.natural qw] at hi
  rw [←way.comp _ m₀.cap,fw,way.natural qw] at cp
  refine ⟨reg,ar,hi,cp,?_⟩
  obtain ⟨c,mark,inside⟩ := entry.cert.blank
  have mx := (m₀.arrow.1.2 _ k.stock.data.d11).1
  have mk := image_entry way.step tx tp mx mark
  rw [←way.comp _ k.stock.data.d11,image_ordered way.step tx tp (cell tx mx mark).1,
    way.natural M.laws.infinity.1.1] at mk
  have pm := image_map m₀.arrow m₀.source tx m₀.types k.stock.power m₀.pay e₁.pm
  have az := (cell tx (m₀.arrow.1.2 _ m₀.pay).1 (pm.2 _ entry.cert.registered).2).2
  have high := image_mem way.step tx tp az inside
  have eq := (composite_read m₀ m₁ way.comp way.step m₀.types k.stock.power m₀.pay
    e₁.pm entry.cert.registered).2
  rw [fw] at eq
  rw [←eq] at high
  exact ⟨_,mk,high⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
