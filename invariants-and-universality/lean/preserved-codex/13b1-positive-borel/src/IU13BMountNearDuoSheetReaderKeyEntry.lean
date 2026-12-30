import IU13BMountNearDuoSheetReaderOriginalEntry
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
variable {Q N row : M.obj}

def key₉ (M : ZFCModel.{0}) (X P K N g τ η Q W : M.obj) := (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered W Q) η) τ) g) N) K) P) X)

def FileEntry (M : ZFCModel.{0}) (δ i row : M.obj) :=
  ∃ X P K N g τ η Q W,
    i = key₉ M X P K N g τ η Q W ∧ Entry M δ X P K N g τ η Q W row

theorem code_file (ok : DefaultEmpty M) {δ : M.obj} (od : M.Ordinal δ)
    (i row : Nat) : CodeWith M (fun q => FileEntry M δ (q i) (q row)) := by
  unfold FileEntry key₉
  repeat' first
  | apply code_entry ok od
  | apply CodeWith.some
  | apply CodeWith.both
  | apply TermWith.eq
  | apply param_var
  | apply TermWith.ordered

theorem FileEntry.equal :
    FileEntry M δ (key₉ M X P K N g τ η Q W) row ↔ Entry M δ X P K N g τ η Q W row := by
  constructor
  · rintro ⟨X',P',K',N',g',τ',η',Q',W',eq,e⟩
    unfold key₉ at eq
    have inj (a b c d : M.obj) : M.ordered a b = M.ordered c d ↔ a = c ∧ b = d := by
      refine ⟨ordered_inj (M := M),?_⟩
      rintro ⟨rfl,rfl⟩
      rfl
    simp only [inj] at eq
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
    exact e
  exact fun e => ⟨_,_,_,_,_,_,_,_,_,rfl,e⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
