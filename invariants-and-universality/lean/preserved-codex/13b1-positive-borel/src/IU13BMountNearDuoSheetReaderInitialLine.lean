import IU13BMountNearDuoSheetReaderLineJoin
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (tree : Grove M L O J)
include tree
theorem Grove.immediate (jw : M.mem j M.omega) (nz : j ≠ M.empty) :
    Line M L O J (M.app O j) j (M.app J j) := by
  have pj := tree.parent j jw nz
  have pw := M.omega_ord.1 _ jw _ pj
  obtain ⟨f,id⟩ := ident M (M.app L (M.app O j))
  have ne : j ≠ M.app O j := by
    intro e
    rw [←e] at pj
    exact not_self M _ pj
  refine (Line.self L O J pw id).extend jw ne nz (tree.edge j jw).1 ?_
  intro x xx
  rw [id.2 _ xx]

theorem Grove.from_root : ∀ j, M.mem j M.omega → ∃ f, Line M L O J M.empty j f := by
  have test : CodeWith M (fun q => ∃ i f, i = M.empty ∧ Line M L O J i (q 0) f) := by
    iterate 2 apply CodeWith.some
    apply CodeWith.both ((param_var M 1).eq (param_fixed M M.empty))
    exact code_line tree.ok L O J 1 2 0
  have code : CodeWith M (fun q => ∃ f, Line M L O J M.empty (q 0) f) := by
    apply test.congr
    exact fun _ => ⟨fun ⟨_,f,rfl,h⟩ => ⟨f,h⟩,fun ⟨f,h⟩ => ⟨_,f,rfl,h⟩⟩
  refine strong_dates (P := fun j => ∃ f, Line M L O J M.empty j f) code ?_
  intro j jw ih
  by_cases nz : j = M.empty
  · subst j
    obtain ⟨f,id⟩ := ident M (M.app L M.empty)
    exact ⟨f,Line.self L O J jw id⟩
  obtain ⟨_,line⟩ := ih _ (tree.parent j jw nz)
  obtain ⟨f,l,_⟩ := tree.closes j jw _ _ _ _ line (tree.immediate jw nz)
  exact ⟨f,l⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
