import IU13BMountNearDuoSheetReaderRegularCodes
import IU13BMountNearDuoSheetReaderDominatingRegular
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}


variable {π : M.obj}
open Rule5.Scope

theorem raise_step (ok : DefaultEmpty M) (od : M.Ordinal δ) (ox : M.Ordinal x)
    (prev : ∀ i, M.mem i x → ∃ y, InitialHeight M δ i y) : ∃ y, InitialHeight M δ x y := by
  obtain ⟨Y,f,m,h⟩ := choose_internal (P := InitialHeight M δ) x (first_height_code ok δ 1 0) prev
  obtain ⟨k,cf,dk,bd⟩ := containing_regular od Y
  apply least_height ok (k := k)
  refine ⟨cf,dk,f,⟨m.1,?_⟩,?_,?_⟩
  · intro i ix
    have u := m.2 _ ix
    exact ⟨bd _ u.1 (h _ ix).1.1.1.1,u.2⟩
  · exact fun i ix => ⟨(h _ ix).1.1,(h _ ix).1.2.1⟩
  exact fun i j ix jx ij => InitialHeight.strict (ord_mem ox jx) ij (h _ ix) (h _ jx)

theorem height_exists (ok : DefaultEmpty M) (od : M.Ordinal δ) (ox : M.Ordinal x) :
    ∃ k, Ceiling M δ x k := by
  have c : CodeWith M (fun s => ¬ ∃ y, InitialHeight M δ (s 0) y) :=
    (CodeWith.some (first_height_code ok δ 1 0)).neg
  obtain ⟨D,r⟩ := c.cut (M.env M.empty) (M.succ x)
  change ∀ i, M.mem i D ↔ M.mem i (M.succ x) ∧ ¬ ∃ y, InitialHeight M δ i y at r
  by_contra bad
  have xd := (r x).mpr ⟨at_top _ _,fun ⟨k,h⟩ => bad ⟨k,h.1⟩⟩
  obtain ⟨i,id,lo⟩ := M.laws.foundation _ (nonempty_set xd)
  obtain ⟨ix,miss⟩ := (r _).mp id
  apply miss
  refine raise_step ok od (ord_mem (next_ordinal ox) ix) ?_
  intro j ji
  exact Classical.byContradiction fun no => lo _ ji
    ((r _).mpr ⟨(next_ordinal ox).1 _ ix _ ji,no⟩)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


