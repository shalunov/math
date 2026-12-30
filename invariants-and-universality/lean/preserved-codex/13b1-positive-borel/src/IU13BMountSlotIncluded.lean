import IU13BMountSlotCover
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


theorem Carries.included (old : Carries M Tree V νL k h)
    (jw : M.mem j M.omega) (vm : M.Map V j Γ)
    (empty : M.mem (Policies.blank M) Tree) (kw : M.mem k M.omega)
    (first : M.app h M.empty = Tree) (last : M.Ordinal (M.app h (M.succ k)))
    (hm : M.Map h M.omega U)
    (slots : ∀ z, M.mem z X ↔ ∃ i, M.mem i k ∧ M.atPair h (M.succ i) z) :
    M.sub V X := by
  intro z zv
  have hit := old.saved _ zv
  obtain ⟨i,ij,rfl⟩ := vm.1 _ zv
  rcases hit.cases kw with he|⟨l,lk,he⟩|he
  · rw [first] at he
    exact (no_indexed_blank (y := M.app V i) (M.omega_ord.1 _ jw _ ij) (he ▸ empty)).elim
  · exact (slots _).mpr ⟨l,lk,he ▸ (hm.2 _ (M.laws.infinity.1.2 _ (M.omega_ord.1 _ kw _ lk))).2⟩
  rw [he] at last
  exact (pair_not_transitive _ _ last.1).elim

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
