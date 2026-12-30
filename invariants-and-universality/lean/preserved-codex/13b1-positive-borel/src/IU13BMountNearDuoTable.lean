import IU13BMountNearStage
import IU13BMountPolicyCodeAlternating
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

def tab (M : ZFCModel.{0}) (z₀ z₁ K d : M.obj) :=
  M.pair (M.ordered z₀ K) (M.ordered z₁ d)

theorem tab_pair : M.atPair (tab M z₀ z₁ K d) j x ↔
    (j = z₀ ∧ x = K) ∨ (j = z₁ ∧ x = d) := by
  unfold tab at *
  constructor
  · intro hj
    exact ((M.laws.pair_spec _ _ _).mp hj).imp
      (fun h => ordered_inj (M := M) h) (fun h => ordered_inj (M := M) h)
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  exact (M.laws.pair_spec _ _ _).mpr (.inr rfl)

theorem tab_map (ne : z₀ ≠ z₁) (km : M.mem K U) (dm : M.mem d U) :
    M.Map (tab M z₀ z₁ K d) (M.pair z₀ z₁) U := by
  have rel : M.Rel (M.pair z₀ z₁) U (tab M z₀ z₁ K d) (M.atPair (tab M z₀ z₁ K d)) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro p hp
    rcases (M.laws.pair_spec _ _ _).mp hp with rfl|rfl
    · exact ⟨_,_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),km,rfl⟩
    exact ⟨_,_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),dm,rfl⟩
  apply (rel.map ?_).1
  ·
    intro i hi
    rcases (M.laws.pair_spec _ _ _).mp hi with rfl|rfl
    · refine ⟨K,km,tab_pair.mpr (.inl ⟨rfl,rfl⟩),?_⟩
      intro v _ h
      exact ((tab_pair.mp h).resolve_right (fun t => ne t.1)).2
    refine ⟨d,dm,tab_pair.mpr (.inr ⟨rfl,rfl⟩),?_⟩
    intro v _ h
    exact ((tab_pair.mp h).resolve_left (fun t => ne t.1.symm)).2


end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
