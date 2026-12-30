import IU13BMountNearDuoDict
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

theorem available (a₀ : Materials M δ W θ Tower νL Pool Par) :
    ∃ X k N, Spectrum a₀ X ∧ FamilyAt a₀ N ∧
      Pattern.Stock M a₀.PP a₀.rawStock k X a₀.F N a₀.var a₀.glob ∧
      (∃ U S, M.atPair X U S) ∧
      ∀ U S, M.atPair X U S → M.isTrans U ∧ M.mem δ U ∧ M.sub (M.app W δ) U := by
  obtain ⟨X,spec,ps⟩ := a₀.spectrum
  obtain ⟨N,nm⟩ := family a₀
  obtain ⟨k,id⟩ := identity_exists M
  refine ⟨X,k,N,spec,nm,⟨a₀.sy,id,?_,?_⟩,ps.nonempty,?_⟩
  · intro m mn
    obtain ⟨K,d,kd,dd,rfl⟩ := (nm m).mp mn
    obtain ⟨named,_⟩ := pair_dict a₀ (a₀.pool _ kd) (a₀.pool _ dd)
    refine ⟨a₀.sy,id,?_⟩
    intro U S us
    obtain ⟨tr,du,sub,frozen⟩ := ps.stage _ _ us
    refine frozen_compiler_rows a₀.sy id a₀.rawFree tr
      (tr _ (sub _ (parse_raw_rank a₀.inc a₀.stages a₀.sy))) a₀.prod named ?_ a₀.dec frozen
    intro j v h
    rcases h with h|h
    · rcases tab_pair.mp h with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact sub _ kd
      exact sub _ dd
    rw [((a₀.gl _ _).mp h).2]
    exact du
  · intro i iw
    obtain ⟨t,tw,var,g⟩ := a₀.addr.variables _ iw
    refine ⟨t,tw,var,?_,fun _ h => g ((a₀.gl _ _).mp h).1⟩
    intro m mn y my
    obtain ⟨K,d,_,_,rfl⟩ := (nm m).mp mn
    have zw := M.laws.infinity.1.1
    rcases tab_pair.mp my with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact a₀.addr.privateVar _ _ (a₀.addr.enc.2 _ zw).2 i ((var _).mpr rfl)
    exact a₀.addr.privateVar _ _ (a₀.addr.enc.2 _ (M.laws.infinity.1.2 _ zw)).2 i ((var _).mpr rfl)
  intro U S us
  obtain ⟨tr,du,sub,_⟩ := ps.stage _ _ us
  exact ⟨tr,du,sub⟩

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
