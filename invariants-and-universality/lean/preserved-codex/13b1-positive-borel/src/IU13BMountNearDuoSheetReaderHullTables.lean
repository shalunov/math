import IU13BMountNearDuoSheetReaderHullAtoms
import IU13BMountNearDuoSheetReaderHullColumn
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
open IU13B2.Dyadic
variable {φ ψ : M.obj → Prop} {ℓ : List Formula} {env : Nat → M.obj}

def InsideTables (M : ZFCModel.{0}) (A : M.obj) :=
  ∀ n P V, M.mem n M.omega → M.mem P A → codes M n P V →
    ∀ E, (∀ K, Closed M n P P V V K → M.atPair K E E) → M.mem E A

theorem hull_tables (M : ZFCModel.{0}) : HullLaw M (InsideTables M) := by
  apply ((hull_atoms M True).combine ((hull_atoms M False).combine
    ((hull_codes M).combine ((hull_minus M).combine
      ((hull_meet M).combine (hull_project M)))))).change
  rintro A wa ⟨eq,rel,stock,neg,conj,pr⟩ n P V nw pa v E gen
  obtain ⟨K,k⟩ := M.cartesian A A
  have entry (x y) : M.atPair K x y ↔ M.mem x A ∧ M.mem y A := by
    constructor
    · intro g
      obtain ⟨a,b,aa,ba,e⟩ := (k _).mp g
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact ⟨aa,ba⟩
    exact fun h => (k _).mpr ⟨_,_,h.1,h.2,rfl⟩
  have na := wa _ nw
  have ia : M.sub n A := fun _ i => wa _ (M.omega_ord.1 _ nw _ i)
  have va := stock _ _ _ na pa v
  refine ((entry _ _).mp (gen K ⟨?_,?_,?_,?_⟩)).1
  · intro i j hi hj x y h
    apply (entry _ _).mpr
    rcases h with ⟨u,w⟩|⟨u,w⟩
    · exact ⟨eq _ _ _ _ _ _ va (ia _ hi) (ia _ hj) v hi hj u,
        eq _ _ _ _ _ _ va (ia _ hi) (ia _ hj) v hi hj w⟩
    exact ⟨rel _ _ _ _ _ _ va (ia _ hi) (ia _ hj) v hi hj u,
      rel _ _ _ _ _ _ va (ia _ hi) (ia _ hj) v hi hj w⟩
  · intro x y h a b p q
    have z := (entry _ _).mp h
    exact (entry _ _).mpr ⟨neg _ _ _ va z.1 p,neg _ _ _ va z.2 q⟩
  · intro x y u w h g a b p q
    have z := (entry _ _).mp h
    have r := (entry _ _).mp g
    exact (entry _ _).mpr ⟨conj _ _ _ z.1 r.1 p,conj _ _ _ z.2 r.2 q⟩
  intro i hi x y h a b p q
  have z := (entry _ _).mp h
  exact (entry _ _).mpr ⟨pr _ _ _ _ na pa z.1 (ia _ hi) _ p,
    pr _ _ _ _ na pa z.2 (ia _ hi) _ q⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

