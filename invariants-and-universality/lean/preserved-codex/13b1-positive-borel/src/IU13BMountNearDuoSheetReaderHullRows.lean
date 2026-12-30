import IU13BMountNearDuoSheetReaderHullTest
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

theorem hull_rows (ok : DefaultEmpty M) (wa : M.sub M.omega A)
    (ord : IU13B2.Dyadic.Fragment.Tuples M A)
    (ad : ∀ x y, M.mem x A → M.mem y A → M.mem (M.adjoin x y) A) :
    ∀ n, M.mem n M.omega → ∀ s, M.Map s n A → M.mem s A := by
  have code : CodeWith M (fun v => ∀ s, M.Map s (v 0) A → M.mem s A) := by playcode ok
  refine code.induct (M.env M.empty) ?_ ?_
  · intro s m
    have e : s = M.empty := M.laws.ext _ _ (fun x => by
      constructor
      · intro xs
        obtain ⟨_,i,_⟩ := m.1 _ xs
        exact (M.laws.empty_spec _ i).elim
      exact fun h => (M.laws.empty_spec _ h).elim)
    rw [e]
    exact wa _ M.laws.infinity.1.1
  intro i iw ih s m
  change M.Map s (M.succ i) A at m
  obtain ⟨r,mr,sub⟩ := IU13B.ModelBT.Wadge.restrict_map m (c := i) (fun _ b => below_top b)
  have eq : s = M.adjoin r (M.ordered i (M.app s i)) := by
    apply M.laws.ext
    intro x
    rw [M.adjoin_iff]
    constructor
    · intro xs
      obtain ⟨j,ji,rfl⟩ := m.1 _ xs
      rcases (M.mem_succ _ _).mp ji with ji|rfl
      · left
        have atj := (mr.2 _ ji).2
        rw [map_at m (show M.atPair s j (M.app r j) from sub _ atj)]
        exact atj
      exact .inr rfl
    rintro (h|rfl)
    · exact sub _ h
    exact (m.2 _ (at_top _ _)).2
  rw [eq]
  exact ad _ _ (ih _ mr) (ord _ _ (wa _ iw) (m.2 _ (at_top _ _)).1)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

