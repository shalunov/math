import IU13BMountSlotSort
import IU13BMountSlotTuple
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


structure Carries (M : ZFCModel.{0}) (Tree V ν k h : M.obj) : Prop where
  first : Shows M k h Tree
  last : Shows M k h ν
  saved : ∀ z, M.mem z V → Shows M k h z

theorem carries (kw : M.mem k M.omega) (vm : M.Map V k Γ) (gm : M.Map g M.omega U)
    (tu : NativeRule6Tuple M Tree V k νL g)
    (perm : Perm M (M.succ (M.succ (M.succ k))) σ)
    (front : ∀ i, M.mem i (M.succ (M.succ k)) → M.app args i = M.app g i)
    (order : ∀ i, M.mem i (M.succ (M.succ (M.succ k))) → M.app h i = M.app args (M.app σ i)) :
    Carries M Tree V νL (M.succ k) h := by
  have old (i z) (hi : M.mem i (M.succ (M.succ k))) (hit : M.atPair g i z) :=
    Shows.occurs perm order (below_top hi) ((front _ hi).trans (map_at gm hit))
  have low : M.mem M.empty (M.succ k) := by
    rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 kw with e|e|e
    · exact e.symm ▸ at_top M k
    · exact below_top e
    exact (M.laws.empty_spec _ e).elim
  refine ⟨old _ _ (below_top low) tu.1,old _ _ (at_top _ _) tu.2.2,?_⟩
  intro z zv
  obtain ⟨i,ik,rfl⟩ := vm.1 _ zv
  have si : M.mem (M.succ i) (M.succ k) := by
    rcases M.omega_ord.2.2 _ _ (M.laws.infinity.1.2 _ (M.omega_ord.1 _ kw _ ik)) kw with e|lt|lt
    · exact e.symm ▸ at_top M k
    · exact below_top lt
    rcases (M.mem_succ _ _).mp lt with ki|ki
    · exact (not_self M k (M.omega_ord.2.1 _ kw _ ik _ ki)).elim
    exact (not_self M i (ki ▸ ik)).elim
  exact old _ _ (below_top si) (tu.2.1 _ _ ik (vm.2 _ ik).2)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
