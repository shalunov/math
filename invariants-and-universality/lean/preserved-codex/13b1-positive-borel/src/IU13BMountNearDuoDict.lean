import IU13BMountNearDuoTable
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

def dict (a₀ : Materials M δ W θ Tower νL Pool Par) (K d : M.obj) :=
  tab M (M.app a₀.enc M.empty) (M.app a₀.enc M.one) K d

theorem different (a₀ : Materials M δ W θ Tower νL Pool Par) :
    M.app a₀.enc M.empty ≠ M.app a₀.enc M.one := by
  intro same
  have zw := M.laws.infinity.1.1
  have eq := a₀.addr.inj _ _ zw (M.laws.infinity.1.2 _ zw) same
  have yes : M.mem M.empty M.one := at_top _ _
  exact M.laws.empty_spec _ (eq.symm ▸ yes : M.mem M.empty M.empty)

theorem pair_dict (a₀ : Materials M δ W θ Tower νL Pool Par)
    (kp : M.mem K Pool) (dp : M.mem d Pool) : M.mem (dict a₀ K d) a₀.names ∧
    M.app (dict a₀ K d) (M.app a₀.enc M.empty) = K ∧ M.app (dict a₀ K d) (M.app a₀.enc M.one) = d := by
  have map := tab_map (different a₀) kp dp
  have zw := M.laws.infinity.1.1
  have ow := M.laws.infinity.1.2 _ zw
  refine ⟨(a₀.finite _).mpr ⟨M.two,_,M.laws.infinity.1.2 _ ow,map,?_⟩,
    map_at map (tab_pair.mpr (.inl ⟨rfl,rfl⟩)),map_at map (tab_pair.mpr (.inr ⟨rfl,rfl⟩))⟩
  intro j p
  rcases (M.laws.pair_spec _ _ _).mp p with rfl|rfl
  · exact ⟨M.empty,below_top (at_top _ _),(a₀.addr.enc.2 _ zw).2⟩
  exact ⟨M.one,at_top _ _,(a₀.addr.enc.2 _ ow).2⟩

def FamilyAt (a₀ : Materials M δ W θ Tower νL Pool Par) (N : M.obj) :=
  ∀ m, M.mem m N ↔ ∃ K d, M.mem K (M.app W δ) ∧ M.mem d (M.app W δ) ∧ m = dict a₀ K d

theorem family (a₀ : Materials M δ W θ Tower νL Pool Par) : ∃ N, FamilyAt a₀ N := by
  obtain ⟨N,cut⟩ := M.cut a₀.names (push (M.app W δ)
    (push (M.app a₀.enc M.empty) (M.env (M.app a₀.enc M.one))))
    (fun s => ∃ K d v w, M.mem K (s 1) ∧ M.mem d (s 1) ∧ v = M.ordered (s 2) K ∧
      w = M.ordered (s 3) d ∧ s 0 = M.pair v w) (by sets16410)
  refine ⟨N,fun m => (cut _).trans ?_⟩
  constructor
  · rintro ⟨_,K,d,_,_,kd,dd,rfl,rfl,eq⟩
    exact ⟨K,d,kd,dd,eq⟩
  rintro ⟨K,d,kd,dd,rfl⟩
  exact ⟨(pair_dict a₀ (a₀.pool _ kd) (a₀.pool _ dd)).1,K,d,_,_,kd,dd,rfl,rfl,rfl⟩

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
