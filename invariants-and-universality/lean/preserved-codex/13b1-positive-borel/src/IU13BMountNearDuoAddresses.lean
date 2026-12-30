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

theorem addresses (nm : FamilyAt a₀ Nxt) :
    let z₀ := M.app a₀.enc M.empty
    let z₁ := M.app a₀.enc M.one
    Pattern.Addr M a₀.var Nxt a₀.glob (fun _ _ => δ) (fun _ => False) ∧
    Pattern.Addr M a₀.var Nxt a₀.glob (fun m _ => M.app m z₀) (fun _ => False) ∧
    Pattern.Addr M a₀.var Nxt a₀.glob (fun m _ => M.app m z₁) (fun _ => False) ∧
    ∀ m, M.mem m Nxt → M.mem (M.app m z₀) (M.app W δ) ∧ M.mem (M.app m z₁) (M.app W δ) := by
  have zw := M.laws.infinity.1.1
  have ow := M.laws.infinity.1.2 _ zw
  have localAddress (i) (iw : M.mem i M.omega) (edge : i = M.empty ∨ i = M.one) :
      Pattern.Addr M a₀.var Nxt a₀.glob (fun m _ => M.app m (M.app a₀.enc i)) (fun _ => False) := by
    obtain ⟨tw,hit⟩ := a₀.addr.enc.2 _ iw
    have ignore := a₀.addr.privateVar _ _ hit
    refine ⟨_,tw,?_,fun j _ h => (ignore j h).elim⟩
    intro m mn _ g _ x
    obtain ⟨K,d,kd,dd,rfl⟩ := (nm _).mp mn
    have mp := tab_map (different a₀) kd dd
    have ii := (M.laws.pair_spec _ _ _).mpr (edge.imp (congrArg (M.app a₀.enc)) (congrArg (M.app a₀.enc)))
    constructor
    · rintro (⟨j,h,_⟩|h|h)
      · exact (ignore j h).elim
      · exact (map_at mp h).symm
      exact (a₀.addr.privateGlobal _ _ hit ((a₀.gl _ _).mp h).1).elim
    intro eq
    subst x
    exact .inr (.inl (mp.2 _ ii).2)
  refine ⟨⟨_,a₀.addr.globalNat,?_,fun j _ h => (a₀.addr.globalVar j h).elim⟩,
    localAddress _ zw (.inl rfl),localAddress _ ow (.inr rfl),?_⟩
  · intro m mn _ g _ x
    obtain ⟨K,d,_,_,rfl⟩ := (nm _).mp mn
    constructor
    · rintro (⟨j,h,_⟩|h|h)
      · exact (a₀.addr.globalVar _ h).elim
      · rcases tab_pair.mp h with ⟨eq,_⟩|⟨eq,_⟩
        · exact (a₀.addr.privateGlobal _ _ (a₀.addr.enc.2 _ zw).2 eq.symm).elim
        exact (a₀.addr.privateGlobal _ _ (a₀.addr.enc.2 _ ow).2 eq.symm).elim
      exact ((a₀.gl _ _).mp h).2
    exact fun e => .inr (.inr ((a₀.gl _ _).mpr ⟨rfl,e⟩))
  intro m mn
  obtain ⟨K,d,kd,dd,rfl⟩ := (nm _).mp mn
  obtain ⟨_,first,second⟩ := pair_dict a₀ (a₀.pool _ kd) (a₀.pool _ dd)
  rw [first,second]
  exact ⟨kd,dd⟩

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
