import IU13BMountNearDuoSheetReaderAcceptedCut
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

open IU16410.ZFCModel.Bank13B2
open IU13B1.NativeGstar.Rule5Mount

def NumberedBelow (N : ZFCModel.{0}) (U d B : N.obj) :=
  ∀ x, N.mem x B → ∃ a, N.mem a d ∧ ∃ F, N.mem F U ∧ N.Map F a x ∧
    ∀ y, N.mem y x → ∃ j, N.mem j a ∧ N.atPair F j y

theorem numbered_code (d B : Nat) :
    Scope.codesIn (fun N U r => NumberedBelow N U (r d) (r B)) :=
  Scope.changeCode (Scope.ciBall B (Scope.ciBex (d+1) (Scope.ciSome
    (Scope.ciAnd (Scope.ciMap 0 1 2) (Scope.ciBall 2 (Scope.ciBex 2
      (Scope.ciEntry 2 0 1))))))) (fun _ _ _ => Iff.rfl)

theorem numbered_at (inc : Inaccessible M d) (lev : levels M d W)
    (sub : M.sub (M.app W d) X) : NumberedBelow M X d (M.app W d) := by
  intro x xd
  by_cases ne : ∃ y, M.mem y x
  · obtain ⟨b,bd,bx⟩ := (lev.2 _ (at_top _ _) _).mp xd
    obtain ⟨a,ad,sm⟩ := inaccessible_rank_stages_small inc lev bd
    obtain ⟨F,map,onto⟩ := onto_of_small (IU16410.ZFCModel.trans (sub_bound bx) sm) ne
    have ax := lev.ordinals inc.1.1 (at_top _ _) _ ad
    refine ⟨a,ad,F,sub _ (Rule5.rank_map_mem inc lev ax xd map),map,?_⟩
    intro y yx
    obtain ⟨j,ja,eq⟩ := onto _ yx
    exact ⟨j,ja,by rw [←eq]; exact (map.2 _ ja).2⟩
  have zero : x = M.empty := M.laws.ext _ _ (fun i =>
    ⟨fun h => (ne ⟨i,h⟩).elim,fun h => (M.laws.empty_spec _ h).elim⟩)
  subst x
  exact ⟨M.empty,inc.1.1.1 _ inc.2.1 _ M.laws.infinity.1.1,M.empty,sub _ xd,
    Calculus.empty_map M _,fun y h => (M.laws.empty_spec _ h).elim⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
