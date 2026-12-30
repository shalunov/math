import IU13BMountNearDuoSheetReaderGradeSupply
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
def RegularSupply (M : ZFCModel.{0}) (X Ω δ : M.obj) :=
  RankInaccessibleAt M X δ ∧
    ∃ K, M.mem K X ∧ WideRank M X δ K ∧ ∀ a, M.mem a K → Grade M X a Ω δ

theorem ci_regular_supply (w d : Nat) :
    Scope.codesIn (fun M X q => RegularSupply M X (q w) (q d)) :=
  ciAnd (native_rank_inaccessible_code d) (ciSome (ciAnd (wide_code (d+1) 0)
    (ciBall 0 (ci_grade 0 (w+2) (d+2)))))

theorem ground_regular_supply (inc : Inaccessible M δ) (lev : levels M δ W)
    (cf : M.Cofinality μ μ) (v : levels M μ V) (dm : M.mem δ μ) :
    RegularSupply M (M.app V μ) M.omega δ := by
  have o := cf.1.1
  have sub := v.mono o (at_top _ _) dm
  have eq := v.agree lev o (below_top dm) (at_top _ _)
  rw [eq] at sub
  have lim := regular_limit cf (o.1 _ dm _ inc.2.1)
  have k := v.2 _ (at_top _ _) (M.app W δ)
  refine ⟨native_rank_inaccessible_true inc lev sub,M.app W δ,k.mpr ⟨δ,dm,?_⟩,
    (wide_iff o v (at_top _ _)).mpr ⟨lim _ (lim _ (lim _ (lim _ dm))),eq.symm⟩,?_⟩
  · rw [eq]
    exact fun _ h => h
  intro a am
  refine ⟨inc.1.1,inc.2.1,fun i id => ⟨M.succ i,Rule5.inaccessible_no_last_rank inc _ id,at_top _ _⟩,?_⟩
  intro g _ m
  obtain ⟨b,bd,u⟩ := small_bound inc (rank_member_small inc lev am) m
  exact ⟨b,bd,fun _ ia _ _ p => map_at m p ▸ u _ ia⟩

theorem regular_supply_iff (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (wx : M.mem M.omega X) (dx : M.mem δ X) :
    RegularSupply M X M.omega δ ↔ RegularSupply M P M.omega (M.app f δ) := by
  have a := transport_local (ci_regular_supply 0 1) el tx tp 1 (push M.omega (fun _ => δ))
    dx (fun i _ => push_read wx (fun _ => dx) i)
  change RegularSupply M X M.omega δ ↔ RegularSupply M P (M.app f M.omega) (M.app f δ) at a
  rwa [(RankSets.actual_selected_omega_fixed el tx tp wx).1] at a

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
