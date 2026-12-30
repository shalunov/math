import IU13BMountNearDuoSheetReaderImprint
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

theorem ground_imprint (stable : Stable a₁) (tree : M.mem Tree (M.app Tower νL))
    (kw : M.mem k M.omega) (ht : M.mem (triple M νL) (M.succ θ))
    (cat : Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
      (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g))
    (cpl : Coupled a₁ (M.succ k) c (tuning a₁ (M.succ k)) run_test) :
    Imprint M Z M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Catalog Tree Γ
      k νL (triple M νL) (M.succ (M.succ k)) δ e₁.atoms.types e₁.atoms.domain e₁.atoms.arity
      (M.app a₁.enc M.empty) (M.app a₁.enc M.one) (tuning a₁ (M.succ k)) c := by
  intro A _ vm y _ v hit eq w wt ξ xd wd wa D _ low
  subst v
  obtain ⟨R,S,L,g,_,rk,sa,lc,pb,gm,tu,tru,rfl,ag⟩ := low
  rw [←map_at a₁.lev.1.choose_spec rk] at gm
  rw [←map_at e₁.lm lc,←map_at a₁.satMap sa] at tru
  have qw := M.laws.infinity.1.2 _ kw
  have sw := M.laws.infinity.1.2 _ qw
  have move := (cat _ _ _ xd sw gm).mp ag
  have db := below_top (below_top a₁.high)
  have ina := stretch_inaccessible ht db sw gm move
  have past := a₁.inc.1.1.1 _ a₁.inc.2.1 _ qw
  have ob := ord_mem (ordinal_le a₁.ord a₁.anchor) (at_top _ _)
  have small := ob.1 _ a₁.high _ past
  have tr := a₁.lev.trans a₁.ord (below_top (below_le a₁.ord a₁.anchor (at_top _ _)))
  have vx := (ordered_parts tr (tr _ tree _ hit)).2
  have tuple := slots_iff.mp tu
  have kept : ∀ i, M.mem i (M.succ k) → M.mem (M.app g i) (M.app Tower νL) := by
    intro i ik
    rcases M.pred _ (M.omega_ord.1 _ qw _ ik) with rfl|⟨j,_,rfl⟩
    · rw [map_at gm tuple.1]
      exact tree
    have jk := below_le (ord_mem M.omega_ord kw) ik (at_top _ _)
    rw [map_at gm (tuple.2.1 _ _ jk (vm.2 _ jk).2)]
    exact tr _ vx _ (vm.2 _ jk).2
  have td := a₁.stages.ordinals a₁.inc.1.1 (at_top _ _) _ xd
  refine (tru _).mpr ⟨native_row stable xd ina qw cpl.1 wt wd wa,?_⟩
  exact (cpl.2 _ ht (below_top db) _ td _ gm).mpr (realize_test ht qw small gm kept move)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
