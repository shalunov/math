import IU13BMountNearDuoSheetReaderRankTables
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
variable {κ : M.obj}
variable (core : FiniteCore M Y) (rise : Elementary M Y X σ) (tx : M.isTrans X)
variable (ky : M.mem κ Y) (ry : M.mem ρ Y) (ey : M.mem E Y) (fy : M.mem F Y)
variable (hy : M.mem H Y) (bookY : M.mem K Y) (dy : M.mem D Y)

include core rise tx ky ry hy dy in
theorem commute_down {p : IU13B1.Neeman.Shape}
    (src : Commutes M p (M.app σ κ) (M.app σ ρ) (M.app σ H) (M.app σ D)) :
    Commutes M p κ ρ H D := by
  let a := fun i : Nat => if i = 4 then κ else if i = 5 then ρ else H
  have mem i (_ : i < 7) : M.mem (a i) Y := by
    unfold a
    split_ifs <;> assumption
  have q : InternalCommutes M p Y κ ρ H D ↔
      InternalCommutes M p X (M.app σ κ) (M.app σ ρ) (M.app σ H) (M.app σ D) :=
    elementary_transfer_parameters rise (commute_adm M p) 7 a dy mem
  exact (commute_iff core ky ry hy dy).mp (q.mpr ((commute_iff (core.up rise tx)
    (rise.1.2 _ ky).1 (rise.1.2 _ ry).1 (rise.1.2 _ hy).1 (rise.1.2 _ dy).1).mpr src))

include core rise tx ky ry ey fy hy in
theorem cube_down
    (src : Cube M (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) (M.app σ H)) :
    Cube M κ ρ E F H := by
  have neg := commute_down core rise tx ky ry hy hy (p := .negative)
    (fun _ _ _ _ t _ => src.compl _ _ t)
  have joint := commute_down core rise tx ky ry hy hy (p := .joint)
    (fun _ _ _ _ t u => src.inter _ _ _ _ t u)
  have one i := commute_down core rise tx ky ry hy ey (p := .unary i)
    (fun _ _ _ _ t _ => src.unary _ _ t i)
  have two i j := commute_down core rise tx ky ry hy fy (p := .binary i j)
    (fun _ _ _ _ t _ => src.binary _ _ t i j)
  refine ⟨?_,fun _ _ t => neg _ _ _ _ t t,joint,fun _ _ t i => one i _ _ _ _ t t,
    fun _ _ t i j => two i j _ _ _ _ t t⟩
  let a := fun i : Nat => if i = 4 then κ else ρ
  have mem i (_ : i < 6) : M.mem (a i) Y := by unfold a; split <;> assumption
  have q : PreserveVoid M Y κ ρ H ↔ PreserveVoid M X (M.app σ κ) (M.app σ ρ) (M.app σ H) :=
    elementary_transfer_parameters rise (void_adm M) 6 a hy mem
  have x' := core.up rise tx
  have law := q.mpr (fun _ sx _ cx e v => (void_iff x' (rise.1.2 _ ry).1 cx).mpr
    (src.empty _ _ ((graphIn_iff tx (rise.1.2 _ hy).1 sx cx).mp e)
      ((void_iff x' (rise.1.2 _ ky).1 sx).mp v)))
  intro S C p z
  have sy := arg_left core.trans hy p
  have cy := edge_mem core.trans hy p
  exact (void_iff core ry cy).mp (law _ sy _ cy ((graphIn_iff core.trans hy sy cy).mpr p)
    ((void_iff core ky sy).mpr z))

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


