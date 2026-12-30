import IU13BMountNearDuoSheetReaderDraw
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}

def Machine (M : ZFCModel.{0}) (Clock K D z T : M.obj) :=
  M.Map T D D ∧ ∀ q, M.mem q D → (∃ y, Draw M Clock K z q y) → Draw M Clock K z q (M.app T q)

theorem machine (ok : DefaultEmpty M) (td : M.isTrans D) (map : M.Map K D D) (a₀ : M.mem a D)
    (Clock z : M.obj) :
    ∃ T, Machine M Clock K D z T := by
  have code (i j : Nat) : CodeWith M (fun s => Draw M Clock K z (s i) (s j)) := by
    have test : CodeWith M (fun s => ∃ v, v = z ∧ Draw M Clock K v (s i) (s j)) := by
      apply CodeWith.some
      apply CodeWith.both ((param_var M 0).eq (param_fixed M z))
      exact code_draw ok Clock K 0 (i+1) (j+1)
    exact test.congr fun _ => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨z,rfl,h⟩⟩
  obtain ⟨T,m,r⟩ := select_code (Q := Draw M Clock K z) code D D a₀ fun _ qd ⟨y,h⟩ =>
    ⟨y,h.inside td map qd,h⟩
  exact ⟨T,m,r⟩

def PlayLog (M : ZFCModel.{0}) (Clock K D z a U : M.obj) :=
  M.Map U M.omega D ∧ M.app U M.empty = a ∧
    ∀ n, M.mem n M.omega → Draw M Clock K z (M.app U n) (M.app U (M.succ n))

theorem code_play_log (ok : DefaultEmpty M) (Clock K D : M.obj) (z a U : Nat) :
    CodeWith M (fun s => PlayLog M Clock K D (s z) (s a) (s U)) := by
  have test : CodeWith M (fun s => M.Map (s U) M.omega D ∧ M.app (s U) M.empty = s a ∧
      ∀ n, M.mem n M.omega → ∃ q y, q = M.app (s U) n ∧ y = M.app (s U) (M.succ n) ∧ Draw M Clock K (s z) q y) := by
    repeat' first
    | apply code_draw ok Clock K
    | apply TermWith.graph
    | apply CodeWith.both
    | apply CodeWith.every
    | apply CodeWith.imp
    | apply CodeWith.some
    | apply TermWith.eq
    | apply TermWith.mem
    | apply TermWith.app ok
    | apply TermWith.succ
    | apply param_fixed
    | apply param_var
  apply test.congr
  intro s
  constructor
  · rintro ⟨m,h,step⟩
    refine ⟨m,h,?_⟩
    intro n nw
    obtain ⟨_,_,rfl,rfl,d⟩ := step n nw
    exact d
  rintro ⟨m,h,step⟩
  exact ⟨m,h,fun n nw => ⟨_,_,rfl,rfl,step n nw⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
