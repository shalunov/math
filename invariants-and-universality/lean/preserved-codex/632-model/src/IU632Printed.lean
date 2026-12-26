import IU632Iff
import IU632Arity
import IU632Factorial

/-! The finite families are packed into two graphs. In the first graph
the key is (real, set of ordinals). In the second it is (index, set of
ordinals). The cardinality of the set uniquely determines k. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def FDom (n : N M) (B p : M.obj) :=
  ∃ r y, M.mem r (cantor M) ∧ sub M.mem y B ∧
    (∃ k : N M, 0 < k ∧ S (S (S k)) ≤ n ∧ Equinumerous M k.v y) ∧ p = M.ordered r y

def GDom (n : N M) (B p : M.obj) :=
  ∃ j y, sub M.mem y B ∧ (∃ k : N M, (k = n ∨ S k = n ∨ S (S k) = n) ∧
    Equinumerous M k.v y ∧ M.mem j (ways n k).v) ∧ p = M.ordered j y

def Listed (n : N M) (κ : M.obj) :=
  ∃ f g, graph M.mem f (FDom n κ) (fun α => M.mem α κ) ∧
    graph M.mem g (GDom n κ) (fun α => M.mem α κ) ∧
    ∀ B, full M.mem B κ → ∀ α, M.mem α κ →
      (∃ p, FDom n B p ∧ app M.mem f p α) ∨ (∃ p, GDom n B p ∧ app M.mem g p α)

theorem size_eq {y : M.obj} {k l : N M} (e : Equinumerous M k.v y) (h : Equinumerous M l.v y) :
    k = l := anti ((e.trans h.symm).bound (fun _ u => u)) ((h.trans e.symm).bound (fun _ u => u))

theorem low_dom_eq {κ : M.obj} (hk : M.Ordinal κ) (n : N M) : LowDom n κ = FDom n κ := by
  funext p
  apply propext
  simp only [LowDom,FDom,low_iff hk,and_assoc]

end InvariantsUniversality.Chapter6.InternalJ
