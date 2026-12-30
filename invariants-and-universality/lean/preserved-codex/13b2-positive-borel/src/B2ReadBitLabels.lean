import B2PreparedWins
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

/-- A single varying input suffices for binding all coordinate tests. -/
def bitScan (V : ZFCModel.{0}) (F : V.obj → V.obj) :=
  (∀ r, V.mem (F r) (C V)) ∧ (∀ i, Event V (fun r => V.mem i (F r))) ∧
    ∃ (k : Nat → V.obj → V.obj) (φ : Formula),
      (∀ n, (∀ i, i = k n i) ∨ ∃ c, ∀ i, c = k n i) ∧
      ∀ i r, φ.holds V.mem (push r (fun n => k n i)) ↔ V.mem i (F r)

theorem bitScan.routing (k : Nat → V.obj → V.obj)
    (p : ∀ n, (∀ i, i = k n i) ∨ ∃ c, ∀ i, c = k n i) :
    ∃ ρ : Nat → Nat, ∀ i r y x u v,
      (push i (push r (push y (push x (push u (push v (fun n => k n V.empty))))))) ∘ ρ =
        push r (fun n => k n i) := by
  classical
  let ρ : Nat → Nat := push 1 (fun n => if ∀ i, i = k n i then 0 else n+6)
  refine ⟨ρ,?_⟩
  intro i r y x u v
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change (push i (push r (push y (push x (push u (push v (fun n => k n V.empty)))))))
      (if ∀ i, i = k n i then 0 else n+6) = k n i
    split
    · next h => exact h i
    · next h =>
      obtain ⟨c,g⟩ := (p _).resolve_left h
      exact (g V.empty).symm.trans (g i)

end IU13B2.Dyadic.InternalTree.Loom
