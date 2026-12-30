import B2SignedPayoffs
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

/-- The lead player sees the previous bits. The reply player sees
also the current input. A row is (turn, positive bits in that prefix). -/
def seesPrefix (V : ZFCModel.{0}) (reply : Bool) (n x u : V.obj) :=
  ∀ j, V.mem j u ↔ V.mem j x ∧ (V.mem j n ∨ (reply = true ∧ j = n))

def tableBit (V : ZFCModel.{0}) (reply : Bool) (T n x : V.obj) :=
  ∃ u, seesPrefix V reply n x u ∧ V.atPair T n u

variable {r : Bool}

theorem tableBit.definable (V : ZFCModel.{0}) (r : Bool) (T n x : Nat) :
    V.D (fun s => tableBit V r (s T) (s n) (s x)) := by
  cases r <;> simp only [tableBit,seesPrefix,Bool.false_eq_true, false_and, or_false,
    true_and] <;> int16410

theorem seesPrefix.exists (V : ZFCModel.{0}) (r : Bool) (n x : V.obj) :
    ∃ u, seesPrefix V r n x u := by
  cases r
  · obtain ⟨u,l⟩ := V.cut x (V.env n) (fun s => V.mem (s 0) (s 1)) (by int16410)
    exact ⟨u,fun j => (l j).trans (and_congr_right fun _ =>
      ⟨Or.inl,fun t => t.elim id (fun z => by cases z.1)⟩)⟩
  obtain ⟨u,l⟩ := V.cut x (V.env n) (fun s => V.mem (s 0) (s 1) ∨ s 0 = s 1) (by int16410)
  exact ⟨u,fun j => (l j).trans (and_congr_right fun _ =>
    or_congr Iff.rfl (and_iff_right rfl).symm)⟩

theorem seesPrefix.bound (p : seesPrefix V r k x u) (m : V.mem x (C V)) :
    V.mem u (C V) :=
  (V.laws.power_spec _ _).mpr fun _ i => (V.laws.power_spec _ _).mp m _ ((p _).mp i).1

end IU13B2.Dyadic.InternalTree.Loom
