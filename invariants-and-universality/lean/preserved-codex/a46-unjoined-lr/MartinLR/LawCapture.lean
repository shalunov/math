import MartinLR.OrderLaw
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Distribution
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Refines present)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}} {b B m r s t v x y E : Real M} {d e g i j n q w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
variable {f a : Fn M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open RR.Internal.Cubical RR.Internal.Rounding
open FirstJump.Internal.Shifted (BiRegion bracketTable cutAt cutAt_spec brackets_recovered)

open FirstJump.Internal.Shifted (tables bracketTableD)

/-- A verified ordering at a specific array and sample covers the
entire auxiliary fiber at some internal stage. -/
theorem Encodes.complete (e : Encodes E) (p : Brackets f)
    (u : Emits b (Chart.record f) m (lo d) (hi d) g s) :
    ∃ n, size (Fiber E b (Chart.record f) (cp d g) n (join m s)) n = pow n := by
  let H := fun n => Fiber E b (Chart.record f) (cp d g) n (join m s)
  have h : ChoiceDef M H := fun n x =>
    trialD _ (RV.const _) (RV.const _) (Num.const _) n ((RV.const _).join x)
  obtain ⟨n,t⟩ := bounded_stage h (fun _ => fiberL _ _ _ _ _ _)
    (fun _ _ j _ => trial_mono j (fun _ _ => id) _)
    (fun x => (FirstJump.Majorants.Internal.event_iff ..).mp ((e.event p).mpr u))
  have z : H n = Reading.universeSet :=
    funext fun x => propext ⟨fun _ => trivial,fun _ => t x⟩
  exact ⟨n,(congrArg (fun P => size P n) z).trans (whole n)⟩

theorem Encodes.deep (e : Encodes E) (h : Family E levelZero b f)
    (u : Emits b (Chart.record f) m (lo d) (hi d) g s) :
    ∃ n, ∀ k p, n ≤ k → pow p ≤ S (floor f d (join m s) k p g) := by
  obtain ⟨n,v⟩ := e.complete h.valid u
  refine ⟨n,fun k p l => ?_⟩
  have a := fiber_mass E b (Chart.record f) (cp d g) (join m s) l
  rw [v,pow,stretch_swap] at a
  have z := cancel_stretch a
  have y := h.dominates (cp d g) (join m s) k (ev k) (refl _) p
  apply ll _ (h.valid.narrow _ _)
  apply cancel_stretch (n:=ev k)
  rw [pow,stretch_swap]
  exact ll (stretch_mono _ z) y

theorem Encodes.concentrates (e : Encodes E) (h : Law E b B)
    (u : Emits b B m (lo d) (hi d) g s) :
    ∃ n, ∀ k p, n ≤ k →
      pow p ≤ S (L2.approx (bracketTable B) (cp d g) k p (join m s)) := by
  obtain ⟨a,_,w⟩ := h.canonical
  exact e.deep a (by rw [w]; exact u)

end MartinLR.Distribution
