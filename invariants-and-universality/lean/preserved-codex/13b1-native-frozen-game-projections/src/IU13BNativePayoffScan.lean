import IU13BNativePayoffPath
import IU13BSkipQuantified
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

namespace IU13B1.Skipped
variable {V : ZFCModel.{0}} {Γ : Type} {ρ : Γ → Nat → V.obj}

/-- Internal Borel test for the exact legality clause u ⊆ e (and v ⊆ e
by the same head). Both operands remain the original binary tapes. -/
theorem native_payoff_subset {X Y : V.obj → V.obj} (a : Register V X) (b : Register V Y) :
    ScanTest V ρ (fun _ r => V.sub (X r) (Y r)) := by
  have h : ScanTest V (moreRow (V := V) ρ)
      (fun z r => V.mem z.1 (X r) → V.mem z.1 (Y r)) :=
    (a.2 (Label.top _)).imp (b.2 (Label.top _))
  refine (ScanTest.all (P := fun _ r i => V.mem i (X r) → V.mem i (Y r)) h).iff_of ?_
  intro _ r
  exact ⟨fun e i hi => e i ((V.laws.power_spec _ _).mp (a.1 r) _ hi) hi,
    fun h i _ => h i⟩

/-- The exact original stopped schedule (the clock tape is bounded)
is a coded internal Borel event with both number quantifiers explicit. -/
theorem native_payoff_stops {X : V.obj → V.obj} (a : Register V X) :
    ScanTest V ρ (fun _ r => Stops V (X r)) := by
  have h : ScanTest V (moreRow (V := V) (moreRow (V := V) ρ))
      (fun z r => V.mem z.1 (X r) → ¬ V.mem z.2.1 z.1) :=
    (a.2 (Label.top _)).imp
      ((ScanTest.atom ((Label.top (V := V) ρ).prev) (Label.top _)).neg)
  have hh := ScanTest.all (P := fun (z : V.obj × Γ) r j => V.mem j (X r) → ¬V.mem z.1 j) h
  refine (ScanTest.some (P := fun _ r n => ∀ j, V.mem j V.omega →
    V.mem j (X r) → ¬V.mem n j) hh).iff_of ?_
  intro _ r
  exact ⟨fun ⟨n,nw,p⟩ => ⟨n,nw,fun j hj => p _ ((V.laws.power_spec _ _).mp (a.1 r) _ hj) hj⟩,
    fun ⟨n,nw,p⟩ => ⟨n,nw,fun j _ => p j⟩⟩

end IU13B1.Skipped
