import FirstJump.Transfer.Programs
import FirstJump.Transfer.Normalized
import FirstJump.MinimumReceiver

/-! Compatibility at the literal heads of the lead integration checkout.
The imported MinimumReceiver already proved the open-code equivalence. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {x y r m : Real M} {F : Real M → M.obj}

theorem commonTest_iff_dyadic :
    Minima.Internal.CommonTest x y ↔
      ∃ r, MartinLof x r ∧ FirstJump.Internal.LeftCE x r ∧ FirstJump.Internal.TwoOpens x y r := by
  apply exists_congr
  intro r
  exact and_congr Iff.rfl (and_congr leftCE_iff_rational.symm MinimumReceiver.tests)

theorem tested_iff :
    FirstJump.Internal.Tested F x ↔ Minima.Internal.At F Minima.Internal.CommonTest x := by
  constructor
  · rintro ⟨y,r,e,s,l,t⟩
    exact ⟨y,e,commonTest_iff_dyadic.mpr ⟨r,s,l,t⟩⟩
  rintro ⟨y,e,g⟩
  obtain ⟨r,s,l,t⟩ := commonTest_iff_dyadic.mp g
  exact ⟨y,r,e,s,l,t⟩

theorem cofinal_tested_iff :
    FirstJump.Internal.Cofinal (FirstJump.Internal.Tested F) ↔
      Minima.Internal.Cofinal (Minima.Internal.At F Minima.Internal.CommonTest) := by
  unfold FirstJump.Internal.Cofinal Minima.Internal.Cofinal
  exact forall_congr' (fun _ => exists_congr (fun _ => and_congr Iff.rfl tested_iff))

/-- The pointwise statement with the lead's original dyadics and test codes. -/
theorem transfer_dyadic (d : TLe x y) (s : MartinLof x r)
    (l : FirstJump.Internal.LeftCE x r) (t : FirstJump.Internal.TwoOpens x y r)
    (h : Minima.Internal.RandomMinimum x m) : FirstJump.Internal.BothPrograms x y m :=
  transfer_programs d (commonTest_iff_dyadic.mpr ⟨r,s,l,t⟩) h

/-- The selected representative can be fixed before the new minimum. -/
theorem transfer_tested (d : FirstJump.Internal.Above F x) (t : FirstJump.Internal.Tested F x)
    (e : F x = degree y) (h : Minima.Internal.RandomMinimum x m) :
    FirstJump.Internal.BothPrograms x y m :=
  at_programs d (tested_iff.mp t) e h

theorem tested_iff_programs (d : FirstJump.Internal.Above F x) :
    FirstJump.Internal.Tested F x ↔
      ∀ y : Real M, F x = degree y → ∀ m, Minima.Internal.RandomMinimum x m →
        FirstJump.Internal.BothPrograms x y m := by
  refine ⟨fun t _ e _ h => transfer_tested d t e h,fun g => ?_⟩
  obtain ⟨y,e,_⟩ := d
  obtain ⟨m,h⟩ := Minima.Internal.exists_randomMinimum x
  exact ⟨y,m,e,h.1,MinimumReceiver.leftCE h.leftCE,(g y e m h).to_test⟩

theorem cofinal_programs (d : RR.Internal.OnCone (FirstJump.Internal.Above F))
    (t : FirstJump.Internal.Cofinal (FirstJump.Internal.Tested F)) :
    FirstJump.Internal.Cofinal (fun x => ∃ y : Real M, F x = degree y ∧ TLe x y ∧
      ∀ m, Minima.Internal.RandomMinimum x m → FirstJump.Internal.BothPrograms x y m) := by
  intro b
  obtain ⟨x,h,p,a⟩ := FirstJump.Internal.cofinal_cone t d b
  obtain ⟨y,e,l⟩ := a
  exact ⟨x,h,y,e,l,fun _ q => transfer_tested ⟨y,e,l⟩ p e q⟩

end FirstJump.Transfer.Internal
