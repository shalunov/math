import DDAngles
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


variable (n : ℕ) (θ : Angle) (m : Fin θ.q) (h : Fin (2^n))

def twoClocks (z : Fin θ.q × Fin θ.q) :=
  let d := evenStripe n θ h z.1
  (clock n θ m d z.2,clock n θ m (finRotate _ d) z.2)

theorem clocks_inj : Injective (twoClocks n θ m h) := by
  rintro ⟨i,r⟩ ⟨k,s⟩ he
  have ha : clock n θ m (evenStripe n θ h i) r =
      clock n θ m (evenStripe n θ h k) s := congrArg Prod.fst he
  have hb : clock n θ m (finRotate _ (evenStripe n θ h i)) r =
      clock n θ m (finRotate _ (evenStripe n θ h k)) s := congrArg Prod.snd he
  have hh : r = s := by
    apply clock_inj n θ m (evenStripe n θ h i)
    rw [ha]
    simp only [clock,residue,(offsets n θ h k).1,(offsets n θ h i).1]
  subst s
  let b := finRotate _ (evenStripe n θ h i)
  let d := finRotate _ (evenStripe n θ h k)
  have hx : r.val+residue n θ m.val b.val ≡ r.val+residue n θ m.val d.val [MOD θ.q] :=
    congrArg Fin.val hb
  have hr := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hx
  have hv := ((residue_spec n θ m.val b.val).symm.trans (hr.mul_left θ.p)).trans
    (residue_spec n θ m.val d.val)
  have hz := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hv
  unfold b d at hz
  rw [(offsets n θ h i).2,(offsets n θ h k).2] at hz
  have hy : i.val+1 ≡ k.val+1 [MOD θ.q] :=
    ((Nat.mod_modEq _ _).symm.trans hz).trans (Nat.mod_modEq _ _)
  exact Prod.ext (Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hy).eq_of_lt_of_lt
    i.isLt k.isLt)) rfl

def clocksEquiv : Equiv.Perm (Fin θ.q × Fin θ.q) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (clocks_inj n θ m h))

theorem clocks_average (f : Fin θ.q × Fin θ.q → ℝ) :
    av (fun z => f (twoClocks n θ m h z)) = av f :=
  av_equiv (clocksEquiv n θ m h) f

end ToralAbC.Nested.Descent.Shift.Paired
