import IU1075Bridge

/-! Read the very same digits used in the checked diagonal theorem,
in the physical pair order used by Source.bits. -/
namespace IU1075.Source
open Function MeasureTheory InvariantsUniversality.Chapter4.Eggleston
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
variable (r : Cantor)

def slot : ℕ ≃ Λ r × ℕ :=
  Nat.pairEquiv.symm.trans ((enum r).prodCongr (Equiv.refl ℕ))

def tape (x : Ω r) : Cantor := fun i => encode r x (slot r i)

theorem tape_injective : Injective (tape r) := by
  intro x y h
  have he : encode r x = encode r y := by
    funext p
    obtain ⟨i,rfl⟩ := (slot r).surjective p
    exact congrFun h i
  exact (show LeftInverse (readRows r) (encode r) from read_encode r).injective he

theorem fair_bits : IU1077.fair ℕ = fairHaar := by
  refine probability_eq_haar_of_xor_invariant _ (fun a => ?_)
  have h : cantorXorShift a = IU1077.xor a := by
    funext x i
    change cantorBitXor (a i) (x i) = (a i ^^ x i)
    cases a i <;> cases x i <;> rfl
  rw [h]
  exact (IU1077.xor_preserving _).map_eq

theorem tape_mp : MeasurePreserving (tape r) (law r) fairHaar := by
  have m : MeasurePreserving (fun z : IU1075.Rows.Tape (Λ r) => fun i => z (slot r i))
      (IU1077.fair (Λ r × ℕ)) (IU1077.fair ℕ) :=
    ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => IU1077.coin) (slot r).injective⟩
  rw [←fair_bits]
  exact m.comp (encode_mp r)

theorem tape_action (g : Λ r) (x : Ω r) : tape r (g • x) = bits r g (tape r x) := by
  funext i
  change Lane.digits (x (g⁻¹ * enum r i.unpair.1)) i.unpair.2 =
    Lane.digits (x (enum r (Nat.pair ((enum r).symm (g⁻¹ * enum r i.unpair.1))
      i.unpair.2).unpair.1)) (Nat.pair ((enum r).symm (g⁻¹ * enum r i.unpair.1)) i.unpair.2).unpair.2
  rw [Nat.unpair_pair,Equiv.apply_symm_apply]

end
end IU1075.Source
