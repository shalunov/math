import IUGregoryActualGammaBoundedRowCommand

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

theorem ExactGammaNumeralAddressParameters.selected_iff
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega bank fixed pick yes no : ℕ}
    (H : OmegaStandard E nums omega)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    {e : ℕ→ForbiddenCylinder} {onto : Surjective e} {T : ℕ→LiteralGammaAddressCommand}
    {F : Set ForbiddenCylinder}
    (P : ExactGammaNumeralAddressParameters (rawMem E) nums e onto T F bank fixed pick yes no)
    (i d : ℕ) :
    (RawRunValue (rawMem E) fixed (nums i) (nums d) ∨
      ((∃ k,rawMem E k omega ∧ RawRunValue (rawMem E) pick (nums i) k ∧ rawMem E k bank) ∧
        RawRunValue (rawMem E) yes (nums i) (nums d)) ∨
      ((¬∃ k,rawMem E k omega ∧ RawRunValue (rawMem E) pick (nums i) k ∧ rawMem E k bank) ∧
        RawRunValue (rawMem E) no (nums i) (nums d))) ↔ (T i).eval F=d := by
  have lookup :
      (∃ k,rawMem E k omega ∧ RawRunValue (rawMem E) pick (nums i) k ∧ rawMem E k bank) ↔
        ∃ j,gammaPickArm e onto T i=some j ∧ e j∈F := by
    constructor
    · rintro ⟨k,hk,read,bit⟩
      obtain ⟨j,rfl⟩ := (H.2.2 k).mp hk
      exact ⟨j,(P.pickExact.rawRead H.nat_injective pair i j).mp read,(P.bankExact j).mp bit⟩
    · rintro ⟨j,read,bit⟩
      exact ⟨nums j,(H.2.2 _).mpr ⟨j,rfl⟩,
        (P.pickExact.rawRead H.nat_injective pair i j).mpr read,(P.bankExact j).mpr bit⟩
  rw [P.fixedExact.rawRead H.nat_injective pair i d,
      P.yesExact.rawRead H.nat_injective pair i d,
      P.noExact.rawRead H.nat_injective pair i d,lookup]
  cases command : T i with
  | fixed v =>
    simp [gammaFixedArm,gammaPickArm,gammaYesArm,gammaNoArm,command,LiteralGammaAddressCommand.eval]
  | chooseRow b y n =>
    let j := (onto b).choose
    have hj : e j=b := (onto b).choose_spec
    have he : (∃ k,gammaPickArm e onto T i=some k ∧ e k∈F) ↔ b∈F := by
      simp only [gammaPickArm,command,Option.some.injEq]
      constructor
      · rintro ⟨k,rfl,hk⟩
        exact hj ▸ hk
      · intro hb
        exact ⟨j,rfl,hj.symm ▸ hb⟩
    rw [he]
    by_cases hb : b∈F
    · simp [gammaFixedArm,gammaYesArm,gammaNoArm,command,LiteralGammaAddressCommand.eval,hb]
    · simp [gammaFixedArm,gammaYesArm,gammaNoArm,command,LiteralGammaAddressCommand.eval,hb]

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ExactGammaNumeralAddressParameters.selected_iff
