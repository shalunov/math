module
public import LevelDivisionFactorialExact

@[expose] public section
universe u

namespace InvariantsUniversality.LevelDivision
noncomputable section

def multiplesOf (X : Type u) (n : ℕ) : AddSubgroup (X →₀ ℤ) :=
  (n • AddMonoidHom.id (X →₀ ℤ)).range

theorem integerResidues_surjective (X : Type u) (n : ℕ) (hn : 0 < n) :
    Function.Surjective (integerResidues X n) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  intro z
  let q := z.mapRange (fun x => (x.val : ℤ)) (by simp)
  refine ⟨q, ?_⟩
  ext i
  rw [integerResidues_apply]
  dsimp only [q, Finsupp.mapRange_apply]
  simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val (z i)

theorem integerResidues_ker (X : Type u) (n : ℕ) :
    (integerResidues X n).ker = multiplesOf X n := by
  ext z
  constructor
  · intro hz
    have hz' (i : X) : (z i : ZMod n) = 0 := by
      have e := congrArg (fun f : Residues X n => f i) (AddMonoidHom.mem_ker.mp hz)
      simpa only [integerResidues_apply, Finsupp.zero_apply] using e
    let q := z.mapRange (fun x => x / (n : ℤ)) (by simp)
    refine ⟨q, ?_⟩
    ext i
    change (n • q) i = z i
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    dsimp only [q, Finsupp.mapRange_apply]
    rw [mul_comm]
    exact Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd (z i) n).mp (hz' i))
  · rintro ⟨q, rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    change integerResidues X n (n • q) = 0
    ext i
    rw [integerResidues_apply, Finsupp.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, Finsupp.zero_apply]

def integerQuotientResidues (X : Type u) (n : ℕ) (hn : 0 < n) :
    ((X →₀ ℤ) ⧸ multiplesOf X n) ≃+ Residues X n := by
  rw [← integerResidues_ker]
  exact QuotientAddGroup.quotientKerEquivOfSurjective (integerResidues X n)
    (integerResidues_surjective X n hn)

end
end InvariantsUniversality.LevelDivision

#print axioms InvariantsUniversality.LevelDivision.integerQuotientResidues
