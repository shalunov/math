import TraceClosureProof

/-!
Conditional constructor for the exact downstream type. The consumer
source CohenNames.lean is unchanged. There is no assumed ambient
continuum equation, Boolean truth lemma, generic filter or downstream
extension object.
-/
set_option autoImplicit false
set_option warningAsError true
universe u

namespace IU16410.TraceRealization

open InvariantsUniversality.CohenSpectrum InvariantsUniversality.OmittedGroup
open Cardinal
variable {E : IU16410.CohenExtension.{u}} (R : TraceRealization E)

theorem raw (names : OrdinarySubsetNames E) : RawReads R.V R.filterSet := by
  intro X hx s
  obtain ⟨y, sub, read⟩ := R.full hx s
  obtain ⟨a, ha, ha'⟩ := names _ _ sub
  let rel : Set (X × P) := {z | E.ground.atPair a (R.elem hx z.1).val (R.elem R.oldP z.2).val}
  refine ⟨rel, (R.old_subsets (R.V.prod hx R.oldP) rel).mpr ?_, ?_⟩
  · refine ⟨a, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, p, hx', hp, rfl⟩ := ha z hz
      obtain ⟨i, rfl⟩ := R.exists_decode hx hx'
      obtain ⟨j, rfl⟩ := R.condition_decode p hp
      rw [← R.pair_code hx i j]
      exact (R.elem (R.V.prod hx R.oldP) (i,j)).property
    · rintro ⟨i, j⟩
      rw [R.pair_code hx i j]
      exact Iff.rfl
  · intro i
    rw [read i, ha' _ (R.elem hx i).property]
    constructor
    · rintro ⟨p, hp, hg, h⟩
      obtain ⟨j, rfl⟩ := R.condition_decode p hp
      exact ⟨j, hg, h⟩
    · rintro ⟨j, hg, h⟩
      exact ⟨_, (R.P_code _).mp (R.elem R.oldP j).property, hg, h⟩

noncomputable def toGeneric (names : OrdinarySubsetNames E) :
    GenericExtension R.V P where
  oldP := R.oldP
  preserved := R.preserved
  G := R.filterSet
  nonempty := R.nonempty
  upward := R.upward
  directed := R.directed
  generic := R.generic
  truth := truth_of_raw R.closure R.upward R.directed R.generic (R.raw names)

/-- This type is the original consumer's type from CohenNames.lean:48.
The ground and generic are definitionally the same ones used above. -/
noncomputable def toSpectrum (names : OrdinarySubsetNames E) :
    InvariantsUniversality.CohenSpectrum.CohenExtension fixedK.{u} where
  V := R.V
  forcing := R.toGeneric names
  oldK := R.oldK
  hK := rfl
  continuum := R.continuum

theorem toSpectrum_generic (names : OrdinarySubsetNames E)
    (p : P) :
    p ∈ (R.toSpectrum names).forcing.G ↔
      E.extension.mem (E.includeGround (R.elem R.oldP p).val) E.generic := Iff.rfl

end IU16410.TraceRealization

#check IU16410.TraceRealization.toSpectrum
#print axioms IU16410.TraceRealization.raw
#print axioms IU16410.TraceRealization.toGeneric
#print axioms IU16410.TraceRealization.toSpectrum
#print axioms IU16410.TraceRealization.toSpectrum_generic
