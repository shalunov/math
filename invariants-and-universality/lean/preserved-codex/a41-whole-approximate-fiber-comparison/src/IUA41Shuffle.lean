import IUA41Common
import IUA41Words

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.JPCube (boolXor)
attribute [local instance] boolXor
namespace IUA41


namespace Shuffle

/-- Recenter the free group coordinate at row k by multiplication by
s^(-k). In these coordinates the child moves only one unit along the
first axis of the lattice. -/
def column : ℤ ≃ PhysicalColumnGroup :=
  Equiv.intEquivNat.trans physicalFreeGroupNumericEquiv

def lattice (s : PhysicalLetter) : ℤ × ℤ ≃ ℤ × PhysicalColumnGroup where
  toFun z := (z.1, physicalLetterGenerator s ^ z.1 * column z.2)
  invFun z := (z.1, column.symm ((physicalLetterGenerator s ^ z.1)⁻¹ * z.2))
  left_inv z := by simp
  right_inv z := by simp

def address (e : Addresses) (s : PhysicalLetter) : ℕ ≃ ℤ × ℤ :=
  e.trans (lattice s).symm

def slide : Equiv.Perm (ℤ × ℤ) where
  toFun z := (z.1 + z.2,z.2)
  invFun z := (z.1 - z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp

def step : Equiv.Perm (ℤ × ℤ) := (Equiv.refl _).prodCongr (Equiv.addRight 1)

def perm (g : ℕ ≃ ℤ × ℤ) (u : Equiv.Perm (ℤ × ℤ)) : Equiv.Perm ℕ :=
  (g.trans u).trans g.symm

theorem comm (g : ℕ ≃ ℤ × ℤ) (n : ℕ) :
    perm g slide (perm g step ((perm g slide).symm ((perm g step).symm n))) =
    g.symm ((g n).1+1,(g n).2) := by
  simp [perm,slide,step,Equiv.prodCongr_apply]
  omega

abbrev left (e : Addresses) (s : PhysicalLetter) := perm (address e s) slide
abbrev right (e : Addresses) (s : PhysicalLetter) := perm (address e s) step

theorem child_comm (e : Addresses) (s : PhysicalLetter) (x : Cantor) (n : ℕ) :
    physicalFreeGroupChild e s x n =
    x (left e s (right e s ((left e s).symm ((right e s).symm n)))) := by
  unfold left right
  rw [comm]
  obtain ⟨⟨k,m⟩,rfl⟩ := (address e s).symm.surjective n
  rw [Equiv.apply_symm_apply]
  change physicalFreeGroupChild e s x
      (e.symm (k,physicalLetterGenerator s ^ k * column m)) =
    x (e.symm (k+1,physicalLetterGenerator s ^ (k+1) * column m))
  rw [physicalFreeGroupChild_value, show k+1 = 1+k by omega, zpow_add, zpow_one, mul_assoc]

end Shuffle
end IUA41
