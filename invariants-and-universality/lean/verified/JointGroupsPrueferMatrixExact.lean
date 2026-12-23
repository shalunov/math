module
public import LocalizedPrimaryCircleExact
public import JointGroupsPairingDepthExact
public import Mathlib.Algebra.DirectSum.Basic

@[expose] public section
open scoped DirectSum Cardinal Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev Lp (p : ℕ) := ↥(localizeNat p)
abbrev Pp (p : ℕ) := ↥(primaryCircle p)

def blockPair {p : ℕ} (r : CoherentScalars p) : Lp p →+ (Lp p × Lp p) →+ Pp p where
  toFun a := {
    toFun b := localizedResidue p (a * b.1) +
      r.action (primaryCircle_primary p) (localizedResidue p (a * b.2))
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Prod.fst_add,Prod.snd_add,mul_add,map_add]
      abel }
  map_zero' := by
    apply AddMonoidHom.ext
    intro b
    change localizedResidue p (0 * b.1) +
      r.action (primaryCircle_primary p) (localizedResidue p (0 * b.2)) = 0
    simp
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro b
    rw [AddMonoidHom.add_apply]
    change localizedResidue p ((x+y)*b.1) +
      r.action (primaryCircle_primary p) (localizedResidue p ((x+y)*b.2)) =
        (localizedResidue p (x*b.1) + r.action (primaryCircle_primary p) (localizedResidue p (x*b.2))) +
        (localizedResidue p (y*b.1) + r.action (primaryCircle_primary p) (localizedResidue p (y*b.2)))
    simp only [add_mul,map_add]
    abel

variable {p : ℕ} {I J : Type u} (r : I → J → CoherentScalars p)

abbrev Rows (p : ℕ) (I : Type u) := ⨁ _ : I, Lp p
abbrev Cols (p : ℕ) (J : Type u) := ⨁ _ : J, (Lp p × Lp p)

def rowPair (i : I) : Lp p →+ Cols p J →+ Pp p where
  toFun a := DirectSum.toAddMonoid (fun j => blockPair (r i j) a)
  map_zero' := by
    apply DFinsupp.addHom_ext
    intro j b
    simp [DirectSum.toAddMonoid]
  map_add' := by
    intro x y
    apply DFinsupp.addHom_ext
    intro j b
    simp [DirectSum.toAddMonoid]

def matrixPair : Rows p I →+ Cols p J →+ Pp p :=
  DirectSum.toAddMonoid (rowPair r)

def atRow (p : ℕ) (i : I) : Lp p →+ Rows p I := DirectSum.of (fun _ : I => Lp p) i
def atCol (p : ℕ) (j : J) : (Lp p × Lp p) →+ Cols p J := DirectSum.of (fun _ : J => Lp p × Lp p) j

theorem matrixPair_entry (i : I) (j : J) (a : Lp p) (b : Lp p × Lp p) :
    matrixPair r (atRow p i a) (atCol p j b) = blockPair (r i j) a b := by
  simp [matrixPair,atRow,atCol,rowPair]

abbrev MatrixGroup (r : I → J → CoherentScalars p) := PairingGroup (matrixPair r)

def rowUnit (i : I) : MatrixGroup r := PairingGroup.row (matrixPair r)
  (Multiplicative.ofAdd (atRow p i 1))

def firstCol (j : J) : MatrixGroup r := PairingGroup.col (matrixPair r)
  (Multiplicative.ofAdd (atCol p j (1,0)))

def secondCol (j : J) : MatrixGroup r := PairingGroup.col (matrixPair r)
  (Multiplicative.ofAdd (atCol p j (0,1)))

theorem matrixPair_ratio (hp : p ≠ 0) (i : I) (j : J) (n : ℕ) :
    RatioAt (p^n) ((r i j).residue n) (rowUnit r i) (firstCol r j) (secondCol r j) := by
  let a := rootAt p hp n
  have hx := rootAt_eq_one p hp n
  have ho := rootAt_order p hp n
  have hKill : p^n • localizedResidue p a = 0 := by
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ho])
  apply PairingGroup.pairing_depth_witness (r:=atRow p i a) (s:=atCol p j (a,0))
    (z:=atCol p j (0,a))
  · rw [← map_nsmul,hx]
  · rw [← map_nsmul]
    congr 1
    exact Prod.ext hx (nsmul_zero _)
  · rw [← map_nsmul]
    congr 1
    exact Prod.ext (nsmul_zero _) hx
  · rw [matrixPair_entry,orderOf_ofAdd_eq_addOrderOf]
    simpa [blockPair] using ho
  · rw [matrixPair_entry,matrixPair_entry]
    simp [blockPair, (r i j).action_eq (primaryCircle_primary p) hKill]

theorem rowUnit_injective : Function.Injective (rowUnit r) := by
  intro i j h
  have he := congrArg Multiplicative.toAdd (PairingGroup.row_injective h)
  have hIJ := DFinsupp.single_left_injective (β:=fun _ : I => Lp p) (fun _ => one_ne_zero) he
  exact hIJ

theorem firstCol_injective : Function.Injective (firstCol r) := by
  intro i j h
  have he := congrArg Multiplicative.toAdd (PairingGroup.col_injective h)
  have hn : ((1,0) : Lp p × Lp p) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrArg Prod.fst h0)
  exact DFinsupp.single_left_injective (β:=fun _ : J => Lp p × Lp p) (fun _ => hn) he

#print axioms matrixPair_ratio
#print axioms rowUnit_injective
#print axioms firstCol_injective
end
end IU.Root.Ch17.JointGroups
