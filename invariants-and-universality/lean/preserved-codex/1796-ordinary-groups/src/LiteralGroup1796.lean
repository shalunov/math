import TopologyLaws1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

def MulAt (R x y z : SetObj.{u}) := pairSet (pairSet x y) z ∈ R
def InvAt (R x y : SetObj.{u}) := pairSet x y ∈ R

/-- Ordinary group laws expressed with graphs and membership only. -/
def SetGroup (X E B R I : SetObj.{u}) :=
  E ∈ X ∧ (∀ z : SetObj.{u}, z ∈ B ↔ ∃ x ∈ X, ∃ y ∈ X, z.Equiv (pairSet x y)) ∧
  SetFunction B X R ∧ SetFunction X X I ∧
  (∀ x ∈ X, MulAt R E x x ∧ MulAt R x E x) ∧
  (∀ x ∈ X, ∀ y, InvAt I x y → MulAt R y x E ∧ MulAt R x y E) ∧
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ u v, MulAt R x y u → MulAt R y z v →
    ∀ w, MulAt R u z w ↔ MulAt R x v w

variable (l : Linked H m)
include l

theorem mul_at (n : Names M D) {x y : SetObj.{u}} {i j : Points G d}
    (e : x.Equiv (pt H i)) (f : y.Equiv (pt H j)) (z : SetObj.{u}) :
    MulAt (read H (multGraph D)) x y z ↔ z.Equiv (pt H (i*j)) :=
  (PSet.Mem.congr_left (pairSet_congr (pairSet_congr e f) (.refl _))).trans
    ((prod_edges l d n).read ((unique l d).both (unique l d)) (i,j) z)

theorem inv_at {x : SetObj.{u}} {i : Points G d}
    (e : x.Equiv (pt H i)) (z : SetObj.{u}) :
    InvAt (read H (inverseName D)) x z ↔ z.Equiv (pt H i⁻¹) :=
  (PSet.Mem.congr_left (pairSet_congr e (.refl _))).trans ((inv_edges l d).read (unique l d) i z)

theorem group_laws (d : Local M D) (b : Based D) (n : Names M D) (ac : Access G Label.{u}) :
    SetGroup (car H D) (read H D.unit) (read H (Internal.product D.carrier D.carrier))
      (read H (multGraph D)) (read H (inverseName D)) := by
  obtain ⟨mul,inv,_⟩ := operations l d b n ac
  have e := (read_unit l d).symm
  have r := reps l d
  refine ⟨(r _).mpr ⟨_,e⟩,l.product_mem d.car d.car,mul.2.1,inv.2.1,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,h⟩ := (r x).mp hx
    rw [mul_at l n e h,mul_at l n h e,one_mul,mul_one]
    exact ⟨h,h⟩
  · intro x hx y a
    obtain ⟨i,h⟩ := (r x).mp hx
    have t := (inv_at l h y).mp a
    rw [mul_at l n t h,mul_at l n h t,inv_mul_cancel,mul_inv_cancel]
    exact ⟨e,e⟩
  · intro x hx y hy z hz u v hu hv w
    obtain ⟨i,f⟩ := (r _).mp hx
    obtain ⟨j,g⟩ := (r _).mp hy
    obtain ⟨k,t⟩ := (r _).mp hz
    rw [mul_at l n ((mul_at l n f g u).mp hu) t,mul_at l n f ((mul_at l n g t v).mp hv),mul_assoc]

end IU1796.OrdinaryGroups
