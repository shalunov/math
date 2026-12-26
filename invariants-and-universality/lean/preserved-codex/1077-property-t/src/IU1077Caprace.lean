import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Index
import IU1077Algebra

set_option autoImplicit false
open scoped Classical commutatorElement
namespace IU1077.Cap
noncomputable section
open Function Subgroup
inductive Letter where | X | Y | Z | T | R
open Letter

/-- The 17 words in the five-letter presentation of Caprace, Theorem 1. -/
def words {G : Type} [Group G] (x y z t r : G) : List G :=
  [x^7, y^7, ⁅x,y⁆ * z⁻¹, ⁅x,z⁆, ⁅y,z⁆, t^2, r^73, t*r*t*r,
   ⁅x^2*y*z⁻¹,t⁆, ⁅x*y*z^3,t*r⁆, ⁅x^3*y*z^2,t*r^17⁆,
   ⁅x,t*r^(-34:ℤ)⁆, ⁅y,t*r^(-32:ℤ)⁆, ⁅z,t*r^(-29:ℤ)⁆,
   ⁅x^(-2:ℤ)*y*z,t*r^(-25:ℤ)⁆, ⁅x⁻¹*y*z^(-3:ℤ),t*r^(-19:ℤ)⁆,
   ⁅x^(-3:ℤ)*y*z^(-2:ℤ),t*r^(-11:ℤ)⁆]

def rels : Set (FreeGroup Letter) :=
  {w | w ∈ words (.of X) (.of Y) (.of Z) (.of T) (.of R)}
abbrev E := PresentedGroup rels
abbrev gen : Letter → E := PresentedGroup.of
abbrev x := gen X
abbrev y := gen Y
abbrev z := gen Z
abbrev t := gen T
abbrev r := gen R

theorem eval_words {G : Type} [Group G] (φ : FreeGroup Letter →* G) :
    (∀ w ∈ rels, φ w = 1) ↔
    ∀ w ∈ words (φ (.of X)) (φ (.of Y)) (φ (.of Z)) (φ (.of T)) (φ (.of R)), w = 1 := by
  have e : words (φ (.of X)) (φ (.of Y)) (φ (.of Z)) (φ (.of T)) (φ (.of R)) =
      (words (.of X) (.of Y) (.of Z) (.of T) (.of R)).map φ := by
    simp [words,map_commutatorElement]
  rw [e]
  simp [rels]

theorem local_rels :
    x^7 = 1 ∧ y^7 = 1 ∧ ⁅x,y⁆ = z ∧ ⁅x,z⁆ = 1 ∧ ⁅y,z⁆ = 1 ∧
    t^2 = 1 ∧ r^73 = 1 ∧ t*r*t*r = 1 := by
  have h : ∀ w ∈ words x y z t r, w = 1 :=
    (eval_words (PresentedGroup.mk rels)).mp fun _ hw => PresentedGroup.one_of_mem hw
  simp only [words,List.forall_mem_cons] at h
  obtain ⟨a,b,c,d,e,f,g,h',_⟩ := h
  exact ⟨a,b,eq_of_mul_inv_eq_one c,d,e,f,g,h'⟩

def first : Letter → E
  | T => t
  | R => r
  | _ => 1
def second : Letter → E
  | X => x
  | Y => y
  | Z => z
  | _ => 1

def dihedral : E →* E :=
  PresentedGroup.toGroup (f := first) (by
    apply (eval_words _).mpr
    obtain ⟨_,_,_,_,_,a,b,c⟩ := local_rels
    simp [words,first,a,b,c])

def heisenberg : E →* E :=
  PresentedGroup.toGroup (f := second) (by
    apply (eval_words _).mpr
    obtain ⟨a,b,c,d,e,_⟩ := local_rels
    simp [words,second,a,b,c,d,e])

@[simp] theorem dihedral_gen (i : Letter) : dihedral (gen i) = first i :=
  PresentedGroup.toGroup.of _
@[simp] theorem heisenberg_gen (i : Letter) : heisenberg (gen i) = second i :=
  PresentedGroup.toGroup.of _

theorem retract_a : dihedral.comp dihedral = dihedral := by
  apply PresentedGroup.ext
  intro i
  change dihedral (dihedral (gen i)) = dihedral (gen i)
  cases i <;> simp [first,t,r]
theorem retract_b : heisenberg.comp heisenberg = heisenberg := by
  apply PresentedGroup.ext
  intro i
  change heisenberg (heisenberg (gen i)) = heisenberg (gen i)
  cases i <;> simp [second,x,y,z]

def product : E →* E × E := dihedral.prod heisenberg
abbrev Seed := product.ker

end
end IU1077.Cap
