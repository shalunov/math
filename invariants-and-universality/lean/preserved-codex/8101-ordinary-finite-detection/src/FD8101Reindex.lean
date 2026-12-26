import DetObstruction
import PosRel

/-! §8.10.1. Identify both concrete dependent products and their coordinate
quotients. These maps only insert or remove index proofs. -/

open Set
namespace FD.FiniteDetection

variable {X : ℕ → Type} [∀ i, MeasurableSpace (X i)] {E : ∀ i, Setoid (X i)}
  (b : CBE E)

def factors (i : ℕ) : IU8101.CBER (X i) :=
  ⟨E i, b.borel i, b.ct i⟩

def allClasses : IU8101.Target (factors b) ≃ Q E univ where
  toFun y i := y i.val
  invFun y i := y ⟨i,mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

def headClasses (n : ℕ) : IU8101.Head (factors b) n ≃ Q E (Iio n) where
  toFun y i := y ⟨i.val,i.property⟩
  invFun y i := y ⟨i.val,i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem commute (n : ℕ) (y : IU8101.Target (factors b)) :
    proj E n (allClasses b y) = headClasses b n (IU8101.takeHead (factors b) n y) := rfl

variable (X) [∀ i, TopologicalSpace (X i)]

def allPoints : Part X univ ≃ₜ (∀ i, X i) where
  toFun x i := x ⟨i,mem_univ _⟩
  invFun x i := x i.val
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

def headPoints (n : ℕ) : (∀ i : Fin n, X i.val) ≃ₜ Part X (Iio n) where
  toFun x i := x ⟨i.val,i.property⟩
  invFun x i := x ⟨i.val,i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

variable {X}

theorem pull_all (S : Set (IU8101.Target (factors b))) :
    q E ⁻¹' ((allClasses b).symm ⁻¹' S) =
      allPoints X ⁻¹' (IU8101.q (factors b) ⁻¹' S) := rfl

theorem pull_head (n : ℕ) (H : Set (Q E (Iio n))) :
    IU8101.qHead (factors b) n ⁻¹' (headClasses b n ⁻¹' H) =
      headPoints X n ⁻¹' (q E ⁻¹' H) := rfl

#print axioms factors
#print axioms allClasses
#print axioms headClasses
#print axioms commute
#print axioms allPoints
#print axioms headPoints
#print axioms pull_all
#print axioms pull_head
end FD.FiniteDetection
