import IUGregoryActualIndependentBooleanProductCore
import IUGregoryFragmentRecords
import Lean.Elab.Tactic.Omega

universe u v w

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section
variable {B : Type u} {C : Type v} {D : Type w}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

def pairedName (P : IndependentBooleanProduct B C D) (V : ℕ→ℕ→B) (W : ℕ→ℕ→C) :
    ℕ→ℕ→D :=
  fun i k=>if i%2=0 then P.left (V (i/2) k) else P.right (W (i/2) k)

@[simp] theorem pairedName_even (P : IndependentBooleanProduct B C D)
    (V : ℕ→ℕ→B) (W : ℕ→ℕ→C) (i k : ℕ) :
    pairedName P V W (2*i) k=P.left (V i k) := by
  have e : 2*i%2=0 := by omega
  have d : (2*i)/2=i := by omega
  simp [pairedName,e,d]

@[simp] theorem pairedName_odd (P : IndependentBooleanProduct B C D)
    (V : ℕ→ℕ→B) (W : ℕ→ℕ→C) (i k : ℕ) :
    pairedName P V W (2*i+1) k=P.right (W i k) := by
  have d : (2*i+1)/2=i := by omega
  simp [pairedName,d]

def evenRead (x : ValueList) : ValueList := x∘fun i=>2*i
def oddRead (x : ValueList) : ValueList := x∘fun i=>2*i+1

theorem measurable_evenRead : Measurable evenRead :=
  measurable_pi_iff.mpr (fun i=>measurable_pi_apply (2*i))

theorem measurable_oddRead : Measurable oddRead :=
  measurable_pi_iff.mpr (fun i=>measurable_pi_apply (2*i+1))

end
end InvariantsUniversality.HomogeneousHost
