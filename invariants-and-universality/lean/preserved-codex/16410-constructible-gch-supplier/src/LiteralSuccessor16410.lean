import AbsoluteAlg16410

/-! Absolute witnesses for the successor predicate. The sequence space is
part of each witness, and need not be all sequences of the ambient model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage

namespace Readback
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {x y z f A B S T : M.obj}

def Plots (M : ZFCModel.{0}) (A T B : M.obj) :=
  (∀ r, M.mem r T → ∃ x, M.mem x B ∧ x=plot M A r) ∧
  (∀ x, M.mem x B → ∃ r, M.mem r T ∧ x=plot M A r)

def StepCert (M : ZFCModel.{0}) (D : M.obj → Prop) (A B : M.obj) :=
  ∃ S, D S ∧ Adequate M A S ∧ ∃ Z, D Z ∧ Z=terms M A ∧
    ∃ T, D T ∧ Built M D Z S T ∧ Plots M A T B

theorem U.plots (A T B : Nat) :
    U (fun M _ s => Plots M (s A) (s T) (s B)) := by
  unfold Plots
  apply U.both <;> apply U.allIn <;> apply U.exIn <;> apply U.plotG

theorem U.stepCert (A B : Nat) :
    U (fun M D s => StepCert M D (s A) (s B)) := by
  unfold StepCert
  apply U.some;apply U.both;apply U.adequate
  apply U.some;apply U.both;apply U.termsG
  apply U.some;apply U.both;apply U.built;apply U.plots

theorem step_read (d : StepCert M D A B) : B=nextLevel M A := by
  obtain ⟨S,_,s,_,_,rfl,T,_,b,p,q⟩ := d
  rw [built_eq b] at p q
  apply M.laws.ext
  intro x;rw [thin_next s]
  refine ⟨q x,?_⟩
  rintro ⟨r,m,rfl⟩
  obtain ⟨_,a,rfl⟩ := p r m
  exact a

theorem step_class (a : InL M A) : StepCert M (InL M) A (nextLevel M A) := by
  have w := small_adequate a
  refine ⟨_,small_inL a,w,_,terms_inL a,rfl,_,alg_inL a (small_inL a),
    built_class a (small_inL a),fun r m => ⟨_,?_,rfl⟩,fun x => (thin_next w).mp⟩
  exact (thin_next w).mpr ⟨_,m,rfl⟩

theorem next_class (a : InL M A) : InL M (nextLevel M A) := by
  have w := small_adequate a
  have g := alg_inL a (small_inL a)
  have p : U (fun M _ s => ∃ r, M.mem r (s 1) ∧ s 0=plot M (s 2) r) := by
    apply U.exIn;apply U.plotG
  apply Small.set_by_test _ (p.test M) (push ⟨_,g⟩ (fun _ => ⟨_,a⟩))
  · exact fun _ => thin_next w
  intro x h
  obtain ⟨r,m,rfl⟩ := (thin_next w).mp h
  exact plot_inL a (inL_down g m)

end Readback
end IU16410.Construct
