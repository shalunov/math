import IU4101OrdinalGateFoundation
import IU4101Dictionary

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift
open IU4101NumericBorel IU4101CircuitExtension IU4101OrdinalGateFoundation Classical
noncomputable section
namespace IU4101OrdinalGateCircuit
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 22000000
set_option maxRecDepth 10700
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def truthSet (truth : M.obj → N M → Prop) (x : M.obj) :=
  IU311Internal.cut M M.omega (fun y => truth x (asN M y))

theorem truth_set_reads {truth : M.obj → N M → Prop} (dt : TruthRel truth)
    (x : M.obj) (g : N M) :
    M.mem g.v (truthSet truth x) ↔ truth x g := by
  unfold truthSet
  rw [IU311Internal.mem_cut _ (dt (V.const x) (Num.norm (V.root M))),asN_v,and_iff_right g.ok]

/-- Compile one ordinal-ranked NOR system into an actual founded
    original-basis presentation. The witness truth is only required to
    be model-definable and satisfy the local NOR step; no Borel truth or
    preexisting founded circuit is supplied. -/
theorem compile {X R : M.obj}
    (edges tests : N M → N M → Prop)
    (de : NumRel edges) (di : NumRel tests)
    (cap : M.obj) (r : N M → M.obj) (p : N M → N M)
    (dr : RankCode r) (dp : MapCode p)
    (bound : ∀ i, M.mem (r i) cap)
    (desc : ∀ i j : N M, edges i j → M.mem (r j) (r i) ∨ (r j = r i ∧ p j < p i))
    (truth : M.obj → N M → Prop) (dt : TruthRel truth)
    (step : ∀ x, M.mem x X → ∀ g : N M,
      truth x g ↔ (¬ ∃ j : N M, tests g j ∧ IU4102.row R j.v x) ∧
        (¬ ∃ d : N M, edges g d ∧ truth x d)) :
    Presented R X truth := by
  obtain ⟨E,me,eread⟩ := IU4101Dictionary.actual_matrix edges de
  obtain ⟨L,ml,lread⟩ := IU4101Dictionary.actual_matrix tests di
  have wf := founded E cap me r p dr dp bound (fun i j h => desc i j ((eread i j).mp h))
  refine ⟨E,L,id,fun dx => dx,me,ml,wf,fun x hx => ⟨truthSet truth x,?_,truth_set_reads dt x⟩⟩
  refine ⟨?_,fun g hg => ?_⟩
  · intro z hz
    exact ((IU311Internal.mem_cut _ (dt (V.const x) (Num.norm (V.root M))) z).mp hz).1
  · let k : N M := ⟨g,hg⟩
    refine (truth_set_reads dt x k).trans ((step x hx k).trans (and_congr ?_ ?_))
    · apply not_congr
      constructor
      · rintro ⟨j,h,h'⟩
        exact ⟨j.v,(lread k j).mpr h,h'⟩
      · rintro ⟨z,h,h'⟩
        let j : N M := ⟨z,(IU4101.matrixType ml h).2⟩
        exact ⟨j,(lread k j).mp h,h'⟩
    · apply not_congr
      constructor
      · rintro ⟨j,h,h'⟩
        exact ⟨j.v,(eread k j).mpr h,(truth_set_reads dt x j).mpr h'⟩
      · rintro ⟨z,h,h'⟩
        let j : N M := ⟨z,(IU4101.matrixType me h).2⟩
        exact ⟨j,(eread k j).mp h,(truth_set_reads dt x j).mp h'⟩

end IU4101OrdinalGateCircuit
