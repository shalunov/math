import IU13BNativeMSRestrict

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

def MeasuresBy (M : ZFCModel.{0}) (X Y μ ν p : M.obj) : Prop :=
  ∀ D C, M.sub D Y → (∀ a, M.mem a C ↔ M.mem a X ∧ ∃ b, M.atPair p a b ∧ M.mem b D) →
    (M.mem C μ ↔ M.mem D ν)

theorem measuresBy_predicate {X Y μ ν p : M.obj} (m : M.Map p X Y)
    (h : MeasuresBy M X Y μ ν p) {A B : M.obj} (sub : M.sub B Y)
    (e : ∀ a, M.mem a A ↔ M.mem a X ∧ M.mem (M.app p a) B) :
    M.mem A μ ↔ M.mem B ν := by
  refine h _ _ sub (fun a => (e a).trans ?_)
  constructor
  · rintro ⟨ax,ab⟩
    exact ⟨ax,_,(m.2 _ ax).2,ab⟩
  · rintro ⟨ax,b,pb,bb⟩
    exact ⟨ax,(map_at m pb).symm ▸ bb⟩

theorem filter_large_iff_mem {X μ D : M.obj} (h : PowerFilter M X μ)
    (scope : ∀ A, M.mem A μ → M.sub A X) (d : M.sub D X) :
    LargePred M μ (fun a => M.mem a D) ↔ M.mem D μ := by
  constructor
  · rintro ⟨A,ha,sub⟩
    exact h.2.2 _ _ ha sub d
  · intro hD
    have _ := scope _ hD
    exact ⟨D,hD,fun _ h => h⟩

theorem finite_last_unused {k U n μ X Y ν : M.obj}
    (hU : Ultra M k U) (hμ : PowerFilter M X μ)
    (x : ∀ t, M.mem t X ↔ M.Map t n k)
    (scope : PowerScope M n k μ)
    (y : ∀ t, M.mem t Y ↔ M.Map t (M.succ n) k)
    (hν : FiniteSuccSpec M n U μ Y ν) {D C : M.obj}
    (sub : M.sub D X)
    (e : ∀ t, M.mem t C ↔ M.mem t Y ∧ ∃ a, M.mem a D ∧ M.sub a t) :
    M.mem C ν ↔ M.mem D μ := by
  have step : M.mem C ν ↔ LargePred M μ (fun a => M.mem a D) :=
    finite_measure_succ_cylinder hU y hν scope (fun t => (e t).trans
      (and_congr_right fun _ => by
        simp only [←x]
        exact ⟨fun ⟨a,da,at'⟩ => ⟨a,sub _ da,at',da⟩,fun ⟨a,_,at',da⟩ => ⟨a,da,at'⟩⟩))
  exact step.trans (filter_large_iff_mem hμ (fun _ ha _ ht => (x _).mpr (scope _ _ ha ht)) sub)

end IU13B1.Large
