import IU881ObservationLimit

/-! Borel versions on the observation space and on the original tape.
The latter uses the actual nonlocal map at every finite prefix test. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500
variable {G B μ : M.obj} {p : Real M} {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}

def nameAt (M : Model.{u}) (G B : M.obj) (pull : Bool) (x : Real M) :=
  if pull then observation M G B x else x

theorem nameAtV (G B : M.obj) (pull : Bool) (v : RV A x) :
    RV A (fun t => nameAt M G B pull (x t)) := by
  cases pull
  · exact v
  exact observationV _ _ v

theorem finite_test_borel (e : obstructs p G B) (μ : M.obj) (a : N M) (pull : Bool)
    (n k : N M) (z : M.obj) : M.mem (tapeSet M (fun x => n ≤ k →
      cutHas (priceOn M G B μ a (nameAt M G B pull x) k) (qRead M z))) (ActualBorel M) := by
  let F := fun x => n ≤ k → cutHas (priceOn M G B μ a (nameAt M G B pull x) k) (qRead M z)
  have d : Region M F := fun v => ((Num.const n).le (Num.const k)).imp
    ((V.const _).mem (priceOnV _ _ _ (Num.const a) (nameAtV G B pull v) (Num.const k)))
  cases pull
  · apply closed_borel d
    intro x h
    refine ⟨k,fun y b t => h (fun u => ?_)⟩
    change cutHas (prediction M G B μ a (Cyl x k)) _
    rw [cyl_eq b]
    exact t u
  let T := fun w => lo w = k ∧ (n ≤ k → cutHas (prediction M G B μ a w) (qRead M z))
  have t : LocalPred M T := fun w => (w.lo.eq (Num.const k)).and
    (((Num.const n).le (Num.const k)).imp ((V.const _).mem (predictionV _ _ _ (Num.const a) w)))
  have r : tapeSet M F = hitSet M G B T := by
    apply M.ext
    intro x
    rw [tapeSet_mem d,hit_spec e t]
    apply and_congr_right
    intro _
    constructor
    · exact fun h => ⟨k,by rw [Cyl,lo_tab],h⟩
    rintro ⟨i,b,h⟩
    rw [Cyl,lo_tab] at b
    subst i
    exact h
  rw [r]
  exact hit_borel e t

theorem late_borel (e : obstructs p G B) (μ : M.obj) (a : N M) (pull : Bool) (z : M.obj) :
    M.mem (tapeSet M (fun x => latePrice M G B μ a (nameAt M G B pull x) (qRead M z)))
      (ActualBorel M) := by
  let F := fun (n k : N M) x => n ≤ k →
    cutHas (priceOn M G B μ a (nameAt M G B pull x) k) (qRead M z)
  apply roster_borel (F:=fun n x => ∀ k, F n k x)
  · intro Γ A i x u v
    apply D.allN
    have k := Num.norm (V.last A)
    exact (u.up.le k).imp ((V.const _).mem
      (priceOnV _ _ _ (Num.const a) (nameAtV G B pull v).up k))
  intro n
  exact borel_all (F:=F n) (fun w v => ((Num.const n).le w).imp
    ((V.const _).mem (priceOnV _ _ _ (Num.const a) (nameAtV G B pull v) w)))
    (fun k => finite_test_borel e μ a pull n k z)

theorem limit_price_borel (e : obstructs p G B) (μ : M.obj) (a : N M) (pull : Bool) (q : QPos M) :
    M.mem (tapeSet M (fun x => cutHas (limitPrice M G B μ a (nameAt M G B pull x)) q))
      (ActualBorel M) := by
  let F := fun (i : N M) x => QLt q (qRead M i.v) ∧
    latePrice M G B μ a (nameAt M G B pull x) (qRead M i.v)
  have d : tapeSequence M F := by
    intro Γ A j x b v
    have z := dObjQLt (V.const (qCode q)) b.v
    simp only [qRead_code] at z
    exact z.and (latePriceD G B μ (Num.const a) (nameAtV G B pull v) b.v)
  have eq : (fun x => cutHas (limitPrice M G B μ a (nameAt M G B pull x)) q) =
      (fun x => ∃ i, F i x) := by
    funext x
    apply propext
    rw [cutHas,limitPrice_mem,qRead_code,and_iff_right (qCode_mem q)]
    rfl
  rw [eq]
  apply roster_borel d
  intro i
  by_cases h : QLt q (qRead M i.v)
  · have t : F i = (fun x => latePrice M G B μ a (nameAt M G B pull x) (qRead M i.v)) :=
      funext fun _ => propext (and_iff_right h)
    rw [t]
    exact late_borel e μ a pull i.v
  exact closed_borel (P:=F i) (fun v => d (Num.const _) v)
    (fun _ _ => ⟨0,fun _ _ t => h t.1⟩)

end IU881.Freeze
