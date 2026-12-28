import SharpMarkedReflectLimit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpReflectionPlans : Formula → List Formula
  | .eq .. | .mem .. | .bot => []
  | .imp p q => sharpReflectionPlans p ++ sharpReflectionPlans q
  | .all p => (.imp p .bot) :: sharpReflectionPlans p

theorem sharp_reflection_from_witness_stage {Par p U : V.obj}
    (same : sharpPackedConstructible V p = sharpLiteralConstructible V Par)
    (incl : ∀ x, V.mem x U → sharpLiteralConstructible V Par x)
    (f : Formula) (closed : sharpFiniteWitness V V.omega p U U (sharpReflectionPlans f)) :
    ∀ g, V.Map g V.omega U →
      (sharpClassSat V.mem (fun x => V.mem x U) (sharpExternalEnv V g) f ↔
        sharpClassSat V.mem (sharpLiteralConstructible V Par) (sharpExternalEnv V g) f) := by
  induction f with
  | eq i j => intro g gm; rfl
  | mem i j => intro g gm; rfl
  | bot => intro g gm; rfl
  | imp f h if' ih =>
    intro g gm
    exact imp_congr (if' (fun j hj => closed j (List.mem_append_left _ hj)) g gm)
      (ih (fun j hj => closed j (List.mem_append_right _ hj)) g gm)
  | all p' ip =>
    intro g gm
    have one := ip (fun j hj => closed j (List.mem_cons_of_mem _ hj))
    have step (z : V.obj) (zu : V.mem z U) :
        sharpClassSat V.mem (fun x => V.mem x U) (push z (sharpExternalEnv V g)) p' ↔
          sharpClassSat V.mem (sharpLiteralConstructible V Par) (push z (sharpExternalEnv V g)) p' := by
      obtain ⟨h,hm,ph⟩ := sharp_assignment_push_exists zu gm
      have eq := sharp_external_env_push V gm hm ph
      exact (eq ▸ one h hm)
    change (∀ z, V.mem z U → sharpClassSat V.mem (fun x => V.mem x U) (push z (sharpExternalEnv V g)) p') ↔
      (∀ z, sharpLiteralConstructible V Par z → sharpClassSat V.mem
        (sharpLiteralConstructible V Par) (push z (sharpExternalEnv V g)) p')
    constructor
    · intro h x xc
      by_contra no
      have mk (z : V.obj) : sharpLitWitness V p g z (.imp p' .bot) ↔
          ¬ sharpClassSat V.mem (sharpLiteralConstructible V Par) (push z (sharpExternalEnv V g)) p' := by
        unfold sharpLitWitness
        rw [sharp_coded_witness_formula_agrees V gm,same]
        rfl
      obtain ⟨y,yu,yneg⟩ := closed (.imp p' .bot) (List.mem_cons_self) g gm
        ⟨x,(same.symm ▸ xc),(mk x).mpr no⟩
      exact (mk y).mp yneg ((step y yu).mp (h y yu))
    · intro h x xu
      exact (step x xu).mpr (h x (incl _ xu))

theorem sharp_marked_reflection (V : ZFCModel.{0}) (Par seed : V.obj)
    (os : V.Ordinal seed) (f : Formula) :
    ∃ γ U, V.Ordinal γ ∧ V.mem seed γ ∧ relativeLast V (sharpMarkedDefBase V Par) γ U ∧
      ∀ g, V.Map g V.omega U →
        (sharpClassSat V.mem (fun x => V.mem x U) (sharpExternalEnv V g) f ↔
          sharpClassSat V.mem (sharpLiteralConstructible V Par) (sharpExternalEnv V g) f) := by
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V Par
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par :=
    funext fun x => funext fun y => propext (compat x y)
  have ce : sharpPackedConstructible V p = sharpLiteralConstructible V Par := by
    funext x
    apply propext
    unfold sharpPackedConstructible sharpLiteralConstructible
    rw [same]
  obtain ⟨γ,U,og,sg,h,cl⟩ := sharp_marked_limit_witness_stage V Par p seed os same
    (sharpReflectionPlans f)
  exact ⟨γ,U,og,sg,h,sharp_reflection_from_witness_stage ce (fun x xu => ⟨γ,U,og,h,xu⟩) f cl⟩

end IU13B2.Dyadic.InternalTree.Loom
