import SharpMarkedNameBasic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

def sharpForceWitnessSlots : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | n+4 => n+4

theorem sharp_marked_force_witness_bank (M : Presentation O)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    {U : V.obj} (uc : sharpLiteralConstructible V B U) (s : Nat → V.obj)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) (f : Formula) :
    ∃ W, sharpLiteralConstructible V B W ∧
      ∀ b p, V.mem b U → O.valid p →
        (∃ y, sharpLiteralConstructible V B y ∧ sharpMarkedForces O B (push y (push b s)) f p) →
        ∃ y, V.mem y W ∧ sharpMarkedForces O B (push y (push b s)) f p := by
  let f' := sharpRename sharpForceWitnessSlots (sharpForceSyntax f)
  let k := sharpFreeBound f'
  let T := sharpListSet V (U :: M.carrier :: M.edges :: (List.range k).map s)
  have spread : ∀ x, V.mem x T → sharpLiteralConstructible V B x := by
    intro x xt
    rcases List.mem_cons.mp ((sharp_list_set_iff V _ _).mp xt) with e|h
    · exact e.symm ▸ uc
    rcases List.mem_cons.mp h with e|h
    · exact e.symm ▸ pc
    rcases List.mem_cons.mp h with e|h
    · exact e.symm ▸ lc
    obtain ⟨i,_,e⟩ := List.mem_map.mp h
    exact e ▸ sc i
  obtain ⟨a,A,oa,hA,cover⟩ := sharp_marked_bounded_collection spread
  have topU : V.mem U A := cover _ ((sharp_list_set_iff V _ _).mpr List.mem_cons_self)
  have topP : V.mem M.carrier A := cover _
    ((sharp_list_set_iff V _ _).mpr (List.mem_cons_of_mem _ List.mem_cons_self))
  have topL : V.mem M.edges A := cover _
    ((sharp_list_set_iff V _ _).mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have ss (i : Nat) (hi : i < k) : V.mem (s i) A :=
    cover _ ((sharp_list_set_iff V _ _).mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)))))
  have aT := sharp_marked_stage_transitive oa hA
  obtain ⟨j,W,oj,hW,bank⟩ := sharp_marked_one_formula_witness_bound V B A f'
  refine ⟨W,sharp_marked_stage_is_member oj hW,?_⟩
  intro b p bu pv h
  let w := sharpForceFrame M p (push b s)
  have wA (i : Nat) (hi : i < k) : V.mem (w i) A := by
    rcases i with _|_|_|_|i
    · exact aT _ topP _ ((M.valid p).mpr pv)
    · exact topP
    · exact topL
    · exact aT _ topU _ bu
    · exact ss i (by omega)
  obtain ⟨g,gm,gw⟩ := sharp_pad_finite_values topP k w wA
  have tr := sharp_literal_constructible_transitive V B
  have bc := tr _ _ uc bu
  have test (y : V.obj) (yc : sharpLiteralConstructible V B y) :
      sharpSat V B (push y (sharpExternalEnv V g)) f' ↔
        sharpMarkedForces O B (push y (push b s)) f p := by
    have same := sharp_finite_free_vars V.mem (sharpLiteralConstructible V B) f'
      (push y (sharpExternalEnv V g)) (push y w) (fun i hi => by
        cases i with | zero => rfl | succ i => exact gw _ (by omega))
    have eq : push y w ∘ sharpForceWitnessSlots = sharpForceFrame M p (push y (push b s)) := by
      funext i; rcases i with _|_|_|_|i <;> rfl
    exact same.trans ((sharp_class_rename _ _ _ _ _).trans (eq.symm ▸
      sharp_sat_force_compile M pc lc f _ (fun n => by
        rcases n with _|_|n
        · exact yc
        · exact bc
        · exact sc n) p pv))
  obtain ⟨y,yc,ff⟩ := h
  obtain ⟨z,zW,hz⟩ := bank g gm ⟨y,yc,(test y yc).mpr ff⟩
  exact ⟨z,zW,(test z (tr _ _ (sharp_marked_stage_is_member oj hW) zW)).mp hz⟩

end IU13B2.Dyadic.InternalTree.Loom
