module
public import SuccessiveRootsRecordsExact

@[expose] public section
universe u v
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.Coordinates
noncomputable section

variable {S : Type u} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S] {j s : ℕ}

def readStageCode (a : Stage S) : Raw (Labels S) ℤ := (canonicalCode a.2).val
theorem readStageCode_measurable : Measurable (readStageCode : Stage S → _) :=
  measurable_subtype_coe.comp (canonicalCode_measurable.comp measurable_snd)

def codeAtom (a : Stage S) {n : ℕ} (i : Option (Fin n)) : Atom S :=
  match i with
  | none => .inl a.1
  | some k => .inr ((readStageCode a).2 k.val).1

def codeCoeff (a : Stage S) {n : ℕ} (i : Option (Fin n)) : ℤ :=
  match i with
  | none => 1
  | some k => ((readStageCode a).2 k.val).2

theorem codeAtom_measurable {n : ℕ} (i : Option (Fin n)) :
    Measurable (fun a : Stage S => codeAtom a i) := by
  cases i with
  | none => exact measurable_inl.comp measurable_fst
  | some k => exact measurable_inr.comp ((rawEntry_measurable k.val).fst.comp readStageCode_measurable)

theorem codeCoeff_measurable {n : ℕ} (i : Option (Fin n)) :
    Measurable (fun a : Stage S => codeCoeff a i) := by
  cases i with
  | none => exact measurable_const
  | some k => exact (rawEntry_measurable k.val).snd.comp readStageCode_measurable

theorem raw_stage_expansion (a : Stage S) :
    (∑ i : Option (Fin (readStageCode a).1), codeCoeff a i • atomValue (codeAtom a i)) = a := by
  classical
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp [Prod.fst_sum,codeCoeff,codeAtom,atomValue,baseIn,freeOne]
  · rw [Prod.snd_add,Prod.snd_sum]
    change ((1:ℤ) • (0 : Free S)) + (∑ i : Fin (readStageCode a).1,
      ((readStageCode a).2 i.val).2 • Finsupp.single ((readStageCode a).2 i.val).1 (1:ℤ)) = a.2
    simp only [smul_zero,zero_add,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact pack_canonicalCode a.2

theorem raw_stages_expansion (f : Table (Stage S) j (Values s)) (a : Fin j → Stage S) :
    f a = ∑ p : (i : Fin j) → Option (Fin (readStageCode (a i)).1),
      (∏ i, codeCoeff (a i) (p i)) • f (fun i => atomValue (codeAtom (a i) (p i))) := by
  classical
  conv_lhs => rw [show a = (fun i => ∑ x : Option (Fin (readStageCode (a i)).1),
    codeCoeff (a i) x • atomValue (codeAtom (a i) x)) by
    funext i; exact (raw_stage_expansion (a i)).symm]
  rw [f.map_sum]
  exact Finset.sum_congr rfl (fun p _ => f.map_smul_univ _ _)

def stageLength (a : Fin j → Stage S) : Fin j → ℕ := fun i => (readStageCode (a i)).1
theorem stageLength_measurable : Measurable (stageLength : (Fin j → Stage S) → _) :=
  Measurable.of_eval (fun i => readStageCode_measurable.fst.comp (measurable_pi_apply i))

theorem atoms_recorded (f : (Fin j → Atom S) → Values s) (hf : Lawful f) (r : Recorded f) :
    Nonempty (Recorded (fun a : Fin j → Stage S => extendAtoms f hf a)) := by
  classical
  let F (n : Fin j → ℕ) (a : Fin j → Stage S) : Values s :=
    ∑ p : (i : Fin j) → Option (Fin (n i)),
      (∏ i, codeCoeff (a i) (p i)) • f (fun i => codeAtom (a i) (p i))
  have hF (n : Fin j → ℕ) : Nonempty (Recorded (F n)) := by
    apply Recorded.sum_exists
    intro p _
    let q (a : Fin j → Stage S) := fun i => codeAtom (a i) (p i)
    have hq : Measurable q := Measurable.of_eval (fun i => (codeAtom_measurable (p i)).comp (measurable_pi_apply i))
    have hz : Measurable (fun a : Fin j → Stage S => ∏ i, codeCoeff (a i) (p i)) :=
      measurable_countable_finset_prod _ _ (fun i _ => (codeCoeff_measurable (p i)).comp (measurable_pi_apply i))
    exact ⟨(r.pull q hq).scale _ hz⟩
  let g := Recorded.casesCountable (fun n => (hF n).some) stageLength stageLength_measurable
  have he (a : Fin j → Stage S) : extendAtoms f hf a = F (stageLength a) a := by
    rw [raw_stages_expansion]
    exact Finset.sum_congr rfl (fun p _ => congrArg (_ • ·) (extendAtoms_at f hf _))
  exact ⟨(funext he).symm ▸ g⟩

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.atoms_recorded
