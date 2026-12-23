module
public import SuccessiveRootsAtomBorelExact

@[expose] public section
universe u v
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.Coordinates
noncomputable section

variable {S : Type u} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S] {j s : ℕ}
variable (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0)
variable (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x))

include ha hn in
theorem annihilator_measurable : Measurable (annihilator hS : S → ℕ) := by
  apply measurable_find hS
  intro k
  have h : Measurable (fun t : S => k • t) := by
    simpa only [Function.comp_def,id_eq,natCast_zsmul] using
      (zsmul_measurable_of_add_neg ha hn).comp ((measurable_const (a:=((k:ℕ):ℤ))).prodMk (measurable_id (α:=S)))
  exact (MeasurableSet.const (0 < k)).inter (h (measurableSet_singleton 0))

omit [StandardBorelSpace S] in
theorem baseValue_measurable : Measurable (baseValue : Atom S → S) :=
  measurable_id.sumElim measurable_const

theorem atomValue_measurable : Measurable (atomValue : Atom S → Stage S) :=
  (measurable_id.prodMk measurable_const).sumElim (measurable_const.prodMk
    ((finsupp_single_measurable (labels_measurable_lt S)).comp (measurable_id.prodMk (measurable_const (a:=(1:ℤ))))))

omit [StandardBorelSpace S] in
theorem rightLabel_measurable : Measurable (rightLabel : Atom S → Labels S) :=
  measurable_const.sumElim measurable_id

omit [AddCommGroup S] [StandardBorelSpace S] in
theorem isBase_measurable : MeasurableSet {a : Atom S | torsionWitness a} := by
  have he : {a : Atom S | torsionWitness a} = Set.range Sum.inl := by
    ext a
    exact ⟨fun ⟨t,ht⟩ => ⟨t,ht.symm⟩,fun ⟨t,ht⟩ => ⟨t,ht.symm⟩⟩
  rw [he]
  exact measurableSet_range_inl

omit [AddCommGroup S] [StandardBorelSpace S] in
theorem baseTuple_measurable (i : Fin j) :
    MeasurableSet {a : Fin j → Atom S | torsionWitness (a i)} := by
  change MeasurableSet ((fun a : Fin j → Atom S => a i) ⁻¹' {a | torsionWitness a})
  exact (measurable_pi_apply i) isBase_measurable

def slotOrEnd (a : Fin j → Atom S) (n : ℕ) : Prop :=
  n = j ∨ ∃ i, i.val = n ∧ torsionWitness (a i)

omit [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S] in
theorem slotOrEnd_exists (a : Fin j → Atom S) : ∃ n, slotOrEnd a n := ⟨j,Or.inl rfl⟩

def firstSlot (a : Fin j → Atom S) : ℕ := Nat.find (slotOrEnd_exists a)

omit [AddCommGroup S] [StandardBorelSpace S] in
theorem firstSlot_measurable : Measurable (firstSlot : (Fin j → Atom S) → ℕ) := by
  apply measurable_find slotOrEnd_exists
  intro n
  exact (MeasurableSet.const (n=j)).union (measurable_exists _ (fun i : Fin j =>
    (MeasurableSet.const (i.val=n)).inter (baseTuple_measurable i)))

omit [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S] in
theorem firstSlot_right (a : Fin j → Atom S) (h : ¬ firstSlot a < j) :
    ¬ ∃ i, torsionWitness (a i) := by
  rintro ⟨i,hi⟩
  exact h ((Nat.find_min' (slotOrEnd_exists a) (Or.inr ⟨i,rfl,hi⟩)).trans_lt i.isLt)

omit [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S] in
theorem firstSlot_left (a : Fin j → Atom S) (h : firstSlot a < j) :
    torsionWitness (a ⟨firstSlot a,h⟩) := by
  rcases Nat.find_spec (slotOrEnd_exists a) with e|⟨i,e,hi⟩
  · change firstSlot a=j at e
    omega
  · have he : i = ⟨firstSlot a,h⟩ := Fin.ext e
    rwa [← he]

include ha hn in
def mixedCandidate_recorded (b : Table S j (Values s)) (r : Recorded (fun a => b a))
    (n : ℕ) (i : Fin j) : Recorded (fun a => mixedCandidate hS b n a i) := by
  let stages (m : ℕ) (a : Fin j → Atom S) : Fin j → S := fun k =>
    if hm : 0 < m then stageProject n m hm (atomValue (a k)) else 0
  have hst (m : ℕ) : Measurable (stages m) := by
    by_cases hm : 0<m
    · apply Measurable.of_eval
      intro k
      simp only [stages,dite_eq_left hm]
      change Measurable (fun a : Fin j → Atom S =>
        (stageMap S n (clearStage n m) (le_clearStage n m hm) (atomValue (a k))).1)
      exact ((measurable_fst.comp (stageMap_measurable ha hn (le_clearStage n m hm))).comp
          (atomValue_measurable.comp (measurable_pi_apply k)))
    · simp only [stages,dite_eq_right hm]
      exact measurable_const
  let idx (a : Fin j → Atom S) := annihilator hS (baseValue (a i))
  have hidx : Measurable idx := (annihilator_measurable hS ha hn).comp
    (baseValue_measurable.comp (measurable_pi_apply i))
  let rr := Recorded.casesCountable (fun m => r.pull (stages m) (hst m)) idx hidx
  have he (a : Fin j → Atom S) : mixedCandidate hS b n a i = b (stages (idx a) a) := by
    unfold mixedCandidate readMixed
    congr 1
    funext k
    simp only [stages,idx,dite_eq_left (annihilator_pos hS (baseValue (a i)))]
    rfl
  exact (funext he).symm ▸ rr

include ha hn in
def mixedRaw_recorded (b : Table S j (Values s)) (r : Recorded (fun a => b a)) (n : ℕ) :
    Recorded (mixedRaw hS b n) := by
  let F (m : ℕ) (a : Fin j → Atom S) : Values s :=
    if h : m < j then mixedCandidate hS b n a ⟨m,h⟩ else 0
  have hF (m : ℕ) : Recorded (F m) := by
    by_cases h : m<j
    · simpa only [F,dite_eq_left h] using mixedCandidate_recorded hS ha hn b r n ⟨m,h⟩
    · simpa only [F,dite_eq_right h] using (Recorded.zero (P:=Fin j → Atom S) (s:=s))
  let rr := Recorded.casesCountable hF firstSlot firstSlot_measurable
  have he (a : Fin j → Atom S) : mixedRaw hS b n a = F (firstSlot a) a := by
    by_cases h : firstSlot a < j
    · simp only [F,dite_eq_left h]
      exact mixedRaw_as_candidate hS b n a _ (firstSlot_left a h)
    · simp only [F,dite_eq_right h,mixedRaw,dite_eq_right (firstSlot_right a h)]
  exact (funext he).symm ▸ rr

def freeRaw_recorded (f : (Fin j → Labels S) → Values s) (r : Recorded f) :
    Recorded (freeRaw f) := by
  let pred := {a : Fin j → Atom S | ∃ i, torsionWitness (a i)}
  have hm : MeasurableSet pred := measurable_exists _ baseTuple_measurable
  let q (a : Fin j → Atom S) := fun i => rightLabel (a i)
  have hq : Measurable q := Measurable.of_eval (fun i => rightLabel_measurable.comp (measurable_pi_apply i))
  let idx (a : Fin j → Atom S) : Bool := decide (a ∈ pred)
  have hi : Measurable idx := by
    change Measurable (fun a => decide (a ∈ pred))
    have he : (fun a => decide (a ∈ pred)) = (fun a => if a ∈ pred then true else false) := by
      funext a; by_cases e : a∈pred <;> simp [e]
    rw [he]
    exact Measurable.ite hm measurable_const measurable_const
  let F (k : Bool) : (Fin j → Atom S) → Values s := fun a => if k then 0 else f (q a)
  have hF (k : Bool) : Recorded (F k) := by
    cases k
    · simpa [F,Function.comp_def] using r.pull q hq
    · simpa [F] using (Recorded.zero (P:=Fin j → Atom S) (s:=s))
  let rr := Recorded.casesCountable hF idx hi
  have he : freeRaw f = (fun a => F (idx a) a) := by funext a; simp [F,idx,pred,freeRaw,q]
  exact he.symm ▸ rr

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.mixedRaw_recorded
#print axioms InvariantsUniversality.SuccessiveRoots.freeRaw_recorded
