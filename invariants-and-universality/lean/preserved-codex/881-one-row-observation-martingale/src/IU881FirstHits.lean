import IU881ObservationMartingale

/-! Disjoint first-hit decomposition of an internal observation test.
The index is the actual word code, with unused entries equal to zero sets. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4900000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}
         {G B μ X : M.obj} {p : Real M} {P : N M → Prop} {w : N M}

def firstTest (P : N M → Prop) (w : N M) :=
  Level (lo w) w ∧ P w ∧ ∀ j, j < lo w → ¬ P (Cyl (unword w) j)

theorem firstTestD (d : LocalPred M P) (a : Num A i) : D A (fun t => firstTest P (i t)) := by
  apply D.and (levelD a.lo a)
  apply D.and (d a)
  apply D.allN
  have j := Num.norm (V.last A)
  exact (j.lt a.lo.up).imp (d (cylD (unwordD a).up j)).neg

theorem firstTest_cyl (P : N M → Prop) (y : Real M) (n : N M) :
    firstTest P (Cyl y n) ↔ Machine.Smallest (fun j => P (Cyl y j)) n := by
  have a := agreeCyl (unword_cyl (Cyl y n))
  have b : lo (Cyl y n) = n := by rw [Cyl,lo_tab]
  rw [firstTest,b,and_iff_right (show Level n (Cyl y n) from ⟨y,rfl⟩)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  exact imp_congr_ctx Iff.rfl fun k => by rw [← cyl_eq (a.mono (.inr k))]

def stopCell (M : Model.{u}) (G B : M.obj) (P : N M → Prop) (w : N M) :=
  if firstTest P w then observationCell M G B w else M.empty

theorem stopCell_spec (G B : M.obj) (P : N M → Prop) (w : N M) (t : M.obj) :
    M.mem t (stopCell M G B P w) ↔ firstTest P w ∧ M.mem t (observationCell M G B w) := by
  unfold stopCell
  split
  · exact (and_iff_right ‹firstTest P w›).symm
  exact iff_of_false (M.empty_spec _) (fun h => ‹¬ firstTest P w› h.1)

theorem stopCellV (G B : M.obj) (d : LocalPred M P) (a : Num A i) :
    V A (fun t => stopCell M G B P (i t)) :=
  V.ite (firstTestD d a) (observationCellV _ _ a) (V.const _)

theorem stop_table (e : obstructs p G B) (d : LocalPred M P) :
    wordTable M (ActualBorel M) (stopCell M G B P) := by
  apply word_table (stopCellV G B d (Num.norm (V.root M)))
  intro w
  unfold stopCell
  split
  · exact observationCell_borel e _
  exact borel_empty _

theorem stop_unique {t : M.obj} {v : N M} (a : M.mem t (stopCell M G B P w))
    (b : M.mem t (stopCell M G B P v)) : w = v := by
  let y := observation M G B (view M t)
  have k (j) (h : M.mem t (stopCell M G B P j)) :
      j = Cyl y (lo j) ∧ Machine.Smallest (fun i => P (Cyl y i)) (lo j) := by
    obtain ⟨g,s⟩ := (stopCell_spec _ _ _ _ _).mp h
    have c : j = Cyl y (lo j) := (canonical_word g.1 _).mp ((observationCell_mem _ _ _ _).mp s).2
    exact ⟨c,(firstTest_cyl _ _ _).mp (c ▸ g : firstTest P (Cyl y (lo j)))⟩
  have l := k _ a
  have r := k _ b
  exact l.1.trans ((congrArg (Cyl y) (l.2.eq r.2)).trans r.1.symm)

theorem stop_disjoint (e : obstructs p G B) (d : LocalPred M P) :
    DisjointRoster M (wordGraph M (stopCell M G B P)) := by
  intro i j l t
  rw [(stop_table e d).2,(stop_table e d).2]
  exact fun z => ne_of_lt l (stop_unique z.1 z.2)

def hitSet (M : Model.{u}) (G B : M.obj) (P : N M → Prop) :=
  RosterUnion M (wordGraph M (stopCell M G B P))

theorem hit_borel (e : obstructs p G B) (d : LocalPred M P) :
    M.mem (hitSet M G B P) (ActualBorel M) :=
  (actualBorel_sigma M).2.2.2 _ (stop_table e d).1

theorem hit_spec (e : obstructs p G B) (d : LocalPred M P) (t : M.obj) :
    M.mem t (hitSet M G B P) ↔ M.mem t (IU882.C M) ∧
      ∃ n, P (Cyl (observation M G B (view M t)) n) := by
  let y := observation M G B (view M t)
  rw [hitSet,rosterUnion_spec]
  apply and_congr_right
  intro c
  constructor
  · rintro ⟨w,h⟩
    rw [(stop_table e d).2,stopCell_spec,observationCell_mem] at h
    have a := (canonical_word h.1.1 _).mp h.2.2
    exact ⟨lo w,by rw [← a]; exact h.1.2.1⟩
  intro b
  obtain ⟨n,r⟩ := Machine.least (P:=fun i => P (Cyl y i))
    (d (cylD (RV.const y) (Num.norm (V.root M)))) b
  exact ⟨Cyl y n,by rw [(stop_table e d).2,stopCell_spec,observationCell_mem]
                    exact ⟨(firstTest_cyl P y n).mpr r,c,own y n⟩⟩

def stopJoint (M : Model.{u}) (G B : M.obj) (P : N M → Prop) (a w : N M) :=
  TapeMeet M (inputCell M a) (stopCell M G B P w)

theorem stopJoint_table (e : obstructs p G B) (d : LocalPred M P) (a : N M) :
    wordTable M (ActualBorel M) (stopJoint M G B P a) :=
  word_table (vTapeMeet (V.const _) (stopCellV G B d (Num.norm (V.root M))))
    (fun w => borel_meet (native_borel_cylinder _ _) (by
      rw [← (stop_table e d).2]; exact (stop_table e d).1.2 _ w.ok))

theorem stopJoint_disjoint (e : obstructs p G B) (d : LocalPred M P) (a : N M) :
    DisjointRoster M (wordGraph M (stopJoint M G B P a)) := by
  intro i j l t
  rw [(stopJoint_table e d a).2,(stopJoint_table e d a).2]
  exact fun z => ne_of_lt l (stop_unique ((tapeMeet_spec _ _ _).mp z.1).2
    ((tapeMeet_spec _ _ _).mp z.2).2)

def marked (M : Model.{u}) (a : N M) (X : M.obj) := TapeMeet M (inputCell M a) X

theorem marked_borel (a : N M) (b : M.mem X (ActualBorel M)) :
    M.mem (marked M a X) (ActualBorel M) := borel_meet (native_borel_cylinder _ _) b

theorem stopJoint_union (e : obstructs p G B) (d : LocalPred M P) (a : N M) :
    RosterUnion M (wordGraph M (stopJoint M G B P a)) = marked M a (hitSet M G B P) := by
  apply M.ext
  intro t
  rw [marked,tapeMeet_spec,hitSet,rosterUnion_spec,rosterUnion_spec]
  constructor
  · rintro ⟨c,w,b⟩
    rw [(stopJoint_table e d a).2,stopJoint,tapeMeet_spec] at b
    exact ⟨b.1,c,w,by rw [(stop_table e d).2]; exact b.2⟩
  rintro ⟨b,c,w,z⟩
  rw [(stop_table e d).2] at z
  exact ⟨c,w,by rw [(stopJoint_table e d a).2,stopJoint,tapeMeet_spec]; exact ⟨b,z⟩⟩

end IU881.Freeze
