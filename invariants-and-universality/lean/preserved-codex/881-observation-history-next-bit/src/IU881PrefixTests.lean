import IU881FiniteLayers
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}

def prefixTest (n b : N M) (q : QPos M) (i : N M) :=
  if Level n i then historyEvent d i (railName d i b q) else M.empty

theorem prefix_test_table (n b : N M) (q : QPos M) :
    wordTable M (ActualBorel M) (prefixTest d n b q) := by
  apply word_table
  · have w := Num.norm (V.root M)
    have z := railNameV d w (Num.const b) (V.const (qCode q))
    simp only [qRead_code] at z
    exact V.ite (levelD (Num.const n) w) (vTapeMeet (inputCellV w) (obsPullV _ _ z)) (V.const _)
  intro i
  unfold prefixTest
  split
  · exact history_borel d i ((next_rails d i b).test q)
  exact borel_empty _

theorem prefix_test_mem (n b : N M) (q : QPos M) (i : N M) (x : Real M) :
    M.mem x.v (prefixTest d n b q i) ↔ i = Cyl x n ∧ cutHas (realised d n b x) q := by
  unfold prefixTest
  split
  · rename_i h
    rw [history_mem,canonical_word h,railName,tapeSet_real ((next_rails d i b).has q).code]
    exact and_congr_right fun e => by rw [e]; rfl
  rename_i h
  exact iff_of_false (M.empty_spec _) fun u => h ⟨x,u.1⟩

theorem prefix_test_disjoint (n b : N M) (q : QPos M) :
    DisjointRoster M (wordGraph M (prefixTest d n b q)) := by
  intro i j ne t h
  have e := prefix_test_table d n b q
  obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp (e.1.2 _ i.ok)).1 _ h.1)
  rw [e.2,e.2,prefix_test_mem,prefix_test_mem] at h
  exact ne_of_lt ne (h.1.1.trans h.2.1.symm)

theorem prefix_test_union (n b : N M) (q : QPos M) :
    RosterUnion M (wordGraph M (prefixTest d n b q)) =
      tapeSet M (fun x => cutHas (realised d n b x) q) := by
  apply M.ext
  intro t
  rw [rosterUnion_spec,tapeSet_mem ((realised_rails d n b).has q).code]
  apply and_congr_right
  intro z
  obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp z
  rw [view_eq]
  simp only [(prefix_test_table d n b q).2,prefix_test_mem]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

def railRoster (raw : Bool) (n b : N M) :=
  wordGraph M (fun i => tapeSet M (fun x => cutHas (bitEntry d raw x n b) (qRead M i.v)))

theorem rail_roster (raw : Bool) (n b : N M) :
    Maps M M.omega (ActualBorel M) (railRoster d raw n b) ∧
    ∀ q : QPos M, read M (railRoster d raw n b) (qCode q) =
      tapeSet M (fun x => cutHas (bitEntry d raw x n b) q) := by
  let P := fun i : N M => tapeSet M (fun x => cutHas (bitEntry d raw x n b) (qRead M i.v))
  have j : CutRails M (fun x => bitEntry d raw x n b) := by
    cases raw
    · exact next_rails d n b
    exact realised_rails d n b
  have t : wordTable M (ActualBorel M) P :=
    word_table (vcut (V.const _) ((qReadV (Num.norm (V.root M)).v).up.mem
      (j.code (RV.view (V.last _))))) (fun _ => j.test _)
  refine ⟨t.1,fun q => ?_⟩
  have h := t.2 (cp q.num q.den)
  change read M (railRoster d raw n b) (qCode q) =
    tapeSet M (fun x => cutHas (bitEntry d raw x n b) (qRead M (qCode q))) at h
  rwa [qRead_code] at h

end IU881.Freeze
