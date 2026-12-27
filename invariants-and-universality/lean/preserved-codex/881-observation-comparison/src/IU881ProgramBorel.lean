import IU881IndexRead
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
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

def programClass (j : N M) :=
  cut M (ActualBorel M) (fun X =>
    M.mem (tapeSet M (fun z => M.mem (readProgram j z).v X)) (ActualBorel M))

theorem program_class (j : N M) (X : M.obj) :
    M.mem X (programClass j) ↔
    M.mem X (ActualBorel M) ∧ BTest M (fun z => M.mem (readProgram j z).v X) := by
  have c : Region M (fun z => M.mem (readProgram j z).v X) :=
    fun v => (readProgramV j v).v.mem (V.const _)
  have v : V (base M) (fun X => tapeSet M (fun z => M.mem (readProgram j z).v X)) :=
    vcut (V.const _) ((readProgramV j (RV.view (V.last _))).v.mem (V.root M).up)
  unfold programClass
  rw [mem_cut _ (v.mem (V.const _))]
  exact and_congr_right fun _ => ⟨fun h => ⟨c,h⟩,BTest.borel⟩

theorem program_sigma (j : N M) : OpenSigma M (programClass j) := by
  have s := actualBorel_sigma M
  have a := program_class j
  have v (z : Real M) : M.mem (readProgram j z).v (IU882.C M) :=
    (M.power_spec _ _).mpr (Real.sub _)
  apply openSigma_of_cylinders
  · refine ⟨fun _ h => s.1 _ ((a _).mp h).1,(a _).mpr ⟨s.2.1,
      (test_const M True).of_iff (fun z => iff_of_true trivial (v z))⟩,?_,?_⟩
    · intro X h
      obtain ⟨x,y⟩ := (a _).mp h
      exact (a _).mpr ⟨s.2.2.1 _ x,y.neg.of_iff fun z => by rw [clopenDiff_spec,and_iff_right (v z)]⟩
    intro F h
    have b : Maps M M.omega (ActualBorel M) F := ⟨h.1,fun i hi => ((a _).mp (h.2 i hi)).1⟩
    have g : tapeSequence M (fun i z => M.mem (readProgram j z).v (read M F i.v)) :=
      fun i w => (readProgramV j w).v.mem ((V.const _).rd i.v)
    exact (a _).mpr ⟨s.2.2.2 _ b,(test_ex g (fun i => ((a _).mp (h.2 _ i.ok)).2)).of_iff
      (fun z => by rw [rosterUnion_spec,and_iff_right (v z)])⟩
  intro k r
  exact (a _).mpr ⟨native_borel_cylinder k r,(read_program_prefix j k r).of_iff
    (fun z => by rw [tapeCylinder_spec,and_iff_right (v z),view_eq])⟩

theorem BTest.program {P : Real M → Prop} (t : BTest M P) (j : N M) :
    BTest M (fun z => P (readProgram j z)) :=
  ((program_class _ _).mp (((actualBorel_spec _).mp t.borel).2 _ (program_sigma j))).2.of_iff
    (fun _ => tapeSet_real t.code _)

def reverseIndex (j l : N M) (z : Real M) :=
  Machine.Smallest (Tagged 0 (readProgram j z) z) l

theorem reverse_word (j w : N M) : BTest M (fun z => InCyl (join (readProgram j z) z) w) := by
  obtain ⟨p,q,h⟩ := split_joined_word w
  have t := (test_mem (prefix_borel (M:=M) q)).of_iff (Q:=fun z => InCyl z q) (fun z => by
    rw [inputCell_spec,view_eq,and_iff_right (show M.mem z.v (IU882.C M) from (M.power_spec _ _).mpr z.sub)])
  exact ((read_program_word j p).conj t).of_iff (fun z => (h _ _).symm)

theorem reverse_test (j l : N M) : BTest M (reverseIndex j l) := by
  obtain ⟨C,c⟩ := open_index_bank (0 : N M)
  let P := fun b k z => OpenAt C (cp l (cp b k)) (join (readProgram j z) z)
  have o (i : N M) : BTest M (fun z => OpenAt C i (join (readProgram j z) z)) :=
    test_ex (J:=fun w z => Mark C i w ∧ InCyl (join (readProgram j z) z) w)
      (fun u v => (markD (RV.const _) (Num.const _) u).and (inCylD ((readProgramV j v).join v) u))
      (fun w => (test_const M _).conj (reverse_word j w))
  have a (b) : BTest M (fun z => ∀ k, P b k z) :=
    test_all (J:=P b) (fun i v => openD (RV.const _) ((Num.const l).cp ((Num.const b).cp i))
      ((readProgramV j v).join v)) (fun _ => o _)
  have v : tapeSequence M (fun b z => ∀ k, P b k z) := by
    intro Γ A i y u w
    apply D.allN
    exact openD (RV.const _) ((Num.const l).cp (u.up.cp (Num.norm (V.last A))))
      ((readProgramV j w.up).join w.up)
  apply (test_ex v a).of_iff
  intro z
  exact (exists_congr fun b => forall_congr' (c (readProgram j z) z l b)).trans all_stages_iff

end IU881.Freeze
