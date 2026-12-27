import IU881KernelUnion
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

/-- Internal closure class for the cylinder-intersection argument. -/
def intersectionClass := cut M (ActualBorel M) (fun E =>
  ∀ (n : N M) (x : Real M), M.mem (TapeMeet M (TapeCylinder M n x) E) (readableEvents d))

theorem intersection_spec (E : M.obj) : M.mem E (intersectionClass d) ↔
    M.mem E (ActualBorel M) ∧ ∀ (n : N M) (x : Real M),
      M.mem (TapeMeet M (TapeCylinder M n x) E) (readableEvents d) := by
  apply mem_cut
  apply D.allN
  apply D.allR
  have t := rvTapeCylinder (Num.norm (V.last (base M))).up (RV.view (V.last (base M).up))
  exact (vTapeMeet t (V.root M).up.up).mem (V.const _)

theorem intersection_top (ad : AD M) (s : historySets d) : M.mem (IU882.C M) (intersectionClass d) := by
  refine (intersection_spec d _).mpr ⟨(actualBorel_sigma M).2.1,fun n x => ?_⟩
  rw [meet_top (native_borel_cylinder n x)]
  exact (readable_spec d ad s _).mpr ⟨native_borel_cylinder _ _,cylinder_rails d s n x⟩

theorem intersection_diff (ad : AD M) (s : historySets d) (x : M.mem X (intersectionClass d))
    (y : M.mem Y (intersectionClass d)) (u : M.sub Y X) :
    M.mem (ClopenDiff M X Y) (intersectionClass d) := by
  obtain ⟨a,b⟩ := (intersection_spec d _).mp x
  obtain ⟨c,f⟩ := (intersection_spec d _).mp y
  refine (intersection_spec d _).mpr ⟨borel_diff_two a c,fun n r => ?_⟩
  rw [meet_diff]
  apply readable_diff d ad s (b n r) (f n r)
  intro t z
  rw [tapeMeet_spec] at z ⊢
  exact ⟨z.1,u t z.2⟩

theorem intersection_union (ad : AD M) (s : historySets d)
    (u : Maps M M.omega (intersectionClass d) F) (h : DisjointRoster M F) :
    M.mem (RosterUnion M F) (intersectionClass d) := by
  have b : Maps M M.omega (ActualBorel M) F :=
    ⟨u.1,fun i z => ((intersection_spec d _).mp (u.2 i z)).1⟩
  refine (intersection_spec d _).mpr ⟨(actualBorel_sigma M).2.2.2 _ b,fun n x => ?_⟩
  obtain ⟨H,t,j,k,v⟩ := meet_disjoint_union h (TapeCylinder M n x)
  rw [← v]
  apply readable_union d ad s _ j
  refine ⟨t,fun i z => ?_⟩
  let w : N M := ⟨i,z⟩
  change M.mem (read M H w.v) _
  rw [k]
  exact ((intersection_spec d _).mp (u.2 _ w.ok)).2 n x

theorem intersection_cylinder (ad : AD M) (s : historySets d) (n : N M) (x : Real M) :
    Preserves M (intersectionClass d) (TapeCylinder M n x) := by
  intro E h
  obtain ⟨a,b⟩ := (intersection_spec d _).mp h
  have z := (readable_spec d ad s _).mpr ⟨borel_empty M,empty_rails d ad s⟩
  refine (intersection_spec d _).mpr ⟨borel_meet a (native_borel_cylinder n x),fun j y => ?_⟩
  rw [meet_sym E,← meet_assoc]
  rcases total j n with u|u
  · rcases meet_cylinder_sub u y x with e|e
    · rwa [e,meet_empty_left]
    rw [e]; exact b n x
  rw [meet_sym (TapeCylinder M j y)]
  rcases meet_cylinder_sub (.inr u) x y with e|e
  · rwa [e,meet_empty_left]
  rw [e]; exact b j y

theorem all_events_readable (ad : AD M) (s : historySets d) (e : M.mem E (ActualBorel M)) :
    M.mem E (readableEvents d) := by
  have c : M.sub (intersectionClass d) (ActualBorel M) := fun _ t => ((intersection_spec d _).mp t).1
  have v := sigma_preserves c (fun _ _ => intersection_diff d ad s)
    (fun _ => intersection_union d ad s) (intersection_cylinder d ad s)
    E e _ (intersection_top d ad s)
  rw [meet_sym,meet_top e] at v
  have r := ((intersection_spec d _).mp v).2 0 (zeroTape M)
  rwa [tapeCylinder_zero,meet_sym,meet_top e] at r

theorem kernel_event_rails (ad : AD M) (s : historySets d) (e : M.mem E (ActualBorel M)) :
    CutRails M (fun z => read M (read M (kernelGraph d) z.v) E) := by
  simp only [kernel_read]
  exact ((readable_spec d ad s _).mp (all_events_readable d ad s e)).2

end IU881.Freeze
