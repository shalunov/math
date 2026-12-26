import IU222Singleton
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

/-- Empty input has an unconditional solution, with the original arbitrary
    internally coded family. The sole possible head is empty. -/
theorem empty_head {F : M.obj} (h : Head M M.empty F) : F = M.empty :=
  M.ext _ _ (fun x => ⟨h.1 x,fun e => (M.empty_spec _ e).elim⟩)

theorem empty_rows (M : Model.{u}) : Rows M M.empty M.empty :=
  fun _ => ⟨fun hx => (M.empty_spec _ hx).elim,fun ⟨_,hu,_⟩ => (M.empty_spec _ hu).elim⟩

theorem empty_lives (M : Model.{u}) (a H d : M.obj) :
    Lives M M.empty M.empty a H M.empty d ↔ M.mem d (Output M M.empty a H M.empty) := by
  rw [Lives,conditional_iff]
  have e : diff M M.empty M.empty = M.empty := M.ext _ _ fun z =>
    ⟨fun h => ((diff_spec _ _ _ _).mp h).1,fun h => (M.empty_spec _ h).elim⟩
  have p : splice M M.empty M.empty M.empty M.empty = M.empty :=
    rows_eq (spliced _ _ _ _ _) (empty_rows _) (fun _ h => (M.empty_spec _ h).elim)
  rw [e,empty_law,p]

theorem empty_regular (M : Model.{u}) (a H : M.obj) : Regular M M.empty a H M.empty := by
  have f : Head M M.empty M.empty := ⟨fun _ h => h,empty_fin M⟩
  refine ⟨⟨fun d hd => ⟨_,f,(empty_lives _ _ _ _).mpr hd⟩,fun _ h =>
    (M.empty_spec _ h).elim,fun F hF => ?_⟩,?_⟩
  · obtain rfl := empty_head hF
    exact ⟨fun _ h => (empty_lives _ _ _ _).mp h,fun _ h => (M.empty_spec _ h).elim⟩
  · intro F _ n
    exact (empty_law M (fun s => card M (value M M.empty a H F s) = n)).symm

theorem unordered_empty {K H : M.obj} (a : M.obj) (h : FamilyInput M M.empty K H) :
    Decomposition M M.empty K a H := by
  let L := fun j => family M M.empty a (read M H j) M.empty
  let B := fun j => maps M M.empty a (read M H j)
  let Z := fun j => sizes M M.empty a (read M H j) M.empty
  have dl : V (base M) L := by apply d_family <;> fo
  have db : V (base M) B := by apply d_maps <;> fo
  have dz : V (base M) Z := by apply d_sizes <;> fo
  refine ⟨array M K L,array M K B,array M K Z,?_,(empty_law _ _).mpr ?_⟩
  · intro j hj
    rw [array_read (array_spec dl) hj,array_read (array_spec db) hj,array_read (array_spec dz) hj]
    exact fixed (h j hj) (empty_regular _ _ _)
  · intro j hj
    rw [array_read (array_spec dl) hj,array_read (array_spec db) hj,array_read (array_spec dz) hj]
    exact partition (h j hj) (empty_regular _ _ _) (empty_regular _ _ _)

theorem essential_empty (M : Model.{u}) (a Y : M.obj) : Essential M M.empty a Y :=
  ⟨_,⟨fun _ h => h,empty_fin M⟩,(empty_law _ _).mpr (fun _ =>
    ⟨fun h => (M.empty_spec _ h).elim,And.left⟩),fun _ h => (M.empty_spec _ h).elim⟩

/-- Both outcomes on one carrier, conditional on named, separate
    probabilistic, one-row and infinite-list inputs. -/
theorem support_of_inputs (M : Model.{u})
    (m : FairFacts M) (s : FiniteSlices M)
    (l : ∀ I, CountableIn M I → ¬ FiniteIn M I → CaptureFor M I) :
    Unordered M ∧ Singleton M := by
  have capAll (I) (c : CountableIn M I) : CaptureFor M I := by
    by_cases e : FiniteIn M I
    · exact capture_finite e
    · exact l I c e
  exact ⟨unordered_conditional M m s capAll,singleton_conditional M m s capAll⟩

end IU222FO
