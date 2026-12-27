import IU851NativeEvents
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge

theorem lifted_frac {A t : M.obj} (a : M.mem A (NumberCuts M)) (l : M.sub A (CutOne M))
    (h : M.mem t (liftCut M A)) : IU845.Frac M.omega t := by
  obtain ⟨x,y,i,j,rfl⟩ := (IU862.Native.prodObj_spec _ _ _).mp ((liftCut_spec _ _).mp h).1
  exact (frac_lt (M:=M) ⟨x,i⟩ ⟨y,j⟩).mpr (marked_le_one a l h)

theorem lifted_top (M : Model.{u}) : liftCut M (CutOne M) = full M := by
  apply M.ext
  intro t
  refine Iff.trans ?_ (one845 M t).symm
  refine ⟨lifted_frac (cutOne_mem _) (fun _ e => e),fun f => ?_⟩
  obtain ⟨i,j,rfl,l⟩ := frac_parts f
  exact (marked_one _ _ ((zle j).resolve_left (Ne.symm (nz l)))).mpr l

theorem lifted_good {A : M.obj} (a : M.mem A (NumberCuts M)) (l : M.sub A (CutOne M)) :
    IU845.Good (basis M) (liftCut M A) := by
  refine ⟨fun _ h => lifted_frac a l h,fun p f => ?_⟩
  obtain ⟨x,y,rfl,hxy⟩ := frac_parts f
  have hy := (zle y).resolve_left (Ne.symm (nz hxy))
  constructor
  · intro m
    obtain ⟨_,q,b,c⟩ := (marked_iff a x y).mp m
    have e := nz q.den_pos
    exact ⟨_,(marked_pos a q).mpr b,
      ((rat_code x y (nz hxy)).less (rat_code q.num q.den e)).mpr
        ((rat_lt _ _ _ _ _ _).mpr c)⟩
  rintro ⟨t,mt,h⟩
  obtain ⟨i,j,rfl,hij⟩ := frac_parts (lifted_frac a l mt)
  have b := ((rat_code x y (nz hxy)).less (rat_code i j (nz hij))).mp h
  obtain ⟨_,q,u,v⟩ := (marked_iff a i j).mp mt
  have w := (rat_lt i j q.num q.den (nz hij) (nz q.den_pos)).mpr v
  exact (marked_iff a x y).mpr ⟨hy,q,u,(rat_lt _ _ _ _ _ _).mp (lt_trans b w)⟩

theorem share_den (x y : Rat845 M) :
    ∃ i j d : N M, ∃ h : d ≠ 0, x = rat i d h ∧ y = rat j d h := by
  apply IU845.Fr.common (P:=fun x y : Rat845 M =>
    ∃ i j d : N M, ∃ h : d ≠ 0, x = rat i d h ∧ y = rat j d h) _ x y
  intro i j d
  have l : 0 < out d.val := (num_lt _ _).mp (by rw [num_zero]; exact IU845.Fr.pos d)
  exact ⟨out i,out j,out d.val,nz l,rfl,rfl⟩

theorem zero_or_marked {A : M.obj} (a : IU845.Good (basis M) (liftCut M A))
    (ne : ¬ IU845.EmptySet (liftCut M A)) (i d : N M) (h : d ≠ 0)
    (r : i = 0 ∨ marked A i d) : IU845.Has (liftCut M A) (rat i d h) := by
  rcases r with rfl|m
  · obtain ⟨x,q,l⟩ := a.some ne
    apply a.down q
    rw [rat,num_zero,Localization.mk_zero]
    exact le_of_lt l
  exact (a.iff (rat_code _ _ _)).mp m

end IU851.Join
