import IU851LiftValue
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge

theorem lifted_add {A B : M.obj} (a : M.mem A (NumberCuts M)) (b : M.mem B (NumberCuts M))
    (la : M.sub A (CutOne M)) (lb : M.sub B (CutOne M))
    (lc : M.sub (CutAdd M A B) (CutOne M)) :
    IU845.CutSum M.omega (liftCut M A) (liftCut M B) (liftCut M (CutAdd M A B)) := by
  by_cases na : IU845.EmptySet (liftCut M A)
  · refine .inl ⟨na,?_⟩
    rw [cutAdd_comm a b,(liftCut_zero_iff a).mp (empty_eq na),cut_add_zero b]
  by_cases nb : IU845.EmptySet (liftCut M B)
  · refine .inr (.inl ⟨nb,?_⟩)
    rw [(liftCut_zero_iff b).mp (empty_eq nb),cut_add_zero a]
  have ga := lifted_good a la
  have gb := lifted_good b lb
  have gc := lifted_good (cutAdd_mem a b) lc
  apply IU845.SumAt.cut _ ga gb gc na nb
  intro z
  obtain ⟨x,y,hy,rfl⟩ := as_ratio z
  have py := (zle y).resolve_left (Ne.symm hy)
  have iff' := (gc.iff (rat_code x y hy)).symm.trans (marked_sum a b x y py)
  refine iff'.trans ⟨?_,?_⟩
  · rintro ⟨i,j,e,pe,u,v,w⟩
    refine ⟨_,_,zero_or_marked ga na i e (nz pe) u,zero_or_marked gb nb j e (nz pe) v,?_⟩
    rw [rat_plus]
    exact (rat_lt _ _ _ _ _ _).mpr w
  rintro ⟨u,v,g,h,l⟩
  obtain ⟨i,j,e,he,rfl,rfl⟩ := share_den u v
  rw [rat_plus] at l
  exact ⟨i,j,e,(zle e).resolve_left (Ne.symm he),
    .inr ((ga.iff (rat_code i e he)).mpr g),.inr ((gb.iff (rat_code j e he)).mpr h),
    (rat_lt _ _ _ _ _ _).mp l⟩

theorem lifted_union (G t : M.obj) :
    M.mem t (liftCut M (UnionValues M G)) ↔
      ∃ i : N M, M.mem t (liftCut M (read M G i.v)) := by
  simp only [liftCut_spec,PairTest,unionValues_spec]
  constructor
  · rintro ⟨p,q,x,⟨i,m⟩,l⟩
    exact ⟨i,p,q,x,m,l⟩
  rintro ⟨i,p,q,x,m,l⟩
  exact ⟨p,q,x,⟨i,m⟩,l⟩

theorem lifted_continuity {μ G A : M.obj} (m : BorelProbability M μ)
    (g : Seq M (Borel M) G) (i : Increasing M G) (c : Unites M G A) (t : M.obj) :
    M.mem t (liftCut M (read M μ A)) ↔ ∃ j : N M, M.mem t (liftCut M (read M μ (read M G j.v))) := by
  have h : IU882.Maps M M.omega (ActualBorel M) G :=
    ⟨g.1,fun j hj => (actual_borel _).mpr (g.2 ⟨j,hj⟩)⟩
  have l := probability_continuity_below m G A h ((actual_borel _).mpr (borel_join g c)) i c
  have w := probability_values_maps m h
  have e := cutSup_unique l (bounded_cuts_supremum (fun j => w.2 _ j.ok))
  rw [e,lifted_union]
  exact exists_congr fun j => by rw [values_read]

end IU851.Join
