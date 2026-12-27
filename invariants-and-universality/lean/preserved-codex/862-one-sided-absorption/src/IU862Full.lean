import IU862Inner
import IU862Fair
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200


theorem complementary_zero {μ A : M.obj} (m : BorelProbability M μ)
    (a : M.mem A (ActualBorel M)) (v : read M μ A = CutOne M) :
    read M μ (ClopenDiff M (C M) A) = M.empty := by
  have b := (actualBorel_sigma M).2.2.1 _ a
  have h := probability_complement_sum m a
  rw [v,cutAdd_comm (cutOne_mem M) (m.1.2 _ b)] at h
  have g := bounded_cut_cancel _ _ _ (m.1.2 _ b) (numerical_zero M) (cutOne_mem M)
    (probability_cut_bounded m b) (fun i e => (M.empty_spec i e).elim) (fun _ e => e)
    (by rw [h,cutAdd_comm (numerical_zero M) (cutOne_mem M),cut_add_zero (cutOne_mem M)]
        exact fun _ e => e)
  exact M.ext _ _ fun i => ⟨g i,fun e => (M.empty_spec i e).elim⟩

theorem full_meet {μ A B : M.obj} (m : BorelProbability M μ)
    (a : M.mem A (ActualBorel M)) (b : M.mem B (ActualBorel M))
    (v : read M μ A = CutOne M) (w : read M μ B = CutOne M) :
    read M μ (TapeMeet M A B) = CutOne M := by
  have d := borel_diff_two a b
  have h := probability_mono m d ((actualBorel_sigma M).2.2.1 _ b)
    (fun i hi => by
      rw [clopenDiff_spec] at hi ⊢
      exact ⟨((actualBorel_spec _).mp a).1 i hi.1,hi.2⟩)
  rw [complementary_zero m b w] at h
  have z : read M μ (ClopenDiff M A B) = M.empty :=
    M.ext _ _ fun i => ⟨h i,fun e => (M.empty_spec i e).elim⟩
  have u : TapeUnion M (TapeMeet M A B) (ClopenDiff M A B) = A := by
    apply M.ext
    intro x
    rw [tapeUnion_spec,tapeMeet_spec,clopenDiff_spec]
    exact ⟨fun e => e.elim And.left And.left,
      fun ha => (Classical.em (M.mem x B)).elim (fun hb => .inl ⟨ha,hb⟩) (fun no => .inr ⟨ha,no⟩)⟩
  have t := probability_add_two m (borel_meet a b) d (fun x r =>
    ((clopenDiff_spec _ _ _).mp r.2).2 ((tapeMeet_spec _ _ _).mp r.1).2)
  rw [u,v,z,cut_add_zero (m.1.2 _ (borel_meet a b))] at t
  exact t.symm

theorem full_nonempty {μ A : M.obj} (m : BorelProbability M μ)
    (a : M.mem A (ActualBorel M)) (v : read M μ A = CutOne M) :
    ∃ x : Real M, M.mem x.v A := by
  apply Classical.byContradiction
  intro no
  have e : A = M.empty := by
    apply M.ext
    intro x
    refine ⟨fun h => ?_,fun h => (M.empty_spec x h).elim⟩
    obtain ⟨r,rfl⟩ := native_point (((actualBorel_spec _).mp a).1 x h)
    exact (no ⟨r,h⟩).elim
  rw [e,m.2.1] at v
  exact zero_cut_ne_one M v

theorem shifted_ultra_of_decision {μ : M.obj} (a : Real M) (p : BorelProbability M μ)
    (dec : ∀ A, M.sub A (Deg M) → M.mem A (shiftedLaw a μ) ∨
      M.mem (diff M (Deg M) A) (shiftedLaw a μ)) :
    Ultra M (Deg M) (shiftedLaw a μ) := by
  refine ⟨fun A h => ((shiftedLaw_spec a μ A).mp h).1,?_,?_,?_,?_⟩
  · exact (shiftedLaw_spec a μ _).mpr ⟨fun _ h => h,C M,(actualBorel_sigma M).2.1,
      p.2.2.1,fun x _ => (deg_spec _).mpr ⟨join a x,rfl⟩⟩
  · intro h
    obtain ⟨_,B,b,v,e⟩ := (shiftedLaw_spec a μ _).mp h
    obtain ⟨x,hx⟩ := full_nonempty p b v
    exact M.empty_spec _ (e x hx)
  · intro A B T h k s f
    obtain ⟨_,X,u,v,e⟩ := (shiftedLaw_spec a μ _).mp h
    obtain ⟨_,Y,y,w,l⟩ := (shiftedLaw_spec a μ _).mp k
    refine (shiftedLaw_spec a μ _).mpr ⟨s,_,borel_meet u y,full_meet p u y v w,fun x hx => ?_⟩
    obtain ⟨g,j⟩ := (tapeMeet_spec _ _ _).mp hx
    exact f _ (e x g) (l x j)
  · intro A h
    exact (dec A h).imp_right (fun k => ⟨_,k,fun _ hx => ((diff_spec _ _ _).mp hx).2⟩)

end IU862.Native.Bridge
end
