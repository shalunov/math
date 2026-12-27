import IU881RisingRails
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

variable {J : N M → Real M → M.obj}

def riseSlice (J : N M → Real M → M.obj) (W : Real M → M.obj) (E : M.obj) (m n : N M) :=
  TapeMeet M E (riseGood J W m n)

theorem rise_slice_borel (c : RisingRails M J W) (u : M.mem E (ActualBorel M)) (m n : N M) :
    M.mem (riseSlice J W E m n) (ActualBorel M) :=
  borel_meet u (rise_test c m n).borel

theorem rise_slices (c : RisingRails M J W) (u : M.mem E (ActualBorel M)) (m : N M) :
    wordTable M (ActualBorel M) (riseSlice J W E m) ∧
    Increasing M (wordGraph M (riseSlice J W E m)) ∧
    ∀ t, M.mem t E ↔ ∃ n : N M, M.mem t (read M (wordGraph M (riseSlice J W E m)) n.v) := by
  have w : wordTable M (ActualBorel M) (riseSlice J W E m) :=
    word_table (vTapeMeet (V.const _) (rise_goodV c m (Num.norm (V.root M))))
      (rise_slice_borel c u m)
  refine ⟨w,?_,fun t => ?_⟩
  · intro i j k t
    rw [w.2,w.2,riseSlice,riseSlice,tapeMeet_spec,tapeMeet_spec]
    exact fun h => ⟨h.1,rise_good_chain c m k _ h.2⟩
  constructor
  · intro e
    obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp u).1 _ e)
    obtain ⟨i,h⟩ := rise_good_cover c m z
    exact ⟨i,by rw [w.2,riseSlice,tapeMeet_spec]; exact ⟨e,h⟩⟩
  rintro ⟨i,h⟩
  rw [w.2] at h
  exact ((tapeMeet_spec _ _ _).mp h).1

/-- Work on the pulled roster for the tail estimate. Only the raw
measure is NativeFair. Return to the observed law by its graph equation. -/
theorem rise_tail (c : RisingRails M J W) (u : M.mem E (ActualBorel M)) (m k : N M) :
    ∃ i, M.sub (read M (observedMass d) (ClopenDiff M E (riseSlice J W E m i))) (mesh k) := by
  obtain ⟨w,h,g⟩ := rise_slices c u m
  let F := wordGraph M (riseSlice J W E m)
  have inc : Increasing M (pulled M d.G d.B F) := by
    intro i j l x
    rw [pulled_read,pulled_read,pull_mem,pull_mem]
    exact fun v => ⟨v.1,h i j l _ v.2⟩
  have cov (x) : M.mem x (obsPull M d.G d.B E) ↔
      ∃ i : N M, M.mem x (read M (pulled M d.G d.B F) i.v) := by
    rw [pull_mem,g]
    constructor
    · rintro ⟨a,i,b⟩
      exact ⟨i,by rw [pulled_read,pull_mem]; exact ⟨a,b⟩⟩
    rintro ⟨i,v⟩
    rw [pulled_read,pull_mem] at v
    exact ⟨v.1,i,v.2⟩
  obtain ⟨i,v⟩ := tail_small d.m (pull_borel d.e u) (pulled_maps d.e w.1) inc cov k
  refine ⟨i,?_⟩
  rw [observed_read d (borel_diff_two u (rise_slice_borel c u _ _)),pull_diff]
  rw [pulled_read,w.2] at v
  exact v

theorem rise_lower (c : RisingRails M J W) (u : M.mem E (ActualBorel M)) (i : N M) :
    M.sub (railIntegral (J i) (observedMass d) E) (railIntegral W (observedMass d) E) :=
  rail_order (c.part i) c.top (observed_finite d) u
    (fun z _ t h => (c.sup z t).mpr ⟨i,h⟩)

theorem rise_upper (c : RisingRails M J W) (u : M.mem E (ActualBorel M)) (m : N M) :
    ∃ i, M.sub (railIntegral W (observedMass d) E)
      (CutAdd M (railIntegral (J i) (observedMass d) E) (mesh m)) := by
  obtain ⟨i,t⟩ := rise_tail d c u (S m) (S m)
  have l := observed_finite d
  have a := rail_finite c.top l
  have b := rail_finite (c.part i) l
  have v := rise_slice_borel c u (S m) i
  have inc : M.sub (riseSlice J W E (S m) i) E := fun _ h => ((tapeMeet_spec _ _ _).mp h).1
  have s := borel_diff_two u v
  have r := mesh_mem (S m)
  have good := rail_with_error c.top (c.part i) l v r
    (fun z h => (rise_good_mem c (S m) i z).mp ((tapeMeet_spec _ _ _).mp h).2)
  have y := subChain good (cut_add_mono (b.value v) r (b.value u) r (finite_mono b u v inc) (subId _))
  have bad := subChain (rail_dom c.top l s) t
  refine ⟨i,?_⟩
  rw [finite_split a u v inc,cutAdd_comm (a.value s) (a.value v)]
  have e := cut_add_mono (a.value v) (a.value s) (cutAdd_mem (b.value u) r) r y bad
  rwa [cut_add_assoc (b.value u) r r,mesh_half] at e

end IU881.Freeze
