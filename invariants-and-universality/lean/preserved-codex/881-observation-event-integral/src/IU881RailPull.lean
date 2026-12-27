import IU881RailAdd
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

theorem observed_finite : FiniteCutLaw M (observedMass d) := prob_finite_cut (observed_law d)

def onTape (W : Real M → M.obj) (x : Real M) := W (observes d x)

theorem onTape_rails (c : CutRails M W) : CutRails M (onTape d W) := by
  refine ⟨fun v => c.code (observationV _ _ v),fun _ => c.cut _,fun q => ?_⟩
  have u := pull_borel d.e (c.test q)
  rw [event_congr (P:=fun x => cutHas (onTape d W x) q)
    (fun v => (V.const _).mem (c.code (observationV _ _ v))) u (fun x => by
      rw [pull_mem,view_eq,tapeSet_real (c.has q).code,
        and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub)]
      rfl)]
  exact u

theorem onTape_layer (c : CutRails M W) (u : M.mem E (ActualBorel M)) (m i : N M) :
    railPiece (onTape d W) (obsPull M d.G d.B E) m i = obsPull M d.G d.B (railPiece W E m i) := by
  have a := onTape_rails d c
  apply M.ext
  intro t
  by_cases h : M.mem t (IU882.C M)
  · obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp h
    rw [railPiece,tapeMeet_spec,pull_mem,pull_mem,view_eq,railPiece,tapeMeet_spec,
      clopenDiff_spec,clopenDiff_spec,and_assoc,
      rail_upper_congr a c x (observes d x) rfl m i,rail_upper_congr a c x (observes d x) rfl m (S i)]
    rfl
  exact iff_of_false (fun v => h (((actualBorel_spec _).mp
    (rail_piece a (pull_borel d.e u) _ _)).1 _ v)) (fun v => h ((pull_mem _ _ _ _).mp v).1)

theorem observed_rail_sum (c : CutRails M W) (u : M.mem E (ActualBorel M)) (m : N M) :
    railSum W (observedMass d) E m = railSum (onTape d W) d.μ (obsPull M d.G d.B E) m := by
  apply accEq (railPartial c (observed_finite d) u m)
    (railPartial (onTape_rails d c) (fair_law d.m) (pull_borel d.e u) m) _ (pow m)
  intro i
  rw [railWeight,railWeight,onTape_layer d c u,observed_read d (rail_piece c u _ _)]

theorem observed_rail_integral (c : CutRails M W) (u : M.mem E (ActualBorel M)) :
    railIntegral W (observedMass d) E = railIntegral (onTape d W) d.μ (obsPull M d.G d.B E) := by
  unfold railIntegral
  rw [show railSum W (observedMass d) E = railSum (onTape d W) d.μ (obsPull M d.G d.B E) from
    funext (observed_rail_sum d c u)]

theorem observed_conull (u : M.mem E (ActualBorel M)) (s : M.mem X (ActualBorel M))
    (h : read M (observedMass d) X = CutOne M) :
    read M (observedMass d) E = read M (observedMass d) (TapeMeet M E X) := by
  rw [observed_read d s] at h
  rw [observed_read d u,observed_read d (borel_meet u s),pull_meet]
  exact conull_meet d.m (pull_borel d.e u) (pull_borel d.e s) h

theorem layer_conull (p : CutRails M P) (q : CutRails M Q) (u : M.mem E (ActualBorel M))
    (s : M.mem X (ActualBorel M)) (h : read M (observedMass d) X = CutOne M)
    (e : ∀ z : Real M, M.mem z.v X → P z = Q z) (m i : N M) :
    read M (observedMass d) (railPiece P E m i) = read M (observedMass d) (railPiece Q E m i) := by
  rw [observed_conull d (rail_piece p u m i) s h,observed_conull d (rail_piece q u m i) s h]
  congr 1
  apply M.ext
  intro t
  rw [tapeMeet_spec,tapeMeet_spec]
  apply and_congr_left
  intro v
  obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp s).1 _ v)
  simp only [railPiece,tapeMeet_spec,clopenDiff_spec,rail_upper_congr p q z z (e z v)]

theorem rail_conull (p : CutRails M P) (q : CutRails M Q) (u : M.mem E (ActualBorel M))
    (s : M.mem X (ActualBorel M)) (h : read M (observedMass d) X = CutOne M)
    (e : ∀ z : Real M, M.mem z.v X → P z = Q z) :
    railIntegral P (observedMass d) E = railIntegral Q (observedMass d) E := by
  have f : railSum P (observedMass d) E = railSum Q (observedMass d) E := by
    funext m
    apply accEq (railPartial p (observed_finite d) u m)
      (railPartial q (observed_finite d) u m) _ (pow m)
    intro i
    rw [railWeight,railWeight,layer_conull d p q u s h e]
  rw [railIntegral,railIntegral,f]

/-- Match both the exceptional initial bin and every strict rational
threshold to the earlier price construction on raw inputs. -/
theorem history_bin_match (a m i : N M) :
    railUpper (onTape d (historyQ d a)) m i = upperBin (atWord d a) m i := by
  rcases casesN i with rfl|⟨j,rfl⟩
  · rw [rail_start,upper_start]
  apply M.ext
  intro t
  rw [upper_next,railUpper,ite_eq_right (sn j),pred_s,
    tapeSet_mem ((onTape_rails d (history_rails d a)).has _).code]
  rfl

theorem history_rail_integral (a : N M) (u : M.mem E (ActualBorel M)) :
    railIntegral (historyQ d a) (observedMass d) E =
      lowerIntegral (atWord d a) (obsPull M d.G d.B E) := by
  rw [observed_rail_integral d (history_rails d a) u]
  have h := pull_borel d.e u
  have r := onTape_rails d (history_rails d a)
  apply M.ext
  intro t
  rw [rail_integral_mem r (fair_law d.m) h,integral_spec (atWord d a) h]
  apply exists_congr
  intro m
  have v := accEq (railPartial r (fair_law d.m) h m) (bin_acc (atWord d a) m h)
    (fun i => by
      unfold railWeight binWeight railPiece piece priceBin
      rw [history_bin_match,history_bin_match]
      rfl) (pow m)
  exact iff_of_eq (congrArg (M.mem t) v)

end IU881.Freeze
