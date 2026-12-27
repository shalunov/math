import IU881ObservationCover

/-! Repeated passages across a fixed rational interval have zero
mass. Refine any observed open cover by first a low and then a high
hit. The stopped inequalities force a positive cover infimum to
reverse the endpoints. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500
variable {G B μ E U X Y L R : M.obj} {p : Real M} {a : N M} {q r : QPos M}

theorem marked_mono (m : NativeFair M μ) (a : N M)
    (x : M.mem X (ActualBorel M)) (y : M.mem Y (ActualBorel M)) (h : M.sub X Y) :
    M.sub (read M μ (marked M a X)) (read M μ (marked M a Y)) :=
  probability_mono m.1 (marked_borel a x) (marked_borel a y)
    (fun i v => (tapeMeet_spec _ _ _).mpr
      ⟨((tapeMeet_spec _ _ _).mp v).1,h i ((tapeMeet_spec _ _ _).mp v).2⟩)

theorem crossing_cost (m : NativeFair M μ) (e : obstructs p G B)
    (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (s : frequent M G B E (fun w => M.sub (prediction M G B μ a w) L))
    (t : frequent M G B E (fun w => M.sub R (prediction M G B μ a w)))
    (c : obsCover M G B E U) :
    M.sub (CutMul M R (coverFloor M G B μ E)) (CutMul M L (read M μ U)) := by
  let loTest := fun w => M.sub (prediction M G B μ a w) L
  let hiTest := fun w => M.sub R (prediction M G B μ a w)
  have dl : LocalPred M loTest := fun j => dsub (predictionV G B μ (Num.const a) j) (V.const L)
  have dh : LocalPred M hiTest := fun j => dsub (V.const R) (predictionV G B μ (Num.const a) j)
  let Y := hitSet M G B (withinTest M G B U loTest)
  obtain ⟨y,ys⟩ := refine_cover e c dl s
  obtain ⟨z,zs⟩ := refine_cover e y dh t
  have one := cut_left_scale_mono r (floor_cut _ _ _ _ _) (m.1.1.2 _ z.1) (floor_le μ z)
  have two := hit_high m e (withinD G B Y dh) a r (fun _ b => b.1)
  have three := marked_mono m a z.1 y.1 zs
  have four := hit_low m e (withinD G B U dl) a l (fun _ b => b.1)
  have five := cut_left_scale_mono l (m.1.1.2 _ y.1) (m.1.1.2 _ c.1)
    (probability_mono m.1 y.1 c.1 ys)
  exact fun j b => five j (four j (three j (two j (one j b))))

theorem crossing_null (m : NativeFair M μ) (e : obstructs p G B)
    (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (lb : M.sub L (CutOne M)) (nz : L ≠ M.empty) (lt : ¬ M.sub R L)
    (b : M.mem E (ActualBorel M))
    (s : frequent M G B E (fun w => M.sub (prediction M G B μ a w) L))
    (t : frequent M G B E (fun w => M.sub R (prediction M G B μ a w))) :
    read M μ E = M.empty := by
  have c := ((actualBorel_spec _).mp b).1
  have f := floor_cut M G B μ E
  have h := weighted_floor m c (cutMul_mem r f) l lb nz (fun _ y => crossing_cost m e l r s t y)
  rw [cutMul_comm r f,cutMul_comm l f] at h
  have k : coverFloor M G B μ E = M.empty := Classical.byContradiction fun no =>
    lt (mass_cancel f no (floor_bounded m G B c) r l lb h)
  have y := le_floor (m.1.1.2 _ b) (G:=G) (B:=B) (E:=E)
    (fun _ u => probability_mono m.1 b u.1 u.2.1)
  rw [k] at y
  exact M.ext _ _ fun i => ⟨y i,fun z => (M.empty_spec i z).elim⟩

theorem rational_not_mem {A : M.obj} (c : M.mem A (NumberCuts M)) (b : ¬ cutHas A q) :
    M.sub A (RationalCut M q) := by
  intro x z
  have k := qCode_read (((numerical_cut_spec _).mp c).1 x z)
  have t : cutHas A (qRead M x) := by rwa [cutHas,k]
  rcases q_trichotomy (qRead M x) q with u|u|u
  · exact (rationalCut_spec _ _).mpr ⟨((numerical_cut_spec _).mp c).1 _ z,u⟩
  · exact (b ((numerical_cut_congr c u).mp t)).elim
  exact (b (numerical_cut_down c t u)).elim

theorem rational_nonzero (q : QPos M) : RationalCut M q ≠ M.empty := by
  intro h
  have y := (rationalCut_has q _).mpr (q_half_lt q)
  rw [cutHas,h] at y
  exact M.empty_spec _ y

def visits (M : Model.{u}) (G B μ : M.obj) (a : N M) (q : QPos M) (high : Bool) (x : Real M) :=
  ∀ n, ∃ k, n ≤ k ∧ (if high then cutHas (priceOn M G B μ a (observation M G B x) k) q
    else ¬ cutHas (priceOn M G B μ a (observation M G B x) k) q)

def oscillates (M : Model.{u}) (G B μ : M.obj) (a : N M) (q r : QPos M) (x : Real M) :=
  QLt q r ∧ visits M G B μ a q false x ∧ visits M G B μ a r true x

theorem oscillation_null (m : NativeFair M μ) (e : obstructs p G B)
    (b : M.mem E (ActualBorel M))
    (h : ∀ t, M.mem t E → oscillates M G B μ a q r (view M t)) :
    read M μ E = M.empty := by
  by_cases z : ∃ t, M.mem t E
  · obtain ⟨t,ht⟩ := z
    obtain ⟨k,_,y⟩ := (h _ ht).2.2 0
    have d := (h _ ht).1
    have price := prediction_spec m e a (atDepth M G B t k)
    have br : cutHas (CutOne M) r := price.2.2.1 _ y
    have l := rational_cut_below_positive (cutOne_mem M) (numerical_cut_down (cutOne_mem M) br d)
    have v : ¬ M.sub (RationalCut M r) (RationalCut M q) := fun g =>
      qLt_irrefl q ((rationalCut_has q q).mp (g _ ((rationalCut_has r q).mpr d)))
    apply crossing_null (a:=a) m e (rationalCut_mem q) (rationalCut_mem r) l (rational_nonzero _) v b
    · intro i u n
      obtain ⟨j,s,w⟩ := (h i u).2.1 n
      exact ⟨j,s,rational_not_mem (prediction_spec m e a _).1 w⟩
    intro i u n
    obtain ⟨j,s,w⟩ := (h i u).2.2 n
    exact ⟨j,s,rational_cut_below_positive (prediction_spec m e a _).1 w⟩
  have k : E = M.empty := M.ext _ _ fun i =>
    ⟨fun u => (z ⟨i,u⟩).elim,fun u => (M.empty_spec i u).elim⟩
  rw [k,m.1.2.1]

end IU881.Freeze
