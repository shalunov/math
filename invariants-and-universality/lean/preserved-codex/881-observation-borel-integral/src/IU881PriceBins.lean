import IU881DyadicCuts
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}

/-- Bundled original parameters for one fixed input cylinder. -/
structure PriceData (M : Model.{u}) where
  G : M.obj
  B : M.obj
  μ : M.obj
  a : N M
  p : Real M
  m : NativeFair M μ
  e : obstructs p G B

variable (d : PriceData M)

def rawPrice (t : M.obj) :=
  limitPrice M d.G d.B d.μ d.a (observation M d.G d.B (view M t))

theorem rawCut (t : M.obj) : M.mem (rawPrice d t) (NumberCuts M) := limit_cut _ _ _ _ _
theorem rawBound (t : M.obj) : M.sub (rawPrice d t) (CutOne M) := limit_bound d.m d.e _ _

def upperBin (m i : N M) :=
  if i = 0 then IU882.C M else cut M (IU882.C M)
    (fun t => cutHas (rawPrice d t) (dyQ m (pred i)))

theorem upperV (b : Num A i) (c : Num A j) : V A (fun t => upperBin d (i t) (j t)) :=
  V.ite (c.eq (Num.const 0)) (V.const _)
    (vcut (V.const _) ((dyV b c.pred).up.mem
      (limitPriceV d.G d.B d.μ (Num.const _) (observationV _ _ (RV.view (V.last A))))))

theorem upper_start (m : N M) : upperBin d m 0 = IU882.C M := ite_eq_left rfl

theorem upper_next (m i : N M) (t : M.obj) :
    M.mem t (upperBin d m (S i)) ↔ M.mem t (IU882.C M) ∧ cutHas (rawPrice d t) (dyQ m i) := by
  rw [upperBin,ite_eq_right (sn i),pred_s]
  exact mem_cut _ ((V.const _).mem (limitPriceV d.G d.B d.μ (Num.const _)
    (observationV _ _ (RV.view (V.root M))))) _

theorem upper_borel (m i : N M) : M.mem (upperBin d m i) (ActualBorel M) := by
  unfold upperBin; split
  · exact (actualBorel_sigma M).2.1
  exact limit_price_borel d.e d.μ d.a true _

theorem upper_end (m : N M) : upperBin d m (pow m) = M.empty := by
  rcases casesN (pow m) with u|⟨i,u⟩
  · exact (ne_of_lt (pow_pos m) u.symm).elim
  have t := grid_top m
  rw [u,grid_next] at t
  rw [u]
  apply M.ext
  intro x
  rw [upper_next]
  refine iff_of_false (fun h => ?_) (M.empty_spec _)
  have k : cutHas (CutOne M) (dyQ m i) := rawBound d x _ h.2
  rw [← t] at k
  exact qLt_irrefl _ ((rationalCut_has _ _).mp k)

theorem upper_down (m i : N M) : M.sub (upperBin d m (S i)) (upperBin d m i) := by
  intro t h
  obtain ⟨v,b⟩ := (upper_next d m i t).mp h
  rcases casesN i with rfl|⟨j,rfl⟩
  · rwa [upper_start]
  exact (upper_next _ _ _ _).mpr ⟨v,numerical_cut_down (rawCut d t) b (grid_lt m j)⟩

def priceBin (m i : N M) := ClopenDiff M (upperBin d m i) (upperBin d m (S i))
def piece (X : M.obj) (m i : N M) := TapeMeet M X (priceBin d m i)
def filled (X : M.obj) (m i : N M) := ClopenDiff M X (upperBin d m i)

theorem binV (b : Num A i) (c : Num A j) : V A (fun t => priceBin d (i t) (j t)) :=
  vClopenDiff (upperV d b c) (upperV d b c.s)

theorem pieceV (x : V A f) (b : Num A i) (c : Num A j) :
    V A (fun t => piece d (f t) (i t) (j t)) :=
  vTapeMeet x (binV d b c)

theorem filledV (x : V A f) (b : Num A i) (c : Num A j) :
    V A (fun t => filled d (f t) (i t) (j t)) :=
  vClopenDiff x (upperV d b c)

theorem piece_borel (x : M.mem X (ActualBorel M)) (m i : N M) :
    M.mem (piece d X m i) (ActualBorel M) :=
  borel_meet x (borel_diff_two (upper_borel d _ _) (upper_borel d _ _))

theorem filled_borel (x : M.mem X (ActualBorel M)) (m i : N M) :
    M.mem (filled d X m i) (ActualBorel M) := borel_diff_two x (upper_borel d _ _)

theorem filled_zero (x : M.mem X (ActualBorel M)) (m : N M) : filled d X m 0 = M.empty := by
  rw [filled,upper_start]
  apply M.ext
  intro t
  rw [clopenDiff_spec]
  exact iff_of_false (fun h => h.2 (((actualBorel_spec _).mp x).1 _ h.1)) (M.empty_spec _)

theorem filled_end (X : M.obj) (m : N M) : filled d X m (pow m) = X := by
  rw [filled,upper_end]
  exact M.ext _ _ fun t => (clopenDiff_spec _ _ t).trans (and_iff_left (M.empty_spec _))

theorem bin_partition (X : M.obj) (m i : N M) :
    filled d X m (S i) = TapeUnion M (filled d X m i) (piece d X m i) ∧
    ∀ t, ¬ (M.mem t (filled d X m i) ∧ M.mem t (piece d X m i)) := by
  constructor
  · apply M.ext
    intro t
    simp only [filled,piece,priceBin,tapeUnion_spec,tapeMeet_spec,clopenDiff_spec]
    constructor
    · rintro ⟨u,h⟩
      exact (Classical.em (M.mem t (upperBin d m i))).elim (fun a => .inr ⟨u,a,h⟩) (fun a => .inl ⟨u,a⟩)
    rintro (⟨u,h⟩|⟨u,_,h⟩)
    · exact ⟨u,fun k => h (upper_down d m i _ k)⟩
    exact ⟨u,h⟩
  exact fun t b => ((clopenDiff_spec _ _ _).mp b.1).2
    ((clopenDiff_spec _ _ _).mp ((tapeMeet_spec _ _ _).mp b.2).2).1

theorem bin_round (m i : N M) {t : M.obj} (h : M.mem t (priceBin d m i)) :
    M.sub (gridCut m i) (rawPrice d t) ∧
    M.sub (rawPrice d t) (CutAdd M (gridCut m i) (mesh m)) := by
  obtain ⟨u,v⟩ := (clopenDiff_spec _ _ _).mp h
  constructor
  · rcases casesN i with rfl|⟨j,rfl⟩
    · rw [grid_zero]; exact subNil _
    rw [grid_next]
    exact rational_cut_below_positive (rawCut d t) ((upper_next d m j t).mp u).2
  rw [← grid_step,grid_next]
  exact rational_not_mem (rawCut d t) (fun k => v ((upper_next d m i t).mpr
    ⟨((actualBorel_spec _).mp (upper_borel d m i)).1 _ u,k⟩))
end IU881.Freeze
