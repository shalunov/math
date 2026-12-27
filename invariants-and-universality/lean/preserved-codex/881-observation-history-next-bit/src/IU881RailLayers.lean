import IU881WeightedTest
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

variable {W : Real M → M.obj}

/-- Lower dyadic layers, with the same strict threshold convention as
upperBin. The simple sums below stop at the model-finite index pow m. -/
def railUpper (W : Real M → M.obj) (m i : N M) :=
  if i = 0 then IU882.C M else tapeSet M (fun y => cutHas (W y) (dyQ m (pred i)))

def railPiece (W : Real M → M.obj) (E : M.obj) (m i : N M) :=
  TapeMeet M E (ClopenDiff M (railUpper W m i) (railUpper W m (S i)))

def railWeight (W : Real M → M.obj) (μ E : M.obj) (m i : N M) :=
  CutMul M (gridCut m i) (read M μ (railPiece W E m i))

def railSum (W : Real M → M.obj) (μ E : M.obj) (m : N M) :=
  SumTo M (wordGraph M (railWeight W μ E m)) (pow m)

def railIntegral (W : Real M → M.obj) (μ E : M.obj) :=
  UnionValues M (wordGraph M (railSum W μ E))

theorem railUpperV (c : CutRails M W) (u : Num A i) (v : Num A j) :
    V A (fun t => railUpper W (i t) (j t)) :=
  V.ite (v.eq (Num.const 0)) (V.const _)
    (vcut (V.const _) ((dyV u v.pred).up.mem (c.code (RV.view (V.last _)))))

theorem railPieceV (c : CutRails M W) (E : M.obj) (u : Num A i) (v : Num A j) :
    V A (fun t => railPiece W E (i t) (j t)) :=
  vTapeMeet (V.const _) (vClopenDiff (railUpperV c u v) (railUpperV c u v.s))

theorem railWeightV (c : CutRails M W) (μ E : M.obj) (u : Num A i) (v : Num A j) :
    V A (fun t => railWeight W μ E (i t) (j t)) :=
  vCutOp true (gridV u v) ((V.const μ).rd (railPieceV c E u v))

theorem railSumV (c : CutRails M W) (μ E : M.obj) (u : Num A i) :
    V A (fun t => railSum W μ E (i t)) :=
  vSumTo (vgraph (V.const _) (railWeightV c μ E u.up (Num.norm (V.last _))))
    (stretchD (Num.const _) u)

theorem rail_start (W : Real M → M.obj) (m : N M) :
    railUpper W m 0 = IU882.C M := ite_eq_left rfl

theorem rail_upper (c : CutRails M W) (m i : N M) :
    M.mem (railUpper W m i) (ActualBorel M) := by
  unfold railUpper
  split
  · exact (actualBorel_sigma _).2.1
  exact c.test _

theorem rail_piece (c : CutRails M W) (u : M.mem E (ActualBorel M)) (m i : N M) :
    M.mem (railPiece W E m i) (ActualBorel M) :=
  borel_meet u (borel_diff_two (rail_upper c _ _) (rail_upper c _ _))

theorem rail_next (c : CutRails M W) (m i : N M) (x : Real M) :
    M.mem x.v (railUpper W m (S i)) ↔ cutHas (W x) (dyQ m i) := by
  rw [railUpper,ite_eq_right (sn i),pred_s,tapeSet_real (c.has _).code]

theorem rail_down (c : CutRails M W) (m i : N M) :
    M.sub (railUpper W m (S i)) (railUpper W m i) := by
  intro t h
  have l := ((actualBorel_spec _).mp (rail_upper c m (S i))).1 _ h
  obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp l
  rcases casesN i with rfl|⟨i,rfl⟩
  · rwa [rail_start]
  exact (rail_next c m i x).mpr
    (numerical_cut_down (c.cut x) ((rail_next c m (S i) x).mp h) (grid_lt m i))

theorem rail_end (c : CutRails M W) (s : ∀ x, M.sub (W x) (CutOne M)) (m : N M) :
    railUpper W m (pow m) = M.empty := by
  apply eqSub _ (subNil _)
  intro t h
  obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp (rail_upper c _ _)).1 _ h)
  have o := grid_top m
  rcases casesN (pow m) with v|⟨i,v⟩
  · exact (ne_of_lt (pow_pos m) v.symm).elim
  rw [v,grid_next] at o
  rw [v] at h
  have k : cutHas (CutOne M) (dyQ m i) := s x _ ((rail_next c _ _ _).mp h)
  rw [← o] at k
  exact (qLt_irrefl _ ((rationalCut_has _ _).mp k)).elim

theorem rail_round (c : CutRails M W) (m i : N M) (v : M.mem x.v (railPiece W E m i)) :
    M.sub (gridCut m i) (W x) ∧ M.sub (W x) (gridCut m (S i)) := by
  obtain ⟨u,t⟩ := (clopenDiff_spec _ _ _).mp ((tapeMeet_spec _ _ _).mp v).2
  constructor
  · rcases casesN i with rfl|⟨i,rfl⟩
    · rw [grid_zero]; exact subNil _
    rw [grid_next]
    exact rational_cut_below_positive (c.cut x) ((rail_next c _ _ _).mp u)
  rw [grid_next]
  exact rational_not_mem (c.cut x) (fun k => t ((rail_next c _ _ _).mpr k))

theorem rail_weights (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) (m : N M) :
    wordTable M (NumberCuts M) (railWeight W μ E m) :=
  word_table (railWeightV c μ E (Num.const m) (Num.norm (V.root M)))
    (fun i => cutMul_mem (grid_mem m i) (l.1.2 _ (rail_piece c u m i)))

theorem rail_sums (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) :
    wordTable M (NumberCuts M) (railSum W μ E) :=
  word_table (railSumV c μ E (Num.norm (V.root M)))
    (fun m => sumTo_mem (rail_weights c l u m).1 _)

theorem rail_integral_mem (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (t : M.obj) : M.mem t (railIntegral W μ E) ↔ ∃ m : N M, M.mem t (railSum W μ E m) :=
  (unionValues_spec _ _).trans (exists_congr fun i => by rw [(rail_sums c l u).2])

end IU881.Freeze
