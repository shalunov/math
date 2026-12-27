import IU881EventKernel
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

/-- Unit-bounded measurable cuts on the original tape. -/
structure UnitRail (M : Model.{u}) (W : Real M → M.obj) : Prop where
  r : CutRails M W
  b : ∀ z, M.sub (W z) (CutOne M)

theorem prob_finite_cut (l : BorelProbability M μ) : FiniteCutLaw M μ :=
  ⟨l.1,l.2.1,fun _ h => probability_cut_bounded l h,l.2.2.2⟩

theorem railPartial (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) (m : N M) :
    Accumulates M (SumTo M (wordGraph M (railWeight W μ E m))) (railWeight W μ E m) :=
  accSum (rail_weights c l u m).1 (rail_weights c l u m).2

theorem railSum_cut (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) (m : N M) :
    M.mem (railSum W μ E m) (NumberCuts M) := (railPartial c l u m).value _

theorem rail_cut (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) :
    M.mem (railIntegral W μ E) (NumberCuts M) :=
  lowerCut_union (G:=wordGraph M (railSum W μ E)) (fun i => (rail_sums c l u).1.2 _ i.ok)

theorem rail_le (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (h : ∀ m, M.sub (railSum W μ E m) X) : M.sub (railIntegral W μ E) X := by
  intro t v
  obtain ⟨m,w⟩ := (rail_integral_mem c l u t).mp v
  exact h m _ w

theorem rail_part_le (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (m : N M) : M.sub (railSum W μ E m) (railIntegral W μ E) :=
  fun _ h => (rail_integral_mem c l u _).mpr ⟨m,h⟩

/-- On a set carrying a common lower or upper bound, compare the actual
finite layers with the mass of that set multiplied by the bound. -/
theorem railSum_between (c : UnitRail M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (m : N M) (a : M.mem L (NumberCuts M)) (b : M.mem R (NumberCuts M))
    (h : ∀ z : Real M, M.mem z.v E → M.sub L (W z) ∧ M.sub (W z) R) :
    M.sub (CutMul M L (read M μ E)) (CutAdd M (railSum W μ E m) (CutMul M (mesh m) (read M μ E))) ∧
    M.sub (railSum W μ E m) (CutMul M R (read M μ E)) := by
  have s := rail_acc c.r l u m
  have p := railPartial c.r l u m
  have k := mesh_mem m
  have step (i) :
      M.sub (CutMul M L (read M μ (railPiece W E m i)))
        (CutAdd M (railWeight W μ E m i) (CutMul M (mesh m) (read M μ (railPiece W E m i)))) ∧
      M.sub (railWeight W μ E m i) (CutMul M R (read M μ (railPiece W E m i))) := by
    by_cases v : ∃ t, M.mem t (railPiece W E m i)
    · obtain ⟨t,ht⟩ := v
      have e := ((tapeMeet_spec _ _ _).mp ht).1
      obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp u).1 _ e)
      have f := rail_round c.r m i ht
      rw [grid_step] at f
      have g := grid_mem m i
      rw [railWeight,← mulSum g k (s.term i)]
      exact ⟨mulRight a (cutAdd_mem g k) (s.term i) (subChain (h z e).1 f.2),
        mulRight g b (s.term i) (subChain f.1 (h z e).2)⟩
    have eq : railPiece W E m i = M.empty :=
      eqSub (fun t w => (v ⟨t,w⟩).elim) (subNil _)
    rw [railWeight,eq,l.2.1,cut_mul_zero a,cut_mul_zero (grid_mem _ _)]
    exact ⟨subNil _,subNil _⟩
  have lo := accLe (accScale s a) (accAdd p (accScale s k)) (fun i => (step i).1) (pow m)
  have hi := accLe p (accScale s b) (fun i => (step i).2) (pow m)
  rw [rail_complete c.r c.b] at lo hi
  exact ⟨lo,hi⟩

theorem rail_between (c : UnitRail M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (a : M.mem L (NumberCuts M)) (b : M.mem R (NumberCuts M))
    (h : ∀ z : Real M, M.mem z.v E → M.sub L (W z) ∧ M.sub (W z) R) :
    M.sub (CutMul M L (read M μ E)) (railIntegral W μ E) ∧
    M.sub (railIntegral W μ E) (CutMul M R (read M μ E)) := by
  have v := l.1.2 _ u
  have p := rail_cut c.r l u
  refine ⟨mesh_close (cutMul_mem a v) p (fun m => ?_),
    rail_le c.r l u (fun m => (railSum_between c l u m a b h).2)⟩
  have k := mesh_mem m
  exact subChain (railSum_between c l u m a b h).1
    (cut_add_mono (railSum_cut c.r l u m) (cutMul_mem k v) p k
      (rail_part_le c.r l u m) (weakMul k v (l.2.2.1 _ u)))

theorem rail_dom (c : UnitRail M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) :
    M.sub (railIntegral W μ E) (read M μ E) := by
  have b := (rail_between c l u (numerical_zero M) (cutOne_mem M)
    (fun z _ => ⟨subNil _,c.b z⟩)).2
  rwa [unitMul (l.1.2 _ u)] at b

end IU881.Freeze
