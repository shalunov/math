import IU881RailFinite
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

variable {J H : M.obj → M.obj}

theorem layers_acc (c : CutRails M W) (l : FiniteAdd M J)
    (u : M.mem E (ActualBorel M)) (m : N M) :
    Accumulates M (fun i => J (railFilled W E m i)) (fun i => J (railPiece W E m i)) := by
  have f (i) : M.mem (railFilled W E m i) (ActualBorel M) := borel_diff_two u (rail_upper c _ _)
  refine ⟨l.code (vClopenDiff (V.const E)
    (railUpperV c (Num.const m) (Num.norm (V.root M)))),fun i => l.value (f i),
    fun i => l.value (rail_piece c u _ _),?_,fun i => ?_⟩
  · have z : railFilled W E m 0 = M.empty := by
      rw [railFilled,rail_start]
      exact eqSub (fun t h => (((clopenDiff_spec _ _ _).mp h).2
        (((actualBorel_spec _).mp u).1 t ((clopenDiff_spec _ _ _).mp h).1)).elim) (subNil _)
    rw [z,l.start]
  rw [(rail_partition c E m i).1,l.add (f i) (rail_piece c u m i) (rail_partition c E m i).2]

theorem rail_mesh (c : UnitRail M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) (m : N M) :
    M.sub (railSum W μ E m) (railIntegral W μ E) ∧
    M.sub (railIntegral W μ E) (CutAdd M (railSum W μ E m) (CutMul M (mesh m) (read M μ E))) := by
  have p := layers_acc c.r (rail_finite c l) u m
  have q := rail_acc c.r l u m
  have v := accLe p (accAdd (railPartial c.r l u m) (accScale q (mesh_mem m))) (fun i => by
    rw [railWeight,← mulSum (grid_mem _ _) (mesh_mem m) (q.term i),← grid_step]
    exact (rail_between c l (rail_piece c.r u m i) (grid_mem m i) (grid_mem m (S i))
      (fun _ h => rail_round c.r m i h)).2) (pow m)
  rw [rail_complete c.r c.b] at v
  exact ⟨rail_part_le c.r l u m,v⟩

theorem rail_limit (c : UnitRail M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) :
    tendsToCut M (railSum W μ E) (railIntegral W μ E) :=
  (rail_convergence c.r l u (rail_cut c.r l u) (rail_mesh c l u)).1

theorem finite_pair (a : FiniteAdd M J) (b : FiniteAdd M H) :
    FiniteAdd M (fun E => CutAdd M (J E) (H E)) := by
  refine ⟨fun v => vCutOp false (a.code v) (b.code v),fun u => cutAdd_mem (a.value u) (b.value u),
    ?_,fun x y h => ?_⟩
  · rw [a.start,b.start,cut_add_zero (numerical_zero M)]
  rw [a.add x y h,b.add x y h,cut_add_rotate_four (a.value x) (a.value y) (b.value x) (b.value y)]

/-- A uniform error multiplied by the local mass sums back to the
same error multiplied by the total mass, independently of bin count. -/
theorem layers_bound (c : UnitRail M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (a : FiniteAdd M J) (b : FiniteAdd M H) (t : M.mem T (NumberCuts M)) (m : N M)
    (h : ∀ i, M.sub (J (railPiece W E m i))
      (CutAdd M (H (railPiece W E m i)) (CutMul M T (read M μ (railPiece W E m i))))) :
    M.sub (J E) (CutAdd M (H E) (CutMul M T (read M μ E))) := by
  have p := accLe (layers_acc c.r a u m)
    (accAdd (layers_acc c.r b u m) (accScale (rail_acc c.r l u m) t)) h (pow m)
  rwa [rail_complete c.r c.b] at p

theorem layers_close (c : UnitRail M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (a : FiniteAdd M J) (b : FiniteAdd M H) (t : M.mem T (NumberCuts M)) (m : N M)
    (h : ∀ i, closeCuts M (J (railPiece W E m i)) (H (railPiece W E m i))
      (CutMul M T (read M μ (railPiece W E m i)))) :
    closeCuts M (J E) (H E) (CutMul M T (read M μ E)) :=
  ⟨layers_bound c l u a b t m (fun i => (h i).1),layers_bound c l u b a t m (fun i => (h i).2)⟩

theorem rail_with_error (c : UnitRail M W) (g : UnitRail M P)
    (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) (t : M.mem T (NumberCuts M))
    (h : ∀ z : Real M, M.mem z.v E → M.sub (W z) (CutAdd M (P z) T)) :
    M.sub (railIntegral W μ E) (CutAdd M (railIntegral P μ E) T) := by
  have a := rail_finite c l
  have b := rail_finite g l
  have v := l.1.2 _ u
  apply mesh_close (a.value u) (cutAdd_mem (b.value u) t)
  intro m
  have k := mesh_mem m
  have r := cutAdd_mem t k
  have y := layers_bound g l u a b r m (fun i => by
    have x := rail_piece g.r u m i
    have s := grid_mem m i
    have q := grid_mem m (S i)
    have z := l.1.2 _ x
    have f := (rail_between g l x s q (fun _ w => rail_round g.r m i w)).1
    have e := (rail_between c l x (numerical_zero M) (cutAdd_mem s r) (fun z w => by
      refine ⟨subNil _,subChain (h z ((tapeMeet_spec _ _ _).mp w).1) ?_⟩
      have j := cut_add_mono (g.r.cut z) t q t (rail_round g.r m i w).2 (subId _)
      rw [grid_step,cut_add_assoc s k t,cutAdd_comm k t] at j
      exact j)).2
    rw [mulSum s r z] at e
    exact subChain e (cut_add_mono (cutMul_mem s z) (cutMul_mem r z) (b.value x)
      (cutMul_mem r z) f (subId _)))
  rw [cut_add_assoc (b.value u) t k]
  exact subChain y (cut_add_mono (b.value u) (cutMul_mem r v) (b.value u) r
    (subId _) (weakMul r v (l.2.2.1 _ u)))

end IU881.Freeze
