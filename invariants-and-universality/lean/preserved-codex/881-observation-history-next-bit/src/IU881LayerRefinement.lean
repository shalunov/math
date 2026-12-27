import IU881BitIntegral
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

theorem doubled_grid (m i : N M) : gridCut (S m) (plus i i) = gridCut m i := by
  apply D.ind (r:=fun i => gridCut (S m) (plus i i) = gridCut m i) _ _ _ i
  · have j := Num.norm (V.root M)
    exact (gridV (Num.const _) (j.add j)).eq (gridV (Num.const _) j)
  · rw [p0,grid_zero,grid_zero]
  intro j ih
  rw [ps,sp,grid_step,grid_step,cut_add_assoc (grid_mem _ _) (mesh_mem _) (mesh_mem _),
    ih,mesh_half,grid_step]

theorem rail_positive (c : CutRails M W) (m i : N M) (x : Real M) :
    M.mem x.v (railUpper W m (S i)) ↔ ¬ M.sub (W x) (gridCut m (S i)) := by
  rw [rail_next c,grid_next]
  exact ⟨fun h s => qLt_irrefl _ ((rationalCut_has _ _).mp (s _ h)),
    fun h => Classical.byContradiction fun no => h (rational_not_mem (c.cut x) no)⟩

theorem doubled_upper (c : CutRails M W) (m i : N M) :
    railUpper W (S m) (plus i i) = railUpper W m i := by
  rcases casesN i with rfl|⟨j,rfl⟩
  · rw [p0,rail_start,rail_start]
  apply M.ext
  intro t
  by_cases h : M.mem t (IU882.C M)
  · obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp h
    have l := doubled_grid m (S j)
    rw [ps] at l
    rw [ps,rail_positive c,rail_positive c,l]
  exact iff_of_false
    (fun a => h (((actualBorel_spec _).mp (rail_upper c _ _)).1 _ a))
    (fun a => h (((actualBorel_spec _).mp (rail_upper c _ _)).1 _ a))

theorem split_rail (c : CutRails M W) (E : M.obj) (m i : N M) :
    railPiece W E m i =
      TapeUnion M (railPiece W E (S m) (plus i i)) (railPiece W E (S m) (S (plus i i))) ∧
    ∀ z, ¬ (M.mem z (railPiece W E (S m) (plus i i)) ∧
      M.mem z (railPiece W E (S m) (S (plus i i)))) := by
  constructor
  · apply M.ext
    intro z
    simp only [railPiece,tapeUnion_spec,tapeMeet_spec,clopenDiff_spec]
    rw [← doubled_upper c m i,← doubled_upper c m (S i),ps,sp]
    have a := rail_down c (S m) (plus i i) z
    have b := rail_down c (S m) (S (plus i i)) z
    tauto
  intro z v
  exact ((clopenDiff_spec _ _ _).mp ((tapeMeet_spec _ _ _).mp v.1).2).2
    ((clopenDiff_spec _ _ _).mp ((tapeMeet_spec _ _ _).mp v.2).2).1

theorem split_weight (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (m i : N M) : M.sub (railWeight W μ E m i)
      (CutAdd M (railWeight W μ E (S m) (plus i i)) (railWeight W μ E (S m) (S (plus i i)))) := by
  obtain ⟨k,j⟩ := split_rail c E m i
  have a := rail_piece c u (S m) (plus i i)
  have b := rail_piece c u (S m) (S (plus i i))
  have g := grid_mem m i
  have y := l.1.2 _ a
  have z := l.1.2 _ b
  have o := grid_mem (S m) (S (plus i i))
  have h : M.sub (gridCut m i) (gridCut (S m) (S (plus i i))) := by
    rw [grid_step,doubled_grid]
    exact cut_add_increasing g (mesh_mem _)
  unfold railWeight
  rw [k,law_add l a b j,cut_left_distrib g y z,doubled_grid]
  exact cut_add_mono (cutMul_mem g y) (cutMul_mem g z)
    (cutMul_mem g y) (cutMul_mem o z) (subId _) (mulRight g o z h)

theorem rail_refine (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) (m : N M) :
    M.sub (railSum W μ E m) (railSum W μ E (S m)) := by
  have p := rail_weights c l u m
  have q := rail_weights c l u (S m)
  have a := accSum p.1 p.2
  have b := accSum q.1 q.2
  let B := SumTo M (wordGraph M (railWeight W μ E (S m)))
  have z : Accumulates M (fun i => B (plus i i))
      (fun i => CutAdd M (railWeight W μ E (S m) (plus i i))
        (railWeight W μ E (S m) (S (plus i i)))) := by
    have j := Num.norm (V.root M)
    refine ⟨vSumTo (V.const _) (j.add j),fun _ => b.value _,
      fun _ => cutAdd_mem (b.term _) (b.term _),?_,?_⟩
    · rw [p0]; exact b.start
    intro i
    unfold B
    rw [ps,sp,b.step,b.step,cut_add_assoc (b.value _) (b.term _) (b.term _)]
  have y := accLe a z (split_weight c l u m) (pow m)
  unfold railSum pow
  rw [stretch_s]
  exact y

theorem rail_increasing (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) :
    Increasing M (wordGraph M (railSum W μ E)) := by
  intro i j h
  rw [(rail_sums c l u).2,(rail_sums c l u).2]
  revert h
  apply D.ind (r:=fun j => i ≤ j → M.sub (railSum W μ E i) (railSum W μ E j)) _ _ _ j
  · have t := Num.norm (V.root M)
    exact ((Num.const i).le t).imp (dsub (V.const _) (railSumV c μ E t))
  · rintro (rfl|v)
    · exact subId _
    exact (lt0 i v).elim
  intro k ih z
  rcases z with rfl|v
  · exact subId _
  exact subChain (ih (ltS.mp v)) (rail_refine c l u k)

end IU881.Freeze
