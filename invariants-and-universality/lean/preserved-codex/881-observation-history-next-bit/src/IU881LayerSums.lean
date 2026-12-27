import IU881RailLayers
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

variable {W : Real M → M.obj} {s t r v : N M → M.obj}

theorem grid_le_one {i' : N M} (m : N M) (u : i' ≤ pow m) : M.sub (gridCut m i') (CutOne M) := by
  rcases u with h|h
  · rw [h,grid_top]; exact subId _
  rcases casesN i' with rfl|⟨j,rfl⟩
  · rw [grid_zero]; exact subNil _
  rw [grid_next]
  apply rat_mono (r:=qOne M)
  change IU862.Native.Arithmetic.times (S j) 1 < IU862.Native.Arithmetic.times 1 (pow m)
  rwa [mul_one,one_mul]

theorem acc_prefix (a : Accumulates M s t) (b : Accumulates M r v)
    (k : N M) (h : ∀ i, i < k → M.sub (t i) (v i)) : M.sub (s k) (r k) := by
  suffices w : ∀ n, n ≤ k → M.sub (s n) (r n) from w _ (refl k)
  intro n
  apply D.ind (r:=fun i => i ≤ k → M.sub (s i) (r i)) _ _ _ n
  · exact ((Num.norm (V.root M)).le (Num.const k)).imp (dsub a.code b.code)
  · intro _
    rw [a.start]
    exact subNil _
  intro i ih u
  rw [a.step,b.step]
  exact cut_add_mono (a.value i) (a.term i) (b.value i) (b.term i)
    (ih (ll (Or.inr (next i)) u)) (h i (Sle.mp u))

def railFilled (W : Real M → M.obj) (E : M.obj) (m i : N M) :=
  ClopenDiff M E (railUpper W m i)

theorem rail_complete (c : CutRails M W) (s : ∀ x, M.sub (W x) (CutOne M)) (E : M.obj) (m : N M) :
    railFilled W E m (pow m) = E := by
  rw [railFilled,rail_end c s]
  exact M.ext _ _ fun t => (clopenDiff_spec _ _ t).trans (and_iff_left (M.empty_spec _))

theorem rail_partition (c : CutRails M W) (E : M.obj) (m i : N M) :
    railFilled W E m (S i) = TapeUnion M (railFilled W E m i) (railPiece W E m i) ∧
      ∀ z, ¬ (M.mem z (railFilled W E m i) ∧ M.mem z (railPiece W E m i)) := by
  constructor
  · apply M.ext
    intro z
    simp only [railFilled,railPiece,tapeMeet_spec,tapeUnion_spec,clopenDiff_spec]
    have k := rail_down c m i z
    tauto
  exact fun z u => ((clopenDiff_spec _ _ _).mp u.1).2
    ((clopenDiff_spec _ _ _).mp ((tapeMeet_spec _ _ _).mp u.2).2).1

theorem rail_acc (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M)) (m : N M) :
    Accumulates M (fun i => read M μ (railFilled W E m i))
      (fun i => read M μ (railPiece W E m i)) := by
  have f (i) : M.mem (railFilled W E m i) (ActualBorel M) := borel_diff_two u (rail_upper c _ _)
  refine ⟨(V.const μ).rd (vClopenDiff (V.const E)
    (railUpperV c (Num.const m) (Num.norm (V.root M)))),fun i => l.1.2 _ (f i),
    fun i => l.1.2 _ (rail_piece c u _ _),?_,fun i => ?_⟩
  · have z : railFilled W E m 0 = M.empty := by
      rw [railFilled,rail_start]
      exact eqSub (fun t h => (((clopenDiff_spec _ _ _).mp h).2
        (((actualBorel_spec _).mp u).1 t ((clopenDiff_spec _ _ _).mp h).1)).elim) (subNil _)
    rw [z,l.2.1]
  rw [(rail_partition c E m i).1,law_add l (f i) (rail_piece c u m i) (rail_partition c E m i).2]

theorem rail_sum_bounds (c : CutRails M W) (s : ∀ x, M.sub (W x) (CutOne M))
    (l : FiniteCutLaw M μ) (k : FiniteCutLaw M ν) (u : M.mem E (ActualBorel M)) (m : N M)
    (h : ∀ i, i < pow m →
      M.sub (railWeight W μ E m i) (read M ν (railPiece W E m i)) ∧
      M.sub (read M ν (railPiece W E m i)) (CutMul M (gridCut m (S i)) (read M μ (railPiece W E m i)))) :
    M.sub (railSum W μ E m) (read M ν E) ∧
    M.sub (read M ν E) (CutAdd M (railSum W μ E m) (CutMul M (mesh m) (read M μ E))) := by
  have p := rail_acc c l u m
  have q := rail_acc c k u m
  have r := rail_weights c l u m
  have g := accSum r.1 r.2
  have lower := acc_prefix g q (pow m) (fun i v => (h i v).1)
  have upper := acc_prefix q (accAdd g (accScale p (mesh_mem m))) (pow m) (fun i v => by
    rw [railWeight,← mulSum (grid_mem _ _) (mesh_mem _) (p.term _),← grid_step]
    exact (h i v).2)
  rw [rail_complete c s] at lower upper
  exact ⟨lower,upper⟩

end IU881.Freeze
