import IU881CutSums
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
variable (d : PriceData M)

def binWeight (m : N M) (X : M.obj) (i : N M) :=
  CutMul M (gridCut m i) (read M d.μ (piece d X m i))

def dyadicSum (m : N M) (X : M.obj) :=
  SumTo M (wordGraph M (binWeight d m X)) (pow m)

theorem binWeightV (b : Num A i) (v : V A f) (c : Num A j) :
    V A (fun t => binWeight d (i t) (f t) (j t)) :=
  vCutOp true (gridV b c) ((V.const d.μ).rd (pieceV d v b c))

theorem dyadicV (b : Num A i) (v : V A f) : V A (fun t => dyadicSum d (i t) (f t)) :=
  vSumTo (vgraph (V.const _) (binWeightV d b.up v.up (Num.norm (V.last A))))
    (stretchD (Num.const _) b)

theorem bin_table (m : N M) (x : M.mem X (ActualBorel M)) :
    wordTable M (NumberCuts M) (binWeight d m X) :=
  word_table (binWeightV d (Num.const m) (V.const X) (Num.norm (V.root M)))
    (fun _ => cutMul_mem (grid_mem _ _) (d.m.1.1.2 _ (piece_borel d x _ _)))

theorem bin_acc (m : N M) (x : M.mem X (ActualBorel M)) :
    Accumulates M (SumTo M (wordGraph M (binWeight d m X))) (binWeight d m X) :=
  accSum (bin_table d m x).1 (bin_table d m x).2

theorem dyadic_cut (m : N M) (x : M.mem X (ActualBorel M)) :
    M.mem (dyadicSum d m X) (NumberCuts M) := (bin_acc d m x).value _

theorem piece_inside (X : M.obj) (m i : N M) : M.sub (piece d X m i) X :=
  fun _ h => ((tapeMeet_spec _ _ _).mp h).1

theorem dyadic_add (m : N M) (x : M.mem X (ActualBorel M)) (y : M.mem Y (ActualBorel M))
    (h : ∀ t, ¬ (M.mem t X ∧ M.mem t Y)) :
    dyadicSum d m (TapeUnion M X Y) = CutAdd M (dyadicSum d m X) (dyadicSum d m Y) := by
  apply accEq (bin_acc d m (borel_union_two x y)) (accAdd (bin_acc d m x) (bin_acc d m y)) _ (pow m)
  intro i
  have u : piece d (TapeUnion M X Y) m i = TapeUnion M (piece d X m i) (piece d Y m i) := by
    apply M.ext
    intro t
    simp only [piece,tapeMeet_spec,tapeUnion_spec]
    exact or_and_right
  have b := piece_borel d x m i
  have c := piece_borel d y m i
  have t := probability_add_two d.m.1 b c (fun j v => h j
    ⟨piece_inside d _ _ _ _ v.1,piece_inside d _ _ _ _ v.2⟩)
  rw [binWeight,binWeight,binWeight,u,t,cut_left_distrib (grid_mem _ _) (d.m.1.1.2 _ b) (d.m.1.1.2 _ c)]

theorem dyadic_upper (m : N M) (x : M.mem X (ActualBorel M)) (t : M.mem T (NumberCuts M))
    (h : ∀ z, M.mem z X → M.sub (rawPrice d z) T) :
    M.sub (dyadicSum d m X) (CutMul M T (read M d.μ X)) := by
  have s := bins_acc d (law_finite (fair_law d.m)) x m
  have l (i : N M) : M.sub (binWeight d m X i) (CutMul M T (read M d.μ (piece d X m i))) := by
    by_cases a : ∃ z, M.mem z (piece d X m i)
    · obtain ⟨z,v⟩ := a
      obtain ⟨u,r⟩ := (tapeMeet_spec _ _ _).mp v
      exact mulRight (grid_mem _ _) t (s.term i) (subChain (bin_round d m i r).1 (h z u))
    have k : piece d X m i = M.empty := eqSub (fun j v => (a ⟨j,v⟩).elim) (subNil _)
    rw [binWeight,k,d.m.1.2.1,cut_mul_zero (grid_mem _ _)]
    exact subNil _
  have v := accLe (bin_acc d m x) (accScale s t) l (pow m)
  rw [filled_end] at v
  exact v

theorem dyadic_dom (m : N M) (x : M.mem X (ActualBorel M)) :
    M.sub (dyadicSum d m X) (read M d.μ X) := by
  have t := dyadic_upper d m x (cutOne_mem M) (fun z _ => rawBound d z)
  rwa [unitMul (d.m.1.1.2 _ x)] at t

theorem dyadic_finite (m : N M) : FiniteAdd M (dyadicSum d m) := by
  refine ⟨fun h => dyadicV d (Num.const m) h,dyadic_cut d m,?_,dyadic_add d m⟩
  have h := dyadic_dom d m (borel_empty M)
  rw [d.m.1.2.1] at h
  exact eqSub h (subNil _)

theorem dyadic_lower (m : N M) (x : M.mem X (ActualBorel M)) (t : M.mem T (NumberCuts M))
    (u : M.mem U (NumberCuts M)) (h : ∀ z, M.mem z X → M.sub T (CutAdd M (rawPrice d z) U)) :
    M.sub (CutMul M T (read M d.μ X))
      (CutAdd M (dyadicSum d m X) (CutMul M (CutAdd M (mesh m) U) (read M d.μ X))) := by
  have s := bins_acc d (law_finite (fair_law d.m)) x m
  have b := cutAdd_mem (mesh_mem m) u
  have l (i : N M) : M.sub (CutMul M T (read M d.μ (piece d X m i)))
      (CutAdd M (binWeight d m X i) (CutMul M (CutAdd M (mesh m) U) (read M d.μ (piece d X m i)))) := by
    by_cases a : ∃ z, M.mem z (piece d X m i)
    · obtain ⟨z,v⟩ := a
      obtain ⟨c,r⟩ := (tapeMeet_spec _ _ _).mp v
      have g := grid_mem m i
      have k := subChain (h z c) (cut_add_mono (rawCut d z) u (cutAdd_mem g (mesh_mem _)) u
        (bin_round d m i r).2 (subId _))
      rw [cut_add_assoc g (mesh_mem m) u] at k
      rw [binWeight,← mulSum g b (s.term i)]
      exact mulRight t (cutAdd_mem g b) (s.term i) k
    have k : piece d X m i = M.empty := eqSub (fun j v => (a ⟨j,v⟩).elim) (subNil _)
    rw [k,d.m.1.2.1,cut_mul_zero t]
    exact subNil _
  have v := accLe (accScale s t) (accAdd (bin_acc d m x) (accScale s b)) l (pow m)
  rw [filled_end] at v
  exact v

theorem dyadic_compare (m n : N M) (x : M.mem X (ActualBorel M)) :
    M.sub (dyadicSum d m X) (CutAdd M (dyadicSum d n X) (CutMul M (mesh n) (read M d.μ X))) := by
  have s := bins_acc d (law_finite (fair_law d.m)) x m
  have y := bins_acc d (dyadic_finite d n) x m
  have l (i : N M) : M.sub (binWeight d m X i)
      (CutAdd M (dyadicSum d n (piece d X m i)) (CutMul M (mesh n) (read M d.μ (piece d X m i)))) := by
    have b := dyadic_lower d n (piece_borel d x m i) (grid_mem m i) (numerical_zero M) (by
      intro z v
      rw [cut_add_zero (rawCut d z)]
      exact (bin_round d m i ((tapeMeet_spec _ _ _).mp v).2).1)
    rw [cut_add_zero (mesh_mem n)] at b
    exact b
  have v := accLe (bin_acc d m x) (accAdd y (accScale s (mesh_mem n))) l (pow m)
  rw [filled_end] at v
  exact v
end IU881.Freeze
