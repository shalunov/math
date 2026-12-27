import IU881PriceBins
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

/-- Internal partial sums with the summand kept explicit. -/
structure Accumulates (M : Model.{u}) (s t : N M → M.obj) : Prop where
  code : V (base M) (fun x => s (asN M x))
  value : ∀ i, M.mem (s i) (NumberCuts M)
  term : ∀ i, M.mem (t i) (NumberCuts M)
  start : s 0 = M.empty
  step : ∀ i, s (S i) = CutAdd M (s i) (t i)

variable {s t r u : N M → M.obj}

theorem accSum (g : Maps M M.omega (NumberCuts M) F)
    (h : ∀ i : N M, read M F i.v = t i) : Accumulates M (SumTo M F) t := by
  refine ⟨vSumTo (V.const F) (Num.norm (V.root M)),sumTo_mem g,fun i => ?_,sumTo_zero g,fun i => ?_⟩
  · rw [← h]; exact g.2 _ i.ok
  rw [sumTo_succ g,h]

theorem accAdd (a : Accumulates M s t) (b : Accumulates M r u) :
    Accumulates M (fun i => CutAdd M (s i) (r i)) (fun i => CutAdd M (t i) (u i)) := by
  refine ⟨vCutOp false a.code b.code,fun i => cutAdd_mem (a.value _) (b.value _),
    fun i => cutAdd_mem (a.term _) (b.term _),?_,fun i => ?_⟩
  · rw [a.start,b.start,cut_add_zero (numerical_zero M)]
  rw [a.step,b.step,cut_add_rotate_four (a.value _) (a.term _) (b.value _) (b.term _)]

theorem accScale (a : Accumulates M s t) (x : M.mem X (NumberCuts M)) :
    Accumulates M (fun i => CutMul M X (s i)) (fun i => CutMul M X (t i)) := by
  refine ⟨vCutOp true (V.const _) a.code,fun i => cutMul_mem x (a.value _),
    fun i => cutMul_mem x (a.term _),?_,fun i => ?_⟩
  · rw [a.start,cut_mul_zero x]
  rw [a.step,cut_left_distrib x (a.value _) (a.term _)]

theorem accLe (a : Accumulates M s t) (b : Accumulates M r u)
    (h : ∀ i, M.sub (t i) (u i)) (k : N M) : M.sub (s k) (r k) := by
  apply D.ind (r:=fun i => M.sub (s i) (r i)) (dsub a.code b.code) _ _ k
  · rw [a.start]; exact subNil _
  intro i ih
  rw [a.step,b.step]
  exact cut_add_mono (a.value i) (a.term i) (b.value i) (b.term i) ih (h i)

theorem accEq (a : Accumulates M s t) (b : Accumulates M r u)
    (h : ∀ i, t i = u i) (k : N M) : s k = r k :=
  eqSub (accLe a b (fun i => by rw [h]; exact subId _) k)
    (accLe b a (fun i => by rw [h]; exact subId _) k)

/-- Definable finite additivity on actual tape sets. -/
structure FiniteAdd (M : Model.{u}) (W : M.obj → M.obj) : Prop where
  code : ∀ {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj}, V A f → V A (fun t => W (f t))
  value : ∀ {X}, M.mem X (ActualBorel M) → M.mem (W X) (NumberCuts M)
  start : W M.empty = M.empty
  add : ∀ {X Y}, M.mem X (ActualBorel M) → M.mem Y (ActualBorel M) →
    (∀ t, ¬ (M.mem t X ∧ M.mem t Y)) → W (TapeUnion M X Y) = CutAdd M (W X) (W Y)

theorem law_finite (m : FiniteCutLaw M μ) : FiniteAdd M (read M μ) :=
  ⟨fun h => (V.const μ).rd h,fun b => m.1.2 _ b,m.2.1,law_add m⟩

variable {W : M.obj → M.obj}

theorem bins_acc (h : FiniteAdd M W) (x : M.mem X (ActualBorel M)) (m : N M) :
    Accumulates M (fun i => W (filled d X m i)) (fun i => W (piece d X m i)) := by
  refine ⟨h.code (filledV d (V.const X) (Num.const m) (Num.norm (V.root M))),
    fun i => h.value (filled_borel d x m i),fun i => h.value (piece_borel d x m i),?_,fun i => ?_⟩
  · rw [filled_zero d x,h.start]
  rw [(bin_partition d X m i).1,h.add (filled_borel d x m i) (piece_borel d x m i)
    (bin_partition d X m i).2]

theorem finite_split (h : FiniteAdd M W) (x : M.mem X (ActualBorel M))
    (y : M.mem Y (ActualBorel M)) (b : M.sub Y X) :
    W X = CutAdd M (W (ClopenDiff M X Y)) (W Y) := by
  have u := h.add (borel_diff_two x y) y (disjoint_diff _ _)
  rwa [split_diff b] at u

theorem finite_mono (h : FiniteAdd M W) (x : M.mem X (ActualBorel M))
    (y : M.mem Y (ActualBorel M)) (b : M.sub Y X) : M.sub (W Y) (W X) := by
  rw [finite_split h x y b,cutAdd_comm (h.value (borel_diff_two x y)) (h.value y)]
  exact cut_add_increasing (h.value y) (h.value (borel_diff_two x y))
end IU881.Freeze
