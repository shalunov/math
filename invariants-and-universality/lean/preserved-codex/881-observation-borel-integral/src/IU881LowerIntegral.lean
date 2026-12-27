import IU881DyadicSum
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

def levelsOf (X : M.obj) := wordGraph M (fun n => dyadicSum d n X)
def lowerIntegral (X : M.obj) := UnionValues M (levelsOf d X)

theorem levels_table (x : M.mem X (ActualBorel M)) :
    wordTable M (NumberCuts M) (fun n => dyadicSum d n X) :=
  word_table (dyadicV d (Num.norm (V.root M)) (V.const X)) (fun n => dyadic_cut d n x)

theorem integralV (v : V A f) : V A (fun t => lowerIntegral d (f t)) := by
  have z : V A (fun t => levelsOf d (f t)) :=
    vgraph (V.const _) (dyadicV d (Num.norm (V.last _)) v.up)
  apply V.spec (r:=fun t R => ∀ x, M.mem x R ↔ ∃ i : N M, M.mem x (read M (levelsOf d (f t)) i.v))
  · apply D.all
    have x := V.last A.up
    apply D.iff (x.mem (V.last A).up)
    apply D.exN
    exact x.up.mem (z.up.up.up.rd (Num.norm (V.last A.up.up)).v)
  exact fun _ _ => ⟨fun h => M.ext _ _ (fun t => (h t).trans (unionValues_spec _ _).symm),
    by rintro rfl; exact unionValues_spec _⟩

theorem integral_cut (x : M.mem X (ActualBorel M)) :
    M.mem (lowerIntegral d X) (NumberCuts M) :=
  lowerCut_union (G:=levelsOf d X) (fun i => (levels_table d x).1.2 _ i.ok)

theorem integral_spec (x : M.mem X (ActualBorel M)) (t : M.obj) :
    M.mem t (lowerIntegral d X) ↔ ∃ n, M.mem t (dyadicSum d n X) :=
  (unionValues_spec (levelsOf d X) t).trans (exists_congr fun n => by
    rw [levelsOf,(levels_table d x).2])

theorem dyadic_le (x : M.mem X (ActualBorel M)) (n : N M) :
    M.sub (dyadicSum d n X) (lowerIntegral d X) :=
  fun t h => (integral_spec d x t).mpr ⟨n,h⟩

theorem integral_le (x : M.mem X (ActualBorel M))
    (h : ∀ n, M.sub (dyadicSum d n X) Y) : M.sub (lowerIntegral d X) Y := by
  intro t v
  obtain ⟨n,k⟩ := (integral_spec d x t).mp v
  exact h n t k

theorem integral_dom (x : M.mem X (ActualBorel M)) :
    M.sub (lowerIntegral d X) (read M d.μ X) :=
  integral_le d x (fun i => dyadic_dom d i x)

theorem integral_close (x : M.mem X (ActualBorel M)) (n : N M) :
    M.sub (lowerIntegral d X) (CutAdd M (dyadicSum d n X) (mesh n)) := by
  have s := d.m.1.1.2 _ x
  have b := mesh_mem n
  exact integral_le d x (fun i => subChain (dyadic_compare d i n x)
    (cut_add_mono (dyadic_cut d n x) (cutMul_mem b s) (dyadic_cut d n x) b (subId _)
      (weakMul b s (probability_cut_bounded d.m.1 x))))

theorem integral_finite : FiniteAdd M (lowerIntegral d) := by
  refine ⟨fun v => integralV d v,integral_cut d,?_,?_⟩
  · have t := integral_dom d (borel_empty M)
    rw [d.m.1.2.1] at t
    exact eqSub t (subNil _)
  intro X Y x y h
  have u := borel_union_two x y
  have b := integral_cut d x
  have c := integral_cut d y
  apply eqSub
  · apply integral_le d u
    intro i
    rw [dyadic_add d i x y h]
    exact cut_add_mono (dyadic_cut d i x) (dyadic_cut d i y) b c (dyadic_le d x i) (dyadic_le d y i)
  apply mesh_close (cutAdd_mem b c) (integral_cut d u)
  intro i
  have z := mesh_mem (S i)
  have k := dyadic_cut d (S i) x
  have l := dyadic_cut d (S i) y
  have t := cut_add_mono b c (cutAdd_mem k z) (cutAdd_mem l z)
    (integral_close d x (S i)) (integral_close d y (S i))
  rw [cut_add_rotate_four k z l z,mesh_half,← dyadic_add d _ x y h] at t
  exact subChain t (cut_add_mono (dyadic_cut d _ u) (mesh_mem i) (integral_cut d u) (mesh_mem i)
    (dyadic_le d u _) (subId _))

theorem integral_upper (x : M.mem X (ActualBorel M)) (t : M.mem T (NumberCuts M))
    (h : ∀ z, M.mem z X → M.sub (rawPrice d z) T) :
    M.sub (lowerIntegral d X) (CutMul M T (read M d.μ X)) :=
  integral_le d x (fun n => dyadic_upper d n x t h)

theorem integral_lower (x : M.mem X (ActualBorel M)) (t : M.mem T (NumberCuts M))
    (u : M.mem U (NumberCuts M)) (h : ∀ z, M.mem z X → M.sub T (CutAdd M (rawPrice d z) U)) :
    M.sub (CutMul M T (read M d.μ X)) (CutAdd M (lowerIntegral d X) (CutMul M U (read M d.μ X))) := by
  have b := d.m.1.1.2 _ x
  have c := integral_cut d x
  apply mesh_close (cutMul_mem t b) (cutAdd_mem c (cutMul_mem u b))
  intro n
  have a := mesh_mem n
  have l := dyadic_lower d n x t u h
  rw [cutAdd_comm a u,mulSum u a b,← cut_add_assoc (dyadic_cut d n x) (cutMul_mem u b) (cutMul_mem a b)] at l
  exact subChain l (cut_add_mono (cutAdd_mem (dyadic_cut d n x) (cutMul_mem u b)) (cutMul_mem a b)
    (cutAdd_mem c (cutMul_mem u b)) a
    (cut_add_mono (dyadic_cut d n x) (cutMul_mem u b) c (cutMul_mem u b) (dyadic_le d x n) (subId _))
    (weakMul a b (probability_cut_bounded d.m.1 x)))

def rawIntegralLaw := graphOn M (ActualBorel M) (lowerIntegral d)

theorem rawIntegral_read (x : M.mem X (ActualBorel M)) :
    read M (rawIntegralLaw d) X = lowerIntegral d X := rd_graph (integralV d (V.root M)) x

theorem rawIntegral_maps : Maps M (ActualBorel M) (NumberCuts M) (rawIntegralLaw d) :=
  maps_graph (integralV d (V.root M)) (fun _ x => integral_cut d x)
end IU881.Freeze
