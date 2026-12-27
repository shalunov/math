import IU881NextGraph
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

/-- A bounded coefficient can be moved from a pointwise inequality
through the original two dyadic integrals on the same raw tape. -/
theorem scaled_lower (a b : N M) (x : M.mem X (ActualBorel M))
    (t : M.mem T (NumberCuts M)) (s : M.sub T (CutOne M))
    (h : ∀ z, M.mem z X → M.sub (CutMul M T (rawPrice (atWord d a) z))
      (rawPrice (atWord d b) z)) :
    M.sub (CutMul M T (lowerIntegral (atWord d a) X)) (lowerIntegral (atWord d b) X) := by
  let A := atWord d a
  let C := atWord d b
  have j := integral_cut A x
  have k := integral_cut C x
  apply mesh_close (cutMul_mem t j) k
  intro m
  have p := bins_acc A (integral_finite C) x m
  have q (i) : M.sub (CutMul M T (binWeight A m X i)) (lowerIntegral C (piece A X m i)) := by
    have y := piece_borel A x m i
    have g := grid_mem m i
    have v : M.mem (read M A.μ (piece A X m i)) (NumberCuts M) := A.m.1.1.2 _ y
    have r := integral_lower C y (cutMul_mem t g) (numerical_zero M) (fun z u => by
      rw [cut_add_zero (rawCut C z)]
      obtain ⟨l,w⟩ := (tapeMeet_spec _ _ _).mp u
      exact subChain (cut_left_scale_mono t g (rawCut A z) (bin_round A m i w).1) (h z l))
    have u := C.m.1.1.2 _ y
    rw [cutMul_comm (numerical_zero M) u,cut_mul_zero u,cut_add_zero (integral_cut C y)] at r
    rw [binWeight,← cut_mul_assoc t g v]
    exact r
  have z := accLe (accScale (bin_acc A m x) t) p q (pow m)
  rw [filled_end] at z
  have o := mesh_mem m
  have u := dyadic_cut A m x
  have l := cut_left_scale_mono t j (cutAdd_mem u o) (integral_close A x m)
  rw [cut_left_distrib t u o] at l
  have v := weakMul o t s
  rw [cutMul_comm o t] at v
  exact subChain l (cut_add_mono (cutMul_mem t u) (cutMul_mem t o) k o z v)

/-- The opposite inequality uses the upper endpoint on each bin of the
parent density and charges the rounding error only once. -/
theorem scaled_upper (a b : N M) (x : M.mem X (ActualBorel M))
    (t : M.mem T (NumberCuts M)) (s : M.sub T (CutOne M))
    (h : ∀ z, M.mem z X → M.sub (rawPrice (atWord d b) z)
      (CutMul M T (rawPrice (atWord d a) z))) :
    M.sub (lowerIntegral (atWord d b) X) (CutMul M T (lowerIntegral (atWord d a) X)) := by
  let A := atWord d a
  let C := atWord d b
  have j := integral_cut A x
  have k := integral_cut C x
  apply mesh_close k (cutMul_mem t j)
  intro m
  have o := mesh_mem m
  have p := bins_acc A (integral_finite C) x m
  have q := bins_acc A (law_finite (fair_law A.m)) x m
  have l (i) : M.sub (lowerIntegral C (piece A X m i))
      (CutAdd M (CutMul M T (binWeight A m X i)) (CutMul M (mesh m) (read M A.μ (piece A X m i)))) := by
    have y := piece_borel A x m i
    have g := grid_mem m i
    have v := q.term i
    have r := integral_upper C y (cutMul_mem t (cutAdd_mem g o)) (fun z u => by
      obtain ⟨l,w⟩ := (tapeMeet_spec _ _ _).mp u
      exact subChain (h z l) (cut_left_scale_mono t (rawCut A z) (cutAdd_mem g o)
        (bin_round A m i w).2))
    have f := weakMul o t s
    rw [cutMul_comm o t] at f
    have u := cut_add_mono (cutMul_mem t g) (cutMul_mem t o)
      (cutMul_mem t g) o (subId _) f
    rw [cut_left_distrib t g o] at r
    rw [binWeight,← cut_mul_assoc t g v,← mulSum (cutMul_mem t g) o v]
    exact subChain r (mulRight (cutAdd_mem (cutMul_mem t g) (cutMul_mem t o))
      (cutAdd_mem (cutMul_mem t g) o) v u)
  have z := accLe p (accAdd (accScale (bin_acc A m x) t) (accScale q o)) l (pow m)
  rw [filled_end] at z
  have u := dyadic_cut A m x
  have y := A.m.1.1.2 _ x
  exact subChain z (cut_add_mono (cutMul_mem t u) (cutMul_mem o y) (cutMul_mem t j) o
    (cut_left_scale_mono t u j (dyadic_le A x m)) (weakMul o y (probability_cut_bounded A.m.1 x)))

end IU881.Freeze
