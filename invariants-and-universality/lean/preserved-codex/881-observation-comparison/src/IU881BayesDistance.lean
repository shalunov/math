import IU881EnergyCore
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
open IU222FO.CertifiedRecoding

theorem separation_formula (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M))
    (v : M.sub Y (CutOne M)) (s : M.sub X Y) :
    CutAdd M (separationCut M X Y) X = Y := by
  rw [separationCut,ite_eq_left s,slack_exact a b s v]

theorem separation_symm (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M)) :
    separationCut M X Y = separationCut M Y X := by
  by_cases s : M.sub X Y
  · by_cases t : M.sub Y X
    · rw [eqSub s t]
    rw [separationCut,separationCut,ite_eq_left s,ite_eq_right t]
  rw [separationCut,separationCut,ite_eq_right s,ite_eq_left ((cut_comparable a b).resolve_left s)]

theorem separation_scale_le (l : M.mem L (NumberCuts M)) (a : M.mem X (NumberCuts M))
    (b : M.mem Y (NumberCuts M)) (t : M.sub L (CutOne M)) (u : M.sub X (CutOne M))
    (v : M.sub Y (CutOne M)) (s : M.sub X Y) :
    CutMul M L (separationCut M X Y) = separationCut M (CutMul M L X) (CutMul M L Y) := by
  have p := cutMul_mem l a
  have q := cutMul_mem l b
  have e := subChain (weakMul l a u) t
  have f := subChain (weakMul l b v) t
  have c := separation_cut X Y
  apply cancel_sum_equality (cutMul_mem l c) (separation_cut _ _) p (separation_bound p q e f) e
  rw [← cut_left_distrib l c a,separation_formula a b v s,separation_formula p q f (cut_left_scale_mono l a b s)]

theorem separation_scale (l : M.mem L (NumberCuts M)) (a : M.mem X (NumberCuts M))
    (b : M.mem Y (NumberCuts M)) (t : M.sub L (CutOne M)) (u : M.sub X (CutOne M))
    (v : M.sub Y (CutOne M)) :
    CutMul M L (separationCut M X Y) = separationCut M (CutMul M L X) (CutMul M L Y) := by
  rcases cut_comparable a b with h|h
  · exact separation_scale_le l a b t u v h
  rw [separation_symm a b,separation_symm (cutMul_mem l a) (cutMul_mem l b)]
  exact separation_scale_le l b a t v u h

theorem square_mul (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M)) :
    CutMul M (squareCut M X) (squareCut M Y) = squareCut M (CutMul M X Y) := by
  unfold squareCut
  rw [cut_mul_assoc a a (cutMul_mem b b),← cut_mul_assoc a b b,
    cut_mul_assoc a b (cutMul_mem a b),← cut_mul_assoc b a b,cutMul_comm b a]

theorem bayes_distance_eq (ad : AD M) (n j : N M) (h : Level k a) (t : b = 0 ∨ b = 1)
    {z : Real M} (v : M.mem z.v (kernelNames d)) (u : prefixWeight d a z ≠ M.empty) :
    CutMul M (momentAt d n j a z) (squareChange M (refinedBit d n a j b z) (nextCut d a b z)) =
    CutMul M (squareCut M (nextCut d a b z)) (childChange d n j a b z) := by
  have p := posterior_unit d ad n a j
  have r := posterior_unit d ad n (extend a b) j
  have g := refined_unit d ad n j h t
  have q := next_unit d a b
  unfold momentAt childChange squareChange
  rw [square_mul (p.r.cut z) (separation_cut _ _),square_mul (q.r.cut z) (separation_cut _ _),
    separation_scale (p.r.cut z) (g.r.cut z) (q.r.cut z) (p.b z) (g.b z) (q.b z),
    separation_scale (q.r.cut z) (r.r.cut z) (p.r.cut z) (q.b z) (r.b z) (p.b z),
    bayes_step d ad n j h t v u,cutMul_comm (p.r.cut z) (q.r.cut z)]

def digitDistance (n j a : N M) (z : Real M) :=
  CutAdd M (squareChange M (refinedBit d n a j 0 z) (nextCut d a 0 z))
    (squareChange M (refinedBit d n a j 1 z) (nextCut d a 1 z))

theorem distanceV (n j : N M) (u : Num A i) (v : RV A y) :
    V A (fun t => digitDistance d n j (i t) (y t)) := by
  have a (b : N M) := square_change_V (refinedBitV d n u (Num.const j) (Num.const b) v)
    (nextV d u (Num.const b) v)
  exact vCutOp false (a 0) (a 1)

theorem distance_part (ad : AD M) (n j : N M) (h : Level k a) (t : b = 0 ∨ b = 1) :
    UnitRail M (fun z => squareChange M (refinedBit d n a j b z) (nextCut d a b z)) :=
  (refined_unit d ad n j h t).change (next_unit d a b)

theorem bayes_distance_bound (ad : AD M) (n j : N M) (h : Level k a)
    {z : Real M} (v : M.mem z.v (kernelNames d)) (u : prefixWeight d a z ≠ M.empty) :
    M.sub (CutMul M (momentAt d n j a z) (digitDistance d n j a z)) (incrementCost d n j a z) := by
  have p := (moment_unit d ad n j a).r.cut z
  have q (b) := (next_unit d a b).r.cut z
  have c (b) : M.mem (childChange d n j a b z) (NumberCuts M) :=
    square_mem (separation_cut _ _)
  have s (b) := mulRight (square_mem (q b)) (q b) (c b) (weakMul (q b) (q b) (next_bound d a b z))
  have l := (distance_part d ad n j h (Or.inl (rfl : (0 : N M) = 0))).r.cut z
  have r := (distance_part d ad n j h (Or.inr (rfl : (1 : N M) = 1))).r.cut z
  rw [digitDistance,cut_left_distrib p l r,bayes_distance_eq d ad n j h (.inl rfl) v u,
    bayes_distance_eq d ad n j h (.inr rfl) v u]
  exact cut_add_mono (cutMul_mem (square_mem (q 0)) (c 0)) (cutMul_mem (square_mem (q 1)) (c 1))
    (cutMul_mem (q 0) (c 0)) (cutMul_mem (q 1) (c 1)) (s 0) (s 1)

end IU881.Freeze
