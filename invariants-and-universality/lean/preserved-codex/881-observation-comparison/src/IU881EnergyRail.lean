import IU881BinaryVariance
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

theorem rail_local_eq (p : UnitRail M P) (q : UnitRail M Q) (l : FiniteCutLaw M μ)
    (e : M.mem E (ActualBorel M)) (s : ∀ z : Real M, M.mem z.v E → P z = Q z) :
    railIntegral P μ E = railIntegral Q μ E :=
  eqSub (rail_order p q l e (fun z w => by rw [s z w]; exact subId _))
    (rail_order q p l e (fun z w => by rw [s z w]; exact subId _))

def restrictRail (M : Model.{u}) (E : M.obj) (P : Real M → M.obj) (z : Real M) :=
  if M.mem z.v E then P z else M.empty

theorem restrict_unit (e : M.mem E (ActualBorel M)) (p : UnitRail M P) :
    UnitRail M (restrictRail M E P) := by
  refine ⟨CutRails.branch (test_mem e) p.r (fixedRails (numerical_zero M)),fun z => ?_⟩
  unfold restrictRail
  split
  · exact p.b _
  exact subNil _

theorem rail_add_local (p : UnitRail M P) (q : UnitRail M Q) (u : UnitRail M W)
    (l : FiniteCutLaw M μ) (e : M.mem E (ActualBorel M))
    (s : ∀ z : Real M, M.mem z.v E → W z = CutAdd M (P z) (Q z)) :
    railIntegral W μ E = CutAdd M (railIntegral P μ E) (railIntegral Q μ E) := by
  have k {J : Real M → M.obj} (h : UnitRail M J) :=
    rail_local_eq (restrict_unit e h) h l e (fun _ v => ite_eq_left v)
  rw [← k p,← k q,← k u]
  apply rail_add (restrict_unit e p) (restrict_unit e q) (restrict_unit e u) l e
  intro z
  unfold restrictRail
  by_cases h : M.mem z.v E
  · simp only [ite_eq_left h,s z h]
  simp only [ite_eq_right h,cut_add_zero (numerical_zero M)]

theorem next_unit (a b : N M) : UnitRail M (nextCut d a b) :=
  ⟨next_rails d a b,next_bound d a b⟩

def nextMean (a : N M) (P Q : Real M → M.obj) (z : Real M) :=
  blend M (nextCut d a 0 z) (nextCut d a 1 z) (P z) (Q z)

theorem next_mean_unit (a : N M) (p : UnitRail M P) (q : UnitRail M Q) :
    UnitRail M (nextMean d a P Q) :=
  ⟨((next_rails d a 0).mul p.r).add ((next_rails d a 1).mul q.r),
    fun z => blend_bound ((next_rails d a 0).cut z) ((next_rails d a 1).cut z)
      (p.r.cut z) (q.r.cut z) (next_one d a z) (p.b z) (q.b z)⟩

def childChange (n j a b : N M) (z : Real M) :=
  squareChange M (flipPosterior d n (extend a b) j z) (flipPosterior d n a j z)

def incrementCost (n j a : N M) := nextMean d a (childChange d n j a 0) (childChange d n j a 1)
def momentAt (n j a : N M) (z : Real M) := squareCut M (flipPosterior d n a j z)

theorem cost_unit (ad : AD M) (n j a : N M) : UnitRail M (incrementCost d n j a) :=
  next_mean_unit d a ((posterior_unit d ad n _ j).change (posterior_unit d ad n a j))
    ((posterior_unit d ad n _ j).change (posterior_unit d ad n a j))

theorem moment_unit (ad : AD M) (n j a : N M) : UnitRail M (momentAt d n j a) :=
  (posterior_unit d ad n a j).square

theorem costV (n : N M) (z : Num A j) (u : Num A i) (v : RV A y) :
    V A (fun t => incrementCost d n (j t) (i t) (y t)) := by
  have s (b : N M) := vCutOp true (nextV d u (Num.const b) v)
    (square_change_V (flipPosteriorV d n (appendD u (Num.const b)) z v) (flipPosteriorV d n u z v))
  exact vCutOp false (s 0) (s 1)

theorem conditional_increment (ad : AD M) (n j : N M) (h : Level k a) {z : Real M}
    (v : M.mem z.v (kernelNames d)) (u : prefixWeight d a z ≠ M.empty) :
    CutAdd M (incrementCost d n j a z) (momentAt d n j a z) =
      nextMean d a (momentAt d n j (extend a 0)) (momentAt d n j (extend a 1)) z := by
  have p (i) := posterior_unit d ad n i j
  exact binary_variance ((next_rails d a 0).cut z) ((next_rails d a 1).cut z)
    ((p (extend a 0)).r.cut z) ((p (extend a 1)).r.cut z) ((p a).r.cut z)
    (next_one d a z) ((p _).b z) ((p _).b z) ((p a).b z) (posterior_tower d ad n j h v u)

end IU881.Freeze
