import IU881FlipLive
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

theorem kernel_at_data (ad : AD M) : eventKernel d := by
  obtain ⟨μ,⟨m,h⟩,_⟩ := observation_event_kernel ad d.e
  have e := native_fair_unique m d.m
  subst μ
  exact h

def prefixWeight (a : N M) (z : Real M) := kernelSection d (inputCell M a) z

def indexWeight (n a j : N M) (z : Real M) :=
  kernelSection d (marked M a (indexClass d n j)) z

/-- Condition on a fixed history in the original kernel. The default
is the point mass at the same index zero as the off-core index. -/
def flipPosterior (n a j : N M) (z : Real M) :=
  if prefixWeight d a z = M.empty then defaultBit j
  else ratio M (prefixWeight d a z) (indexWeight d n a j z)

theorem prefixWeightV (u : Num A i) (v : RV A y) :
    V A (fun t => prefixWeight d (i t) (y t)) :=
  ((V.const (kernelGraph d)).rd v.v).rd (inputCellV u)

theorem indexWeightV (n : N M) (u : Num A i) (w : Num A j) (v : RV A y) :
    V A (fun t => indexWeight d n (i t) (j t) (y t)) :=
  ((V.const (kernelGraph d)).rd v.v).rd (vTapeMeet (inputCellV u) (indexClassV d n w))

theorem flipPosteriorV (n : N M) (u : Num A i) (w : Num A j) (v : RV A y) :
    V A (fun t => flipPosterior d n (i t) (j t) (y t)) :=
  V.ite ((prefixWeightV d u v).eq (V.const _))
    (V.ite (w.eq (Num.const 0)) (V.const _) (V.const _))
    (ratioV (prefixWeightV d u v) (indexWeightV d n u w v))

theorem prefix_borel (a : N M) : M.mem (inputCell M a) (ActualBorel M) :=
  native_borel_cylinder _ _

theorem prefix_unit (ad : AD M) (a : N M) : UnitRail M (prefixWeight d a) :=
  section_unit d (kernel_at_data d ad) (prefix_borel a)

theorem prefix_on_names (ad : AD M) {z : Real M} (v : M.mem z.v (kernelNames d))
    (h : Level k a) : prefixWeight d a z = historyQ d a z := by
  obtain ⟨x,rfl⟩ := h
  rw [prefixWeight,inputCell_eq]
  exact section_cylinder d (kernel_at_data d ad) v k x

theorem index_unit (ad : AD M) (n a j : N M) : UnitRail M (indexWeight d n a j) :=
  section_unit d (kernel_at_data d ad) (marked_borel a (index_borel d n j))

theorem posterior_pair (ad : AD M) (n a j : N M) (z : Real M) :
    unitPair M (prefixWeight d a z) (indexWeight d n a j z) :=
  ⟨(prefix_unit d ad a).r.cut z,(index_unit d ad n a j).r.cut z,subNil _,
    probability_mono (section_probability d (kernel_at_data d ad) z)
      (marked_borel a (index_borel d n j)) (prefix_borel a)
      (fun _ h => ((tapeMeet_spec _ _ _).mp h).1),(prefix_unit d ad a).b z⟩

theorem posterior_unit (ad : AD M) (n a j : N M) : UnitRail M (flipPosterior d n a j) := by
  have h := (prefix_unit d ad a).r
  refine ⟨CutRails.branch (h.eq (fixedRails (numerical_zero M))) (fixedRails (defaults j).1)
    (h.quot (index_unit d ad n a j).r),fun z => ?_⟩
  unfold flipPosterior
  split
  · exact (defaults _).2
  exact ratio_bounded (posterior_pair d ad n a j z)

theorem posterior_zero (ad : AD M) (n a j : N M) (z : Real M) (t : prefixWeight d a z = M.empty) :
    indexWeight d n a j z = M.empty ∧ flipPosterior d n a j z = defaultBit j :=
  ⟨(ratio_zero (posterior_pair d ad n a j z) t).1,ite_eq_left t⟩

theorem posterior_positive (n a j : N M) (z : Real M) (t : prefixWeight d a z ≠ M.empty) :
    flipPosterior d n a j z = ratio M (prefixWeight d a z) (indexWeight d n a j z) :=
  ite_eq_right t

theorem posterior_product (ad : AD M) (n a j : N M) (z : Real M) :
    CutMul M (prefixWeight d a z) (flipPosterior d n a j z) = indexWeight d n a j z := by
  have r := posterior_pair d ad n a j z
  by_cases h : prefixWeight d a z = M.empty
  · have u := (posterior_unit d ad n a j).r.cut z
    rw [(ratio_zero r h).1,cutMul_comm r.1 u,h,cut_mul_zero u]
  rw [posterior_positive d n a j z h]
  exact ratio_exact r

end IU881.Freeze
