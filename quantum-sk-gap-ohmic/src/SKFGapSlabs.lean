module
public import SKFCombine

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


variable [IsProbabilityMeasure α]

omit [IsProbabilityMeasure α] in
theorem flat_slab (u : t ∈ Set.Ico 0 z.val) (o : ∀ y ∈ Set.Ioo t z.val, y ∉ lawSupport α)
    (k : ℕ) (l : ℕ) (v : l ∈ Set.Ico (clockIndex k t) (clockIndex k z.val)) :
    slabMass α k l = lawMass α t := by
  have b := (mesh_slice k l z).mp v.2
  have a : t < level k (l+1) := by
    have m := (left_index k (t:=t) ⟨u.1,u.2.le.trans z.property.2⟩).2.2
    have j : level k (clockIndex k t)+1/((k:ℝ)+1) = level k (clockIndex k t+1) := by
      unfold level;push_cast;ring
    exact (m.trans_eq j).trans_le (level_mono _ (Nat.succ_le_succ v.1))
  rw [slabMass,lawMass,Measure.real_def,Measure.real_def]
  congr 1
  apply measure_congr
  filter_upwards [Measure.support_mem_ae] with y hy
  apply propext
  constructor
  · intro m
    exact le_of_not_gt (fun p => o y.val ⟨p,lt_of_lt_of_le m b⟩ ⟨y,hy,rfl⟩)
  exact fun m => lt_of_le_of_lt m a

theorem forward_block (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {i k n : ℕ}
    (g : Tame G) (u : 0 ≤ d) (p : i+n ≤ k+1)
    (a : ∀ l ∈ Set.Ico i (i+n), slabMass α k l = d)
    (e : s^2 = (n:ℝ)*(width β k)^2) :
    (∫ y, G y ∂(forwardGrid hg hb X α k (i+n)).toMeasure) =
      ∫ x, transportCell (trailing Γ β X α k (i+n)) d s G x
        ∂(forwardGrid hg hb X α k i).toMeasure := by
  let F := trailing Γ β X α k (i+n)
  let w := slabMass α k
  obtain ⟨_,h⟩ := trailing_control (α:=α) hg hb X k (i+n)
  have z : trailing Γ β X α k i = massStep d s F :=
    (suffix_segment w (width β k) (terminalLog Γ β X 1) i n (k+1) p).trans
      (block_whole h u n (fun j hj => a (j+i) ⟨by omega,by omega⟩) e)
  change (∫ y, G y ∂march w (width β k) (i+n) F) =
    ∫ x, transportCell F d s G x ∂march w (width β k) i (trailing Γ β X α k i)
  rw [z]
  exact march_block h (slab_unit _) g u i n a e

def snap (k : ℕ) (t : ℝ) := level k (clockIndex k t)

theorem snap_limit (h : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun k => snap k t) atTop (𝓝 t) :=
  (tracks_floor (r:=fun _ => t) (fun _ => h) tendsto_const_nhds).2

theorem snapped_gap (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (g : Tame G)
    (u : t ∈ Set.Ico 0 z.val) (o : ∀ y ∈ Set.Ioo t z.val, y ∉ lawSupport α) (k : ℕ) :
    (∫ y, G y ∂(forwardGrid hg hb X α k (clockIndex k z.val)).toMeasure) =
      ∫ x, transportCell (trailing Γ β X α k (clockIndex k z.val)) (lawMass α t)
        (cutSigma β (snap k t) (snap k z.val)) G x
        ∂(forwardGrid hg hb X α k (clockIndex k t)).toMeasure := by
  let i := clockIndex k t
  let j := clockIndex k z.val
  have v : i ≤ j := Nat.floor_mono (mul_le_mul_of_nonneg_right u.2.le (by positivity))
  have p : j ≤ k+1 := mesh_index_cap k z
  have m : snap k t ≤ snap k z.val := level_mono k v
  have e : cutSigma β (snap k t) (snap k z.val) ^ 2 = (↑(j-i:ℕ):ℝ)*(width β k)^2 := by
    rw [cutSigma,Real.sq_sqrt (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr m)),
      Nat.cast_sub v,width,div_pow,Real.sq_sqrt (by positivity)]
    unfold i j snap level
    ring
  have a := forward_block hg hb X g (law_mass_unit (α:=α) t).1
    (i:=i) (by rw [Nat.add_sub_of_le v];exact p : i+(j-i) ≤ k+1)
    (by rw [Nat.add_sub_of_le v];exact flat_slab u o k) e
  rw [Nat.add_sub_of_le v] at a
  exact a
-- REPORTS
end SK
end
end
#check SK.flat_slab
#print axioms SK.flat_slab
#check SK.forward_block
#print axioms SK.forward_block
#check SK.snap_limit
#print axioms SK.snap_limit
#check SK.snapped_gap
#print axioms SK.snapped_gap
