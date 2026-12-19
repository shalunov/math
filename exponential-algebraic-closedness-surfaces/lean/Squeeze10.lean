module
public import Rank10
@[expose] public section
noncomputable section
open Set Filter Topology Cardinal
namespace EAC.ResultI.Count.HP.Path
open Local
variable {a : ℝ} [Tame] {n d : ℕ} {S E : Set (Point n)}
  {K : Type} [Field K] [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K}
  {F : fiberRing q} {D : Display (q := q) F} {P : Pattern (ExpIndex n)}

namespace Lift
variable (L : Lift D P E a)
theorem active (hc : ClosedG E) :
    ∃ b : Row n, ordinary a (linear b L.W) ≠ 0 := by
  by_contra! h
  have step (i : ExpIndex n) : ∃ c : ℂ, mon L.Y i = algebraMap ℂ (H a) c := by
    rw [mon_power]
    exact (power_constant (L.ynz hc) (L.log_derivative hc) _).mp (h _)
  obtain ⟨u,hu⟩ := step L.i.val
  obtain ⟨v,hv⟩ := step L.j.val
  apply L.varying
  apply (constants_exact _).mpr
  exact ⟨u/v,by rw [map_div₀,hu,hv]⟩

theorem active_coord (hc : ClosedG E) : ∃ j, ordinary a (L.W j) ≠ 0 := by
  obtain ⟨b,hb⟩ := L.active hc
  by_contra! h
  exact hb (by simp [dlinear,h])

theorem span_w {T : Set (H a)} (hx : range L.X ⊆ hull T) (hm : range L.M ⊆ hull T) :
    range L.W ⊆ hull T := by
  rintro _ ⟨i,rfl⟩
  exact (hull T).sub_mem (hx (mem_range_self i))
    ((hull T).mul_mem (hm (mem_range_self i)) ((hull T).algebraMap_mem _))

/-- TeX 283–285. With no constant row, differential Ax on all
coordinates contradicts the original exceptional dimension. -/
theorem dependence (ax : AxAt a) (hc : ClosedG E) (he : ¬AtLeast E coords n)
    (hm : (geom (H a)).cRk (range L.M) ≤ 1) :
    ∃ b : Row n, b ≠ 0 ∧ ordinary a (linear b L.W) = 0 := by
  by_contra! h
  have hi : Independent L.W := fun b hb => Classical.byContradiction fun hn => h b hn hb
  let B := range L.X ∪ range L.Y
  let T := B ∪ range L.M
  have hw : range L.W ⊆ hull T :=
    L.span_w (fun _ hx => hull_sub T (.inl (.inl hx))) (fun _ hy => hull_sub T (.inr hy))
  have hr := ax_bound ax (L.ynz hc) (L.log_derivative hc) hi (L.active_coord hc) hw
    (fun _ hy => hull_sub T (.inl (.inr hy)))
  have hu := (geom (H a)).cRk_inter_add_cRk_union_le B (range L.M)
  have hx := L.xyrank he
  obtain _|n := n
  · exact (not_lt_of_ge (by simp)) hx
  have hb : (geom (H a)).cRk B ≤ n := by
    by_contra! hb
    rw [Nat.cast_succ] at hx
    exact hx.not_ge (natCast_add_one_le_iff.mpr hb)
  have hj := hr.trans (le_add_self.trans (hu.trans (add_le_add hb hm)))
  rw [Nat.cast_succ] at hj
  exact (not_lt_of_ge hj) (by exact_mod_cast (show n+1 < n+1+1 by omega))

/-- TeX 281–294. A moving x has a moving h·x for the constant
row h. That one germ spans both the additive and period fields. -/
theorem one_line (ax : AxAt a) (hc : ClosedG E) (he : ¬AtLeast E coords n)
    (hs : E ⊆ S) (hq : Generic S q) (hd : AddDim S 1) (hf : Free S)
    (hm : (geom (H a)).cRk (range L.M) ≤ 1) :
    ∃ z : H a, range L.X ⊆ hull {z} ∧ range L.W ⊆ hull {z} := by
  by_cases h : ∀ i, ordinary a (L.X i) = 0
  · have cx (T : Set (H a)) : range L.X ⊆ hull T := by
      rintro _ ⟨i,rfl⟩
      exact hull_const T (h i)
    obtain ⟨i,hi⟩ := L.active_coord hc
    have hz := L.span_w (cx _) (hull_sub (range L.M)) (mem_range_self i)
    exact ⟨L.W i,cx _,L.span_w (cx _) (line_spans hm hz hi)⟩
  obtain ⟨b,hb,hw⟩ := L.dependence ax hc he hm
  let z := linear b L.X
  have hz : ordinary a z ≠ 0 := fun e => h (L.freeze hs hq hd hf hb e)
  have ex : z ∈ hull (range L.X) := hull_linear _ (hull_sub _) b
  have em : z ∈ hull (range L.M) := by
    have eq : z = linear b L.W + linear b L.M * algebraMap ℂ (H a) turn := by
      simp only [z,linear,W,Finset.sum_mul,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [eq]
    exact (hull _).add_mem (hull_const _ hw)
      ((hull _).mul_mem (hull_linear _ (hull_sub _) b) ((hull _).algebraMap_mem _))
  have cx := line_spans (L.xrank hs hd) ex hz
  exact ⟨z,cx,L.span_w cx (line_spans hm em hz)⟩

/-- Independent torus coordinates from the full derivative lattice. -/
theorem torus_basis (ax : AxAt a) (hc : ClosedG E) {z : H a}
    (hw : range L.W ⊆ hull {z}) :
    ∃ d, ∃ y : Fin d → H a, (∀ i, y i ≠ 0) ∧ AlgebraicIndependent (hull {z}) y ∧
      ∀ i : ExpIndex n, ∃ v : Row d, ∃ c : ℂ,
        mon L.Y i = algebraMap ℂ (H a) c * power v y := by
  obtain ⟨d,b,hi,hb⟩ := image_rows L.W
  let w := fun i => linear (b i) L.W
  let y := fun i => power (b i) L.Y
  have hy (i) : y i ≠ 0 := power_nz _ (L.ynz hc)
  have hdy (i) : ordinary a (y i) = y i * ordinary a (w i) :=
    dpower (L.ynz hc) (L.log_derivative hc) _
  have hn : ∃ i, ordinary a (w i) ≠ 0 := by
    obtain ⟨v,hv⟩ := L.active hc
    obtain ⟨t,ht⟩ := hb v
    by_contra! h
    change ordinary a (linear v L.W) = ordinary a (linear t w) at ht
    exact hv (ht.trans (by simp [dlinear,h]))
  have hy' := free_power ax hy hdy hi hn
    (show range w ⊆ hull {z} by rintro _ ⟨i,rfl⟩; exact hull_linear _ hw _)
  refine ⟨d,y,hy,hy',fun i => ?_⟩
  obtain ⟨v,hv⟩ := hb (asRow i)
  have hh := dpower (L.ynz hc) (L.log_derivative hc) (asRow i)
  rw [hv] at hh
  obtain ⟨c,hc'⟩ := (constants_exact _).mp (same_dlog hh (dpower hy hdy v))
  exact ⟨v,c,(mon_power _ i).trans ((div_eq_iff (power_nz v hy)).mp hc')⟩
end Lift
end EAC.ResultI.Count.HP.Path
end
