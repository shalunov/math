module
public import Classes10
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

omit [Tame] in
theorem coefficient {R : Subalgebra ℂ (H a)} (hx : range L.X ⊆ R)
    {g : Vec n → ℂ} (hg : Poly g) :
    ∃ x : R, Rep x.val (fun t => g (L.p t).1) := by
  induction hg with
  | c z => exact ⟨⟨_,R.algebraMap_mem z⟩,constRep a z⟩
  | x i => exact ⟨⟨_,hx (mem_range_self i)⟩,L.rx i⟩
  | add _ _ h k =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := k
    exact ⟨x+y,hx.add hy⟩
  | mul _ _ h k =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := k
    exact ⟨x*y,hx.mul hy⟩

theorem minimal {R : Subalgebra ℂ (H a)} {c : ExpIndex n → R}
    (hc : ∀ i, Rep (c i).val (fun t => D.coeffFn i (L.p t).1))
    (s : Finset (ExpIndex n)) (hs : s ∈ P) (u : Finset (ExpIndex n))
    (hsub : u ⊆ s) (hu : u.Nonempty) :
    (∑ i ∈ u, (c i).val * mon L.Y i) = 0 ↔ u = s := by
  have h := (Rep.sum u (x := fun i => (c i).val * mon L.Y i)
    (f := fun i t => D.coeffFn i (L.p t).1 * mon (L.p t).2 i)
    (fun i => (hc i).mul (L.mon_rep i))).eq (show Rep (0:H a) (fun _ => 0) from rfl)
  rw [h]
  constructor
  · intro he
    obtain ⟨t,ht,hz⟩ := (he.and (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds L.near))).exists
    by_contra hn
    exact ((L.star t hz).2.2 s hs).2 u ⟨hsub,fun h => hn (Finset.Subset.antisymm hsub h)⟩ hu ht
  rintro rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds L.near] with t ht
  exact ((L.star t ht).2.2 u hs).1

/-- TeX 296–305. Take the class of the very first member of the
witness pair. Its vanishing forces the second member into that class. -/
theorem clash {R : Subalgebra ℂ (H a)} (hx : range L.X ⊆ R)
    {y : Fin d → H a} (hy : ∀ i, y i ≠ 0) (ha : AlgebraicIndependent R y)
    (h : ∀ i : ExpIndex n, ∃ v : Row d, ∃ c : ℂ,
      mon L.Y i = algebraMap ℂ (H a) c * power v y) : False := by
  classical
  choose v b he using h
  choose c hc' using fun i => L.coefficient hx (D.polynomial i)
  let C := fun i => c i * algebraMap ℂ R (b i)
  have eq (s : Finset (ExpIndex n)) :
      (∑ i ∈ s, (C i).val * power (v i) y) = ∑ i ∈ s, (c i).val * mon L.Y i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [he,← mul_assoc]
    rfl
  obtain ⟨s,hs,hi,hj⟩ := L.same
  have hz := (L.minimal hc' s hs s (Finset.Subset.refl _) ⟨_,hi⟩).mpr rfl
  rw [← eq] at hz
  have hz' := class_zero s v hy ha C hz L.i.val hi
  rw [eq] at hz'
  have hu := (L.minimal hc' s hs (s.filter (fun i => v i = v L.i.val)) (Finset.filter_subset _ _)
    ⟨_,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩).mp hz'
  have hv : v L.j.val = v L.i.val :=
    (Finset.mem_filter.mp (show L.j.val ∈ s.filter (fun i => v i = v L.i.val) by rw [hu]; exact hj)).2
  apply L.varying
  apply (constants_exact _).mpr
  refine ⟨b L.i.val / b L.j.val,?_⟩
  rw [map_div₀,he,he,hv]
  exact mul_div_mul_right _ _ (power_nz _ hy)

theorem impossible (ax : AxAt a) (hc : ClosedG E) (he : ¬AtLeast E coords n)
    (hs : E ⊆ S) (hq : Generic S q) (hd : AddDim S 1) (hf : Free S)
    (hm : (geom (H a)).cRk (range L.M) ≤ 1) : False := by
  obtain ⟨z,hx,hw⟩ := L.one_line ax hc he hs hq hd hf hm
  obtain ⟨_,_,hy,ha,h⟩ := L.torus_basis ax hc hw
  exact L.clash hx hy ha h
end Lift
end EAC.ResultI.Count.HP.Path
end
