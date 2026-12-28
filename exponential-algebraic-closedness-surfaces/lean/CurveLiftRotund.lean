module
public import CurveLiftFree
public import Lattice
public import StrictRationalEnvelope14

@[expose] public section
noncomputable section
open Set
namespace EAC.CurveLift
open ResultI

variable {n k d : ℕ} {V : Set (Point n)} {f : (Coord n → ℂ) → ℂ}

private theorem dominant_on_open (hc : ClosedG V) (hi : Irred V) (hf : Poly f)
    (hn : ∃ p ∈ V, f (coords p) ≠ 0) (A : Rows k n) (s : Fin d → Coord k)
    (hd : Dominant V (fun p i => block A p (s i))) :
    Dominant {p ∈ V | f (coords p) ≠ 0} (fun p i => block A p (s i)) := by
  intro g hg hz
  apply hd g hg
  intro r hr
  by_contra h
  obtain ⟨p,hp,hfp,hgp⟩ := paired_nonzero_on_open hc hi hf hn A
    (hg.comp (fun (x : Coord k → ℂ) i => x (s i)) (fun _ => Poly.x _)) ⟨r,hr,h⟩
  exact hgp (hz p ⟨hp,hfp⟩)

private def tailRows (A : Rows k (n+1)) : Rows k n := fun i j => A i j.succ

private theorem lin_head (a : Row (n+1)) (x : Vec (n+1)) :
    lin a x = (a 0 : ℂ) * x 0 + lin (Fin.tail a) (Fin.tail x) := by
  exact Fin.sum_univ_succ _

private theorem zero_head_indep {A : Rows k (n+1)} (ha : Indep A) (zero : ∀ i, A i 0 = 0) :
    Indep (tailRows A) := by
  intro y
  obtain ⟨x,he⟩ := ha y
  refine ⟨Fin.tail x,funext fun i => ?_⟩
  have h := congrFun he i
  change lin (A i) x = y i at h
  change lin (Fin.tail (A i)) (Fin.tail x) = y i
  simpa only [lin_head (A i) x,zero i,Int.cast_zero,zero_mul,zero_add] using h

private theorem zero_head_block (A : Rows k (n+1)) (zero : ∀ i, A i 0 = 0)
    (p : Point n) (t : ℂ) (i : Coord k) :
    block A (liftPoint f p t) i = block (tailRows A) p i := by
  rcases i with i | i
  · change lin (A i) _ = lin _ _
    simp only [lin_head (A i),zero i,Int.cast_zero,zero_mul,zero_add,liftPoint,Fin.tail_cons]
    rfl
  · change (∏ j, (liftPoint f p t).2 j ^ A i j) = _
    rw [Fin.prod_univ_succ,zero i,zpow_zero,one_mul]
    rfl

private theorem old_projection (hV : Hyp V) (hf : Poly f)
    (hn : ∃ p ∈ V, f (coords p) ≠ 0) (A : Rows k n) (ha : Indep A) :
    ∃ s : Fin k ↪ Coord k, Dominant {p ∈ V | f (coords p) ≠ 0} (fun p i => block A p (s i)) := by
  have le : k ≤ n := by
    have hh := LinearMap.finrank_le_finrank_of_surjective (complex_surj ha)
    simpa using hh
  have hd : ProjectDim V A k := by
    by_cases pos : 0 < k
    · exact hV.2.2.2 k pos le A ha
    · obtain rfl : k = 0 := by omega
      refine ⟨Function.Embedding.ofIsEmpty,fun g _ hz t => ?_⟩
      obtain ⟨p,hp⟩ := hV.2.1.1
      exact (congrArg g (Subsingleton.elim t _)).trans (hz p hp)
  obtain ⟨s,hs⟩ := hd
  exact ⟨s,dominant_on_open hV.1 hV.2.1 hf hn A s hs⟩

/-- After integer row operations, one row uses the freely varying new
additive coordinate. All other rows factor through the old paired variety. -/
private theorem dominant_pivot {A : Rows (k+1) (n+1)} (j : Fin (k+1)) (hj : A j 0 ≠ 0)
    (B : Rows k (n+1)) (zero : ∀ i, B i 0 = 0) (s : Fin k ↪ Coord k)
    (hc : ClosedG V)
    (hd : Dominant {p ∈ V | f (coords p) ≠ 0} (fun p i => block (tailRows B) p (s i))) :
    Dominant (variety V f) (fun q => Fin.cons (lin (A j) q.1) (fun i => block B q (s i))) := by
  intro g hg hz u
  let c := u 0
  have polyCons : Poly (fun y : Vec k => g (Fin.cons c y)) := by
    apply hg.comp
    intro i
    cases i using Fin.cases with
    | zero => exact Poly.c c
    | succ i => exact Poly.x i
  have van := hd _ polyCons (by
    intro p hp
    let b := lin (Fin.tail (A j)) p.1
    let a : ℂ := A j 0
    let v := fun i => block (tailRows B) p (s i)
    have up : UP (fun t : ℂ => g (Fin.cons (a*t+b) v)) := by
      apply hg.path
      intro i
      cases i using Fin.cases with
      | zero => exact ((UP.c a).mul UP.x).add (UP.c b)
      | succ i => exact UP.c (v i)
    have all := up.cofinite (Set.finite_singleton (0 : ℂ)) (by
      intro t ht
      have mem := lift_mem hc hp.1 (show t ≠ 0 from ht) hp.2
      have eq : (fun i => block B (liftPoint f p t) (s i)) = v :=
        funext fun i => zero_head_block B zero p t (s i)
      have e : lin (A j) (liftPoint f p t).1 = a*t+b := by simp [lin_head (A j),liftPoint,a,b]
      simpa only [eq,e] using hz _ mem)
    have nz : a ≠ 0 := Int.cast_ne_zero.mpr hj
    have eq : a*((c-b)/a)+b = c := by field_simp; ring
    simpa only [eq] using all ((c-b)/a)) (Fin.tail u)
  simpa only [c,Fin.cons_self_tail] using van

/-- A row operation on the output can only decrease algebraic dimension. -/
private theorem project_from_pivot {m : ℕ} {W : Set (Point m)}
    (hc : ClosedG W) (hi : Irred W) (A : Rows (k+1) m) (C : Rows k (k+1))
    (j : Fin (k+1)) (s : Fin k ↪ Coord k)
    (hd : Dominant W (fun q => Fin.cons (lin (A j) q.1) (fun i => block (C*A) q (s i)))) :
    ProjectDim W A (k+1) := by
  let F : Point m → Vec (k+1) := fun q => Fin.cons (lin (A j) q.1) (fun i => block (C*A) q (s i))
  have reg : ∀ i, RegularFn (fun q => F q i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact clear_pair A (Poly.x (.inl j))
    | succ i => exact clear_pair (C*A) (Poly.x (s i))
  apply with_generic hi
  intro K _ _ _ q hq
  have low := rank_low hc hq reg (show AtLeast W F (k+1) from ⟨Function.Embedding.refl _,hd⟩)
  have sub : ran q F ⊆ (geom K).closure (ran q (block A)) := by
    rw [geom,AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    apply (Subalgebra.mem_algebraicClosure _ _).mpr
    cases i using Fin.cases with
    | zero =>
      change IsAlgebraic (Algebra.adjoin ℂ (ran q (block A))) (q fun p => block A p (.inl j))
      simpa only [Matrix.one_mul] using block_comp hc hq A (1 : Rows (k+1) (k+1)) (.inl j)
    | succ i => exact block_comp hc hq A C (s i)
  exact rank_high hq (low.trans (((geom K).cRk_mono sub).trans ((geom K).cRk_closure _).le))

/-- Rotundity of the paired principal-open lift in every ambient dimension. -/
theorem rotund (hV : Hyp V) (hf : Poly f) (hn : ∃ p ∈ V, f (coords p) ≠ 0)
    (hc : ClosedG (variety V f)) (hi : Irred (variety V f)) : Rotund (variety V f) := by
  classical
  intro d pos _ A ha
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  by_cases zero : ∀ i, A i 0 = 0
  · obtain ⟨s,hs⟩ := old_projection hV hf hn (tailRows A) (zero_head_indep ha zero)
    refine ⟨s,fun g hg h => hs g hg ?_⟩
    intro p hp
    have eq : (fun i => block A (liftPoint f p 1) (s i)) = fun i => block (tailRows A) p (s i) :=
      funext fun i => zero_head_block A zero p 1 _
    have z := h (liftPoint f p 1) (lift_mem hV.1 hp.1 one_ne_zero hp.2)
    exact (congrArg g eq).symm.trans z
  · push Not at zero
    obtain ⟨j,hj⟩ := zero
    let a : Row (k+1) := fun i => A i 0
    have an : a ≠ 0 := fun h => hj (congrFun h j)
    obtain ⟨C,hC,hzero⟩ := StrictCone.integer_line_equations a an
    have eq : ∀ i, (C*A) i 0 = 0 := hzero
    have ind : Indep (C*A) := by
      intro u
      obtain ⟨z,hz⟩ := hC u
      obtain ⟨x,hx⟩ := ha z
      exact ⟨x,by rw [add_comp,hx,hz]⟩
    obtain ⟨s,hs⟩ := old_projection hV hf hn (tailRows (C*A)) (zero_head_indep ind eq)
    exact project_from_pivot hc hi A C j s (dominant_pivot j hj (C*A) eq s hV.1 hs)

end EAC.CurveLift
end
