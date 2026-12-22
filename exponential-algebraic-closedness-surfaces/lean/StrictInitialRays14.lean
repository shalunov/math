module
public import StrictInitialDegree14

@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.StrictInitial

variable {n : ℕ} {A : Set (Vec n)} {V : Set (Point n)}

def chart (A : Set (Vec n)) (i : Fin n) : Set (Vec n) := {x ∈ A | x i = 1}

def axes (i j : Fin n) : Fin 2 → Fin n := ![i,j]

private theorem axis_inj {i j : Fin n} (h : i ≠ j) : Function.Injective (axes i j) := by
  intro a b he
  fin_cases a <;> fin_cases b <;> simp_all [axes]

/-- An infinite set of distinct slopes in any two coordinates gives a
dominant projection of a cone to these exact two coordinates. -/
theorem slope_dominant (cone : ∀ x ∈ A, ∀ t : ℂ, t ≠ 0 → t • x ∈ A)
    {i j : Fin n} (hinf : ((fun x : Vec n => x j) '' chart A i).Infinite) :
    Dominant A (fun x k => x (axes i j k)) := by
  intro f hf haz y
  have line (a : ℂ) (ha : a ≠ 0) : ∀ b : ℂ, f ![a,a*b] = 0 := by
    have up : UP (fun b : ℂ => f ![a,a*b]) := by
      apply hf.path
      intro k
      fin_cases k
      · exact UP.c a
      · exact (UP.c a).mul UP.x
    apply up.ext_on (UP.c 0) hinf
    rintro _ ⟨x,⟨hx,hx1⟩,rfl⟩
    have e : (fun k => (a • x) (axes i j k)) = ![a,a*x j] := by
      funext k
      fin_cases k <;> simp [axes,hx1]
    exact e ▸ haz _ (cone x hx a ha)
  have fixed (a : ℂ) (ha : a ≠ 0) (b : ℂ) : f ![a,b] = 0 := by
    simpa [mul_div_cancel₀ _ ha] using line a ha (b / a)
  have up (b : ℂ) : UP (fun a : ℂ => f ![a,b]) := by
    apply hf.path
    intro k
    fin_cases k
    · exact UP.x
    · exact UP.c b
  have fin (b : ℂ) := (up b).cofinite (Set.finite_singleton (0 : ℂ))
    (fun a ha => fixed a (by simpa using ha) b)
  have he : ![y 0,y 1] = y := by
    funext a
    fin_cases a <;> rfl
  exact he ▸ fin (y 1) (y 0)

theorem finite_chart (cone : ∀ x ∈ A, ∀ t : ℂ, t ≠ 0 → t • x ∈ A)
    (h : ¬ AtLeast A id 2) (i : Fin n) : (chart A i).Finite := by
  have hc (j : Fin n) : ((fun x : Vec n => x j) '' chart A i).Finite := by
    by_cases e : i = j
    · subst j
      apply (Set.finite_singleton 1).subset
      rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · by_contra hi
      exact h ⟨⟨axes i j,axis_inj e⟩,slope_dominant cone hi⟩
  exact (Set.Finite.pi' hc).subset (fun x hx j => ⟨x,hx,rfl⟩)

/-- Under failure of the dimension lower bound, the entire ordinary special
fibre lies on finitely many complex lines. Representatives are actual
normalized nonzero members of the special fibre. -/
theorem finite_rays_of_rank (h : ¬ AtLeast (infinity V) id 2) :
    ∃ T : Set (Vec n), T.Finite ∧ (∀ z ∈ T, z ∈ infinity V ∧ z ≠ 0) ∧
      ∀ x ∈ infinity V, x ≠ 0 → ∃ z ∈ T, ∃ t : ℂ, t ≠ 0 ∧ x = t • z := by
  classical
  let T := ⋃ i, chart (infinity V) i
  refine ⟨T, Set.finite_iUnion (fun i => finite_chart (fun _ hx t ht =>
    infinity_cone hx t ht) h i),?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    refine ⟨hi.1,fun e => ?_⟩
    have := hi.2
    simp [e] at this
  · intro x hx hn
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! H
      exact hn (funext H)
    refine ⟨(x i)⁻¹ • x, Set.mem_iUnion.mpr ⟨i,infinity_cone hx _ (inv_ne_zero hi),?_⟩,x i,hi,?_⟩
    · change (x i)⁻¹ * x i = 1
      exact inv_mul_cancel₀ hi
    · simp [smul_smul,hi]


def weight (a : ℂ) (x : Vec n) : ℂ := ∑ i, a ^ i.val * x i

theorem finite_zero_weight (x : Vec n) (hn : x ≠ 0) :
    {a : ℂ | weight a x = 0}.Finite := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! H
    exact hn (funext H)
  let p : Polynomial ℂ := ∑ j, Polynomial.C (x j) * Polynomial.X ^ j.val
  have hp : p ≠ 0 := by
    have hc : p.coeff i.val = x i := by
      unfold p
      rw [Polynomial.finsetSum_coeff]
      simp [Fin.val_inj]
    intro e
    exact hi (hc.symm.trans (by rw [e,Polynomial.coeff_zero]))
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro a ha
  change weight a x = 0 at ha
  change p.eval a = 0
  rw [show p = _ from rfl,Polynomial.eval_finsetSum]
  simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,weight,mul_comm] using ha

/-- A literal integral pencil row separating all nonzero ordinary limiting
directions if the two-dimensionality lower bound fails. -/
theorem separating_row (h : ¬ AtLeast (infinity V) id 2) :
    ∃ a : ℕ, ∀ x ∈ infinity V, weight (a : ℂ) x = 0 → x = 0 := by
  classical
  obtain ⟨T,ht,htV,cover⟩ := finite_rays_of_rank h
  let bad := ⋃ z ∈ T, {a : ℂ | weight a z = 0}
  have hb : bad.Finite := ht.biUnion fun z hz => finite_zero_weight z (htV z hz).2
  have hNat : (Set.range (fun m : ℕ => (m : ℂ))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨_,⟨m,rfl⟩,hm⟩ := hNat.exists_notMem_finite hb
  refine ⟨m,fun x hx hw => by_contra (fun hn => ?_)⟩
  obtain ⟨z,hz,t,ht,rfl⟩ := cover x hx hn
  have eq : weight (m : ℂ) (t • z) = t * weight (m : ℂ) z := by
    simp only [weight,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  apply hm
  exact Set.mem_iUnion₂.mpr ⟨z,hz,(mul_eq_zero.mp (eq.symm.trans hw)).resolve_left ht⟩

end EAC.ResultI.StrictInitial
end
