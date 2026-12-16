module

public import RatePartition
public import RateClose

@[expose] public section


/-! Actual normalized pure state factors, up to an irrelevant global
phase. The proof only uses a single pivot and covers one-dimensional
and unused labels. -/
open Finset Matrix
noncomputable section
namespace Marginal.Seed
variable {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {X : Type} [Fintype X] [DecidableEq X]

lemma normalize {v : X → ℂ} {r : X} (h : v r ≠ 0) :
    ∃ w : X → ℂ, ∃ d : ℂ, UnitVec w ∧ ∀ x, v x = d * w x := by
  let s : ℝ := ∑ i, Complex.normSq (v i)
  have hs : 0 < s := (Complex.normSq_pos.mpr h).trans_le
    (single_le_sum (f:=fun i => Complex.normSq (v i)) (fun _ _ => Complex.normSq_nonneg _) (mem_univ _))
  let d : ℂ := (Real.sqrt s : ℂ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  refine ⟨fun x => v x/d,d,?_,fun x => (mul_div_cancel₀ _ hd).symm⟩
  have hm : ∑ i, star (v i)*v i = d*d := by
    calc
      _ = ∑ i, (Complex.normSq (v i):ℂ) := by
        apply sum_congr rfl;intro i _
        rw [mul_comm,Complex.star_def,Complex.mul_conj]
      _ = (s:ℂ) := (Complex.ofReal_sum _ _).symm
      _ = d*d := by unfold d;rw [← sq];exact_mod_cast (Real.sq_sqrt hs.le).symm
  have hstar : star d = d := Complex.conj_ofReal _
  unfold UnitVec
  simp only [star_div₀,hstar,div_mul_div_comm,← sum_div,hm,div_self (mul_ne_zero hd hd)]

lemma normalize_all (v : Product D → ℂ) (hv : UnitVec v) :
    ∃ r, v r ≠ 0 := by
  by_contra! h
  simp [UnitVec,h] at hv

def slice (v : Product D → ℂ) (π : L → L) (r : Product D)
    (c : L) (t : Local π D c) :=
  v ((group π D).symm (Function.update (group π D r) c t)) / v r

lemma product_slices {π : L → L} {v : Product D → ℂ}
    (h : ∀ i j, π i=π j ↔ Relation.ReflTransGen (Edge v) i j)
    {r : Product D} (hr : v r ≠ 0) (x : Product D) (S : Finset L) :
    v (replace (zone π S) r x) = v r * ∏ c ∈ S, slice v π r c (group π D x c) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : replace (zone π ∅) r x = r := by funext p;simp [zone,replace]
    rw [e,prod_empty,mul_one]
  | @insert c S hc ih =>
    have he : slice v π r c (group π D x c) = v (replace (zone π {c}) r x)/v r := by
      unfold slice
      have heq : Function.update (group π D r) c (group π D x c) =
          replace {c} (group π D r) (group π D x) := by
        funext j;by_cases he : j=c
        · subst j;simp [replace]
        simp [replace,he]
      rw [heq,← regroup,Equiv.symm_apply_apply]
    rw [prod_insert hc,he]
    apply mul_left_cancel₀ hr
    rw [patch_component h r x S hc,ih];field_simp

/-- Universal pure tensor factors over the graph components. -/
theorem split_vector {π : L → L} {v : Product D → ℂ} (hv : UnitVec v)
    (h : ∀ i j, π i=π j ↔ Relation.ReflTransGen (Edge v) i j) :
    ∃ w : ∀ c, Local π D c → ℂ, (∀ c, UnitVec (w c)) ∧
    ∃ d : ℂ, ∀ x, v x = d * ∏ c, w c (group π D x c) := by
  obtain ⟨r,hr⟩ := normalize_all _ hv
  have hs (c : L) : slice v π r c (group π D r c) ≠ 0 := by
    simp [slice,hr]
  choose w d hw he using fun c => normalize (hs c)
  refine ⟨w,hw,v r * ∏ c, d c,?_⟩
  intro x
  have hz : replace (zone π univ) r x = x := by funext p;simp [replace,zone]
  have hf := product_slices h hr x univ
  rw [hz] at hf
  simpa only [he,prod_mul_distrib,mul_assoc] using hf

lemma normalized_product {W : L → Type} [∀ c, Fintype (W c)] (w : ∀ c, W c → ℂ)
    (h : ∀ c, UnitVec (w c)) :
    UnitVec (fun x : Product W => ∏ c, w c (x c)) := by
  unfold UnitVec at *
  simp only [star_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=W) (fun c i => star (w c i)*w c i)]
  exact prod_eq_one fun i _ => h i

lemma phase_unit {X Y : Type} [Fintype X] [Fintype Y] {f : X → ℂ} {g : Y → ℂ}
    (hf : UnitVec f) (hg : UnitVec g) (e : X ≃ Y) (d : ℂ) (h : ∀ x, f x = d * g (e x)) :
    d * star d = 1 := by
  calc
    _ = d * star d * ∑ y, star (g y)*g y := by unfold UnitVec at hg;rw [hg,mul_one]
    _ = ∑ x, star (f x)*f x := by
      rw [mul_sum,← Equiv.sum_comp e]
      apply sum_congr rfl;intro i _
      rw [h,star_mul];ring
    _ = _ := hf

theorem split_projector {π : L → L} {v : Product D → ℂ} (hv : UnitVec v)
    (h : ∀ i j, π i=π j ↔ Relation.ReflTransGen (Edge v) i j) :
    ∃ w : ∀ c, Local π D c → ℂ, (∀ c, UnitVec (w c)) ∧
    ∀ x y, pure v x y = ∏ c, pure (w c) (group π D x c) (group π D y c) := by
  obtain ⟨w,hw,z,hz⟩ := split_vector hv h
  have hu := phase_unit hv (normalized_product w hw) (group π D) z hz
  refine ⟨w,hw,?_⟩
  intro x y
  simp only [pure,of_apply,hz,star_mul,star_prod,prod_mul_distrib]
  conv_rhs => rw [← one_mul (_ * _),← hu]
  ring

#print axioms split_projector
end Marginal.Seed
end
