module
public import Steiner.TestMask
public import Steiner.Family

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section
namespace Steiner

/-- A finite construction from the given vertex coordinates using field
arithmetic and real square roots, with the domain checks made explicit. -/
inductive Build (v : I → V) : ℝ → Prop
  | coord (i : I) (j : Fin 3) : Build v (v i j)
  | zero : Build v 0
  | one : Build v 1
  | add {x y} : Build v x → Build v y → Build v (x+y)
  | sub {x y} : Build v x → Build v y → Build v (x-y)
  | mul {x y} : Build v x → Build v y → Build v (x*y)
  | div {x y} : Build v x → Build v y → y ≠ 0 → Build v (x/y)
  | sqrt {x} : Build v x → 0 ≤ x → Build v (Real.sqrt x)

namespace Build
variable {v : I → V} {x y z : ℝ}

lemma two : Build v 2 := by convert (one (v:=v)).add one using 1; norm_num
lemma three : Build v 3 := by convert (two (v:=v)).add one using 1; norm_num
lemma four : Build v 4 := by convert (two (v:=v)).add two using 1; norm_num
lemma neg (h : Build v x) : Build v (-x) := by simpa using zero.sub h
lemma sq (h : Build v x) : Build v (x^2) := by simpa only [pow_two] using h.mul h
lemma unsq (h : Build v (x^2)) : Build v x := by
  have ha := h.sqrt (sq_nonneg _)
  rw [Real.sqrt_sq_eq_abs] at ha
  rcases le_total 0 x with hx|hx
  · rwa [abs_of_nonneg hx] at ha
  rw [abs_of_nonpos hx] at ha
  simpa using ha.neg

lemma quotient (hx : Build v x) (hy : Build v y) (hn : y ≠ 0)
    (he : y*z = x) : Build v z := by
  rw [show z = x/y by rw [← he,mul_div_cancel_left₀ _ hn]]
  exact hx.div hy hn

/-- Both the genuine quadratic and the degenerate linear branch. -/
lemma quadratic {a b c : ℝ} (ha : Build v a) (hb : Build v b) (hc : Build v c)
    (ne : c ≠ 0) (h : a*x^2+b*x+c = 0) : Build v x := by
  by_cases l : a = 0
  · rw [l,zero_mul,zero_add] at h
    have nz : b ≠ 0 := by intro he; apply ne; simpa [he] using h
    exact hc.neg.quotient hb nz (by linarith only [h])
  have e : (2*a*x+b)^2 = b^2-4*a*c := by linear_combination 4*a*h
  have hn : Build v (2*a*x+b) := unsq (by rw [e]; exact hb.sq.sub ((four.mul ha).mul hc))
  exact (hn.sub hb).quotient (two.mul ha) (mul_ne_zero (by norm_num) l)
    (by ring)

lemma inner {a b : V} (ha : ∀ j, Build v (a j)) (hb : ∀ j, Build v (b j)) :
    Build v ⟪a,b⟫ := by
  have e : ⟪a,b⟫ = a 0*b 0 + a 1*b 1 + a 2*b 2 := by
    simp [PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [e]
  exact (((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).add ((ha 2).mul (hb 2))

lemma length {a : V} (ha : ∀ j, Build v (a j)) : Build v ‖a‖ :=
  unsq (by rw [← real_inner_self_eq_norm_sq]; exact inner ha ha)

lemma Kroot {A B c : ℝ} (ha : Build v A) (hb : Build v B) (hc : Build v c)
    (h : K A B c z = 0) : Build v z := by
  apply quadratic ((ha.sq.mul (hb.sq.sub one)).sub (hc.add one).sq)
    (((two.mul ha.sq).mul (one.sub hc)).add ((two.mul (ha.sq.add one)).mul (hc.add one)))
    (((three.mul ha.sq).add one).neg)
  · nlinarith [sq_nonneg A]
  unfold K C0 D at h
  linear_combination h

lemma twiceBuild {A B c : ℝ} (ha : Build v A) (hb : Build v B) (hc : Build v c)
    (hp : 1 < A) (h : twice A B c (x,y,z)) :
    Build v x ∧ Build v y ∧ Build v z := by
  obtain ⟨h₁,h₂,h₃⟩ := twice_facts hp h
  have hz := Kroot ha hb hc h₃
  have hd : Build v (D A c z) := (ha.sq.add one).sub ((hc.add one).mul hz)
  have hs : Build v (1-x) := hd.quotient (ha.mul (ha.sub one))
    (mul_ne_zero (by linarith) (by linarith)) h₂
  have hr : Build v (1-y) := by
    rw [h₁]
    exact ((ha.sub one).div (ha.add one) (by linarith)).mul hs
  exact ⟨by simpa using one.sub hs,by simpa using one.sub hr,hz⟩

end Build
end Steiner
