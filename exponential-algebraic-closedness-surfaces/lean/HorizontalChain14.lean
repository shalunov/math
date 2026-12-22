module
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import VerticalCatalogue14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo.HorizontalChain14
open Uniform.SurfaceSigns Uniform.Trace14
/-- At maximal length every block is a singleton. -/
theorem parts_one {n : ℕ} (c : OrderedFinpartition n) (hc : c.length = n) (i : Fin c.length) :
    c.partSize i = 1 := by
  have he : ∑ i, c.partSize i = n := by simpa using (Fintype.card_congr c.equivSigma)
  by_contra! hn
  have hl : 1 < c.partSize i := by have := c.partSize_pos i; omega
  have hs : ∑ _ : Fin c.length, 1 < ∑ i, c.partSize i :=
    Finset.sum_lt_sum (fun j _ => c.partSize_pos j) ⟨i,Finset.mem_univ i,hl⟩
  simpa [hc,he] using hs

/-- Bounded lower derivatives, and a *single speed factor* bounding the
new highest derivative, suffice. No bound on the raw highest derivative of
the outer function and no lower bound for the speed are needed. -/
theorem captured_chain {k : ℕ} {g X : ℝ → ℝ} {s E A Q : ℝ}
    (hg : ContDiffAt ℝ (k+1 : ℕ) g (X s)) (hX : ContDiffAt ℝ (k+1 : ℕ) X s)
    (hE : 1 ≤ E) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hx : ∀ i, 1 ≤ i → i ≤ k+1 → |iteratedDeriv i X s| ≤ E)
    (hlo : ∀ j ≤ k, |iteratedDeriv j g (X s)| ≤ A)
    (hcap : |deriv X s * iteratedDeriv (k+1) g (X s)| ≤ Q) :
    |iteratedDeriv (k+1) (g ∘ X) s| ≤
      (Fintype.card (OrderedFinpartition (k+1)) : ℝ) * (E^(k+1)*(A+Q)) := by
  rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition hg hX (i:=k+1) le_rfl]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : OrderedFinpartition (k+1), E^(k+1)*(A+Q) := by
      apply Finset.sum_le_sum
      intro c _
      simp only [smul_eq_mul,abs_mul]
      have hc := c.length_le
      by_cases ht : c.length = k+1
      · simp_rw [parts_one c ht,iteratedDeriv_one]
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ht,abs_pow,pow_succ,mul_assoc,←abs_mul]
        have dx : |deriv X s| ≤ E := by simpa using hx 1 (by omega) (by omega)
        exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) dx _) hcap (abs_nonneg _) (by positivity)).trans
          (mul_le_mul (pow_le_pow_right₀ hE (Nat.le_succ k)) (by linarith : Q ≤ A+Q) hQ (by positivity))
      rw [Finset.abs_prod]
      have hp : (∏ i, |iteratedDeriv (c.partSize i) X s|) ≤ E^c.length := by
        calc
          _ ≤ ∏ _ : Fin c.length, E := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hx _ (c.partSize_pos i) (c.partSize_le i))
          _ = _ := by simp
      apply mul_le_mul (hp.trans (pow_le_pow_right₀ hE hc)) _ (abs_nonneg _) (by positivity)
      exact (hlo _ (by omega)).trans (by linarith)
    _ = _ := by simp

def horizontal (X : ℝ → ℝ) (u : Space 2) : Space 2 := ![X (u 0),u 1]
def word (a b : ℕ) : List (Fin 2) := List.replicate a 0 ++ List.replicate b 1

theorem update_base (x t u : ℝ) : Function.update (![x,t] : Space 2) 0 u = ![u,t] := by
  funext j;fin_cases j <;> simp [Function.update]
/-- Canonical rectangular word: take b vertical derivatives then a horizontal
ones. This conversion is total, including degenerate horizontal charts. -/
theorem word_iter (F : Space 2 → ℝ) (a b : ℕ) (x t : ℝ) :
    Uniform.SurfaceSigns.mixed F (word a b) ![x,t] =
      iteratedDeriv a (fun z => iteratedDeriv b (fun v => F ![z,v]) t) x := by
  induction a generalizing x with
  | zero => simpa [word] using vertical_iter F b x t
  | succ a ih =>
    simp only [word,List.replicate_succ,List.cons_append,Uniform.SurfaceSigns.mixed,Uniform.SurfaceSigns.delta,update_base,Matrix.cons_val_zero,
      iteratedDeriv_succ] at *
    exact congrFun (congrArg deriv (funext ih)) x

theorem word_horizontal (F : Space 2 → ℝ) (X : ℝ → ℝ) (a b : ℕ) (s t : ℝ) :
    Uniform.SurfaceSigns.mixed (F ∘ horizontal X) (word a b) ![s,t] =
      iteratedDeriv a ((fun z => iteratedDeriv b (fun v => F ![z,v]) t) ∘ X) s := by
  rw [word_iter]
  rfl

end EAC.ResultI.Count.HP.Geo.HorizontalChain14
