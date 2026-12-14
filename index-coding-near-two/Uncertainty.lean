module

public import Partition

/-! A finite, unnormalized entropy proof for uniform zero-error index codes. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {Ω J : Type*}

namespace Cells
variable [Fintype Ω]

lemma super (R S T I : Cells Ω)
    (hR : ∀ x, R.box x ⊆ T.box x) (hS : ∀ x, S.box x ⊆ T.box x)
    (hI : ∀ x y, y ∈ R.box x → y ∈ S.box x → y ∈ I.box x) :
    R.uncertainty + S.uncertainty ≤ T.uncertainty + I.uncertainty := by
  have h1 (y : Ω) : ∑ x ∈ R.box y, S.count x * (I.count x)⁻¹ ≤ T.count y := by
    have he := I.cover (R.box y) (T.box y) (fun x j => j ∈ S.box x)
      (fun _ _ x hx z hz h1 h2 => hI x z (R.incl (R.symm hx) hz) (S.incl h1 (S.symm h2)))
    apply le_trans _ he
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro x hx
    have hh : S.box x ⊆ T.box y := fun j hj => T.incl (hR y hx) (hS x hj)
    rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hh,sum_const,nsmul_eq_mul]
    rfl
  have h2 (y : Ω) : ∑ x ∈ R.box y, S.count x / (T.count x * I.count x) ≤ 1 := by
    calc
      _ = (∑ x ∈ R.box y, S.count x * (I.count x)⁻¹) / T.count y := by
        simp only [div_eq_mul_inv,Finset.sum_mul]
        apply sum_congr rfl
        intro x hx
        rw [T.same (hR y hx), mul_inv_rev,mul_assoc]
      _ ≤ _ := (div_le_one (T.pos y)).mpr (h1 y)
  have h3 : ∑ x, (R.count x * S.count x) / (T.count x * I.count x)
      ≤ (Fintype.card Ω:ℝ) := by
    simp only [mul_div_assoc]
    rw [recount R (fun x => S.count x / (T.count x*I.count x))]
    simpa using (sum_le_sum (s:=univ) fun y _ => h2 y)
  have hu := log_average (fun x => R.count x * S.count x) (fun x => T.count x * I.count x)
    (fun x => mul_pos (R.pos x) (S.pos x)) (fun x => mul_pos (T.pos x) (I.pos x)) h3
  have e (x : Ω) := Real.log_mul (R.pos x).ne' (S.pos x).ne'
  have f (x : Ω) := Real.log_mul (T.pos x).ne' (I.pos x).ne'
  simpa only [uncertainty,e,f,sum_add_distrib] using hu

def indiscrete (Ω : Type*) [Fintype Ω] : Cells Ω where
  box _ := univ
  refl _ := mem_univ _
  equal _ := rfl

lemma cap {J : Type*} [Fintype J] [Nonempty J] (R : Cells Ω) (g : Ω → J)
    (h : ∀ x y, g x = g y → y ∈ R.box x) :
    (Fintype.card Ω:ℝ)*Real.log (Fintype.card Ω) ≤
    R.uncertainty + (Fintype.card Ω:ℝ)*Real.log (Fintype.card J) := by
  have he := R.refine_by_label (indiscrete Ω) g (fun x y _ => h x y)
  simpa only [uncertainty,indiscrete,count,card_univ,sum_const,nsmul_eq_mul] using he

end Cells
end Index
