module
public import Presentation
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

namespace Presentation
variable {L : Type} [Field L] [Algebra ℂ L] {t u : L} (D : Presentation t u) (S : System D.P)
attribute [local instance] System.top

def ev (l : L) (p : S.Space) : ℂ := S.poly p (D.num l) / S.poly p (D.den l)

theorem transfer_zero {Q : Eqn} (h : D.E Q = 0) (p : S.Space) :
    ∀ᶠ q in 𝓝[≠] p, S.poly q Q = 0 := by
  obtain ⟨A,hA⟩ := (D.kernel Q).mp h
  filter_upwards [S.equation p] with q hq
  rw [hA,map_mul,S.poly_eval q D.P,hq,zero_mul]

theorem transfer_unit {Q : Eqn} (h : D.E Q ≠ 0) (p : S.Space) :
    ∀ᶠ q in 𝓝[≠] p, S.poly q Q ≠ 0 := by
  filter_upwards [(S.generic p).eventually (D.nonvanishing h),S.equation p] with q hc hr
  exact hc _ hr

theorem evaluate (p : S.Space) {l : L} {A B : Eqn} (hb : D.E B ≠ 0)
    (h : l = D.E A / D.E B) :
    ∀ᶠ q in 𝓝[≠] p, D.ev S l q = S.poly q A / S.poly q B := by
  have hd := (D.rep l).1
  have he : D.E (D.num l * B - A * D.den l) = 0 := by
    rw [map_sub,map_mul,map_mul,sub_eq_zero]
    exact (div_eq_div_iff hd hb).mp ((D.rep l).2.symm.trans h)
  filter_upwards [D.transfer_zero S he p,D.transfer_unit S hb p,D.transfer_unit S hd p] with q he hb hd
  rw [map_sub,map_mul,map_mul,sub_eq_zero] at he
  exact (div_eq_div_iff hd hb).mpr he

theorem eval_poly (p : S.Space) (A : Eqn) :
    ∀ᶠ q in 𝓝[≠] p, D.ev S (D.E A) q = S.poly q A := by
  simpa using D.evaluate S p (l := D.E A) (A := A) (B := 1) (by simp) (by simp)

theorem eval_add (p : S.Space) (l m : L) :
    ∀ᶠ q in 𝓝[≠] p, D.ev S (l+m) q = D.ev S l q + D.ev S m q := by
  obtain ⟨hl,el⟩ := D.rep l
  obtain ⟨hm,em⟩ := D.rep m
  have h : l+m = D.E (D.num l * D.den m + D.den l * D.num m) / D.E (D.den l * D.den m) := by
    simp only [map_mul,map_add]
    exact (congrArg₂ (· + ·) el em).trans (div_add_div _ _ hl hm)
  filter_upwards [D.evaluate S p (by rw [map_mul]; exact mul_ne_zero hl hm) h,
    D.transfer_unit S hl p,D.transfer_unit S hm p] with q he hl hm
  rw [he,map_add,map_mul,map_mul,map_mul]
  exact (div_add_div _ _ hl hm).symm

theorem eval_mul (p : S.Space) (l m : L) :
    ∀ᶠ q in 𝓝[≠] p, D.ev S (l*m) q = D.ev S l q * D.ev S m q := by
  obtain ⟨hl,el⟩ := D.rep l
  obtain ⟨hm,em⟩ := D.rep m
  have h : l*m = D.E (D.num l * D.num m) / D.E (D.den l * D.den m) := by
    rw [map_mul,map_mul]
    exact (congrArg₂ (· * ·) el em).trans (div_mul_div_comm _ _ _ _)
  filter_upwards [D.evaluate S p (by rw [map_mul]; exact mul_ne_zero hl hm) h] with q he
  rw [he,map_mul,map_mul]
  exact (div_mul_div_comm _ _ _ _).symm

def curve : FunctionCurve S.Space L ![t,u] where
  toParameters := S.parameters
  ev := D.ev S
  mer p l := (S.poly_mer p _).div (S.poly_mer p _)
  const p c := by
    have h := D.eval_poly S p (C (C c))
    simpa only [D.constant,System.poly_eval,val,spec,map_C,eval_C,coe_evalRingHom] using h
  plus := D.eval_add S
  times := D.eval_mul S
  simple p := by
    have h := (D.eval_poly S p (C X)).and (D.eval_poly S p X)
    simp only [D.first,D.second,System.poly_eval,val,spec,map_C,eval_C,coe_evalRingHom,map_X,eval_X] at h
    rw [S.punctured,System.germ,eventually_map] at h
    refine ⟨_,inter_mem (S.near p) h,?_⟩
    intro z hz y hy he
    apply S.inject p hz.1 hy.1
    have h₁ : D.ev S t (S.U p z) = D.ev S t (S.U p y) := congrFun he 0
    have h₂ : D.ev S u (S.U p z) = D.ev S u (S.U p y) := congrFun he 1
    rw [hz.2.1,hy.2.1,(S.values p hz.1).2.1,(S.values p hy.1).2.1] at h₁
    rw [hz.2.2,hy.2.2,(S.values p hz.1).2.2,(S.values p hy.1).2.2] at h₂
    exact Prod.ext h₁ h₂
end Presentation

end Branch
end EAC.ResultI
end
