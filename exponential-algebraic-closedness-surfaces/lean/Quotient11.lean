module
public import Trace11
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
@[expose] public section
noncomputable section
open Set Polynomial Differential
namespace EAC.ResultI.Count.HP.Path.Residue

structure Line (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (t : F) : Prop where
  tr : Transcendental k t
  rep : ∀ x : F, ∃ p q : k[X], aeval t q ≠ 0 ∧ x * aeval t q = aeval t p

def Jet (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (t x v : F) : Prop :=
  ∃ p q : k[X], aeval t q ≠ 0 ∧ x * aeval t q = aeval t p ∧
    v * aeval t q + x * aeval t (derivative q) = aeval t (derivative p)

variable {k F : Type} [Field k] [Field F] [Algebra k F] {t x u y v : F}

theorem Jet.unique (h : Line k t) (a : Jet k t x u) (b : Jet k t x v) : u = v := by
  obtain ⟨p,q,hq,hp,du⟩ := a
  obtain ⟨r,s,hs,hr,dv⟩ := b
  have eq : p*s = r*q := by
    apply transcendental_iff_injective.mp h.tr
    rw [map_mul,map_mul,← hp,← hr]
    ring
  have e := congrArg (aeval t) (congrArg derivative eq)
  simp only [derivative_mul,map_add,map_mul] at e
  rw [← hp,← hr,← du,← dv] at e
  apply mul_right_cancel₀ (mul_ne_zero hq hs)
  linear_combination e

theorem Jet.add (a : Jet k t x u) (b : Jet k t y v) : Jet k t (x+y) (u+v) := by
  obtain ⟨p,q,hq,hp,du⟩ := a
  obtain ⟨r,s,hs,hr,dv⟩ := b
  refine ⟨p*s+r*q,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · simp only [map_add,map_mul,← hp,← hr]; ring
  simp only [map_add,derivative_mul,map_mul,← hp,← hr,← du,← dv]
  ring

theorem Jet.mul (a : Jet k t x u) (b : Jet k t y v) : Jet k t (x*y) (x*v+y*u) := by
  obtain ⟨p,q,hq,hp,du⟩ := a
  obtain ⟨r,s,hs,hr,dv⟩ := b
  refine ⟨p*r,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · simp only [map_mul,← hp,← hr]; ring
  simp only [derivative_mul,map_add,map_mul,← hp,← hr,← du,← dv]
  ring

theorem Jet.polynomial (t : F) (p : k[X]) :
    Jet k t (aeval t p) (aeval t (derivative p)) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem Line.derive (h : Line k t) :
    ∃ _ : Differential F, ∀ p : k[X], deriv (aeval t p) = aeval t (derivative p) := by
  have ex (x : F) : ∃ u, Jet k t x u := by
    obtain ⟨p,q,hq,hp⟩ := h.rep x
    exact ⟨(aeval t (derivative p) - x * aeval t (derivative q)) / aeval t q,
      p,q,hq,hp,by rw [div_mul_cancel₀ _ hq,sub_add_cancel]⟩
  choose f hf using ex
  let g : F →+ F :=
    { toFun := f
      map_zero' := (hf 0).unique h (by simpa using Jet.polynomial t (0 : k[X]))
      map_add' := fun x y => (hf _).unique h ((hf x).add (hf y)) }
  exact ⟨⟨Derivation.mk' g.toIntLinearMap
    (fun x y => (hf _).unique h ((hf x).mul (hf y)))⟩,
    fun p => (hf _).unique h (Jet.polynomial t p)⟩

end EAC.ResultI.Count.HP.Path.Residue
end
