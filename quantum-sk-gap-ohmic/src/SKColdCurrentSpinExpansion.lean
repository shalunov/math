module
public import SKColdCurrentSwitch
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace SKCold.Current

variable {E V : Type}

def spinChar (x : Parity) : ℝ := if x=0 then 1 else -1

@[simp] theorem spinChar_zero : spinChar 0=1 := by simp [spinChar]
@[simp] theorem spinChar_one : spinChar 1=-1 := by simp [spinChar]

theorem parity_cases (a : Parity) : a=0 ∨ a=1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem spinChar_add (x y : Parity) :
    spinChar (x+y)=spinChar x*spinChar y := by
  have h : (1:Parity)+1=0 := addSelf 1
  rcases parity_cases x with rfl|rfl <;>
    rcases parity_cases y with rfl|rfl <;> simp [h]

theorem spinChar_power (k : ℕ) (x : Parity) :
    spinChar ((k : Parity)*x)=(spinChar x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,spinChar_add,ih,pow_succ]

theorem spinChar_sum {ι : Type} (s : Finset ι) (f : ι → Parity) :
    spinChar (∑ i ∈ s,f i) = ∏ i ∈ s,spinChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,spinChar_add,ih]

def spinDot [Fintype V] (σ A : V → Parity) := ∑ v : V, σ v * A v

theorem spinDot_add_left [Fintype V] (σ τ A : V → Parity) :
    spinDot (σ+τ) A=spinDot σ A+spinDot τ A := by
  simp only [spinDot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem spinDot_add_right [Fintype V] (σ A B : V → Parity) :
    spinDot σ (A+B)=spinDot σ A+spinDot σ B := by
  simp only [spinDot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem spinDot_site [Fintype V] (σ : V → Parity) (v : V) :
    spinDot σ (siteParity v)=σ v := by
  unfold spinDot
  rw [Finset.sum_eq_single v]
  · simp [siteParity]
  · intro q _ hq; simp [siteParity,hq]
  · simp

def spinFlip (v : V) : (V → Parity) ≃ (V → Parity) :=
  ⟨fun σ => σ+siteParity v,fun σ => σ+siteParity v,
    fun σ => addTwice σ (siteParity v),fun σ => addTwice σ (siteParity v)⟩

/-- The literal zero-field spin sum kills precisely the wrong source sectors. -/
theorem spin_orthogonality [Fintype V] (A : V → Parity) :
    (∑ σ : V → Parity, spinChar (spinDot σ A)) =
      if A=0 then (Fintype.card (V → Parity) : ℝ) else 0 := by
  by_cases hA : A=0
  · simp [hA,spinDot]
  · rw [if_neg hA]
    obtain ⟨v,hv⟩ : ∃ v, A v≠0 := by
      by_contra h
      exact hA (funext fun v => by_contra fun he => h ⟨v,he⟩)
    have hv1 : A v=1 := (parity_cases (A v)).resolve_left hv
    have hd : spinDot (siteParity v) A=1 := by
      have he : spinDot (siteParity v) A=spinDot A (siteParity v) := by
        unfold spinDot
        simp only [mul_comm]
      rw [he,spinDot_site,hv1]
    have eq : ∑ σ : V → Parity, spinChar (spinDot ((spinFlip v) σ) A) =
        ∑ σ : V → Parity, spinChar (spinDot σ A) :=
      Equiv.sum_comp (spinFlip v) (fun σ : V → Parity => spinChar (spinDot σ A))
    have e (σ : V → Parity) :
        spinChar (spinDot ((spinFlip v) σ) A) = -spinChar (spinDot σ A) := by
      change spinChar (spinDot (σ+siteParity v) A) = _
      rw [spinDot_add_left,hd,spinChar_add,spinChar_one,mul_neg_one]
    simp only [e,Finset.sum_neg_distrib] at eq
    linarith

theorem spinDot_parity [Fintype E] [Fintype V] (src dst : E → V)
    (σ : V → Parity) (c : E → Parity) :
    spinDot σ (parity src dst c) =
      ∑ e : E, c e*(σ (src e)+σ (dst e)) := by
  simp only [spinDot,parity,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [show ∀ v, σ v*(c e*endpointParity (src e) (dst e) v)
    = c e*(σ v*endpointParity (src e) (dst e) v) from fun v => by ring]
  rw [←Finset.mul_sum]
  change c e * spinDot σ (endpointParity (src e) (dst e)) = _
  rw [endpointParity,spinDot_add_right,spinDot_site,spinDot_site]

/-- Exact physical spin character picked out by the nonnegative integer current
coefficient, before summing the exponential power series. -/
theorem spin_current_coefficient [Fintype E] [Fintype V] (src dst : E → V)
    (m : E → ℕ) (A : V → Parity) :
    (∑ σ : V → Parity, spinChar (spinDot σ A) *
      ∏ e : E, (spinChar (σ (src e)+σ (dst e)))^(m e)) =
      if parity src dst (fun e => (m e : Parity))=A then
        (Fintype.card (V → Parity) : ℝ) else 0 := by
  simp_rw [←spinChar_power,←spinChar_sum,←spinDot_parity,←spinChar_add,←spinDot_add_right]
  rw [spin_orthogonality]
  have h : A+parity src dst (fun e => (m e : Parity))=0 ↔
      parity src dst (fun e => (m e : Parity))=A := by
    constructor
    · intro he
      funext v
      have hf := congrFun he v
      change A v + parity src dst (fun e => (m e : Parity)) v=0 at hf
      exact ((neg_eq_of_add_eq_zero_left hf).symm.trans (negSame _)).symm
    · intro he
      rw [he]
      exact funext fun v => addSelf _
  simp only [h]

end SKCold.Current
end

#print axioms SKCold.Current.spin_orthogonality
#print axioms SKCold.Current.spin_current_coefficient
