module

public import Incidence
public import Sweep
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! The graph with missing edges corresponding to mutual containment. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Index
open Module Spectral
open scoped Classical
variable {F V K X E : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Field K] [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E] {d b : ℕ}

variable [Fintype F] {p m L : ℕ}

lemma enough_length (F : Type*) [Field F] [Fintype F] (hd : 0 < d) (hm : m ≤ d)
    (hq : Fintype.card F ≤ 24*d) (hL : 324*(d:ℝ)*Real.log (24*d) ≤ (L:ℝ)) :
    ∀ t, t < d+m → (Fintype.card (Fin (2*t+1) → F):ℝ)^2 ≤ Real.exp ((L:ℝ)/36) := by
  intro t ht
  have hc : 1 ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α:=F)
  have hq' : (Fintype.card F:ℝ) ≤ 24*d := by exact_mod_cast hq
  have he : ((2*t+1:ℕ):ℝ) ≤ 4*d := by exact_mod_cast (by omega : 2*t+1 ≤ 4*d)
  have hb := mul_le_mul he (Real.log_le_log (by linarith) hq') (Real.log_nonneg hc) (by positivity)
  have hnn := Real.log_nonneg (hc.trans hq')
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hnn]

variable [Finite V] [FiniteDimensional F V] [FiniteDimensional K X] [FiniteDimensional K E]

theorem all_foreign [CharP F p] (hp : p = 2 ∨ p = 3)
    (hK : (p:K) ≠ 0) (hd : 0 < d) (hm : m ≤ d)
    (hn : 2*(d+m) ≤ finrank F V) (hl : 8*d ≤ Fintype.card F) (hq : Fintype.card F ≤ 24*d)
    (hL : 0 < L) (hL' : 324*(d:ℝ)*Real.log (24*d) ≤ (L:ℝ))
    (u : Blocks (incidence F V d) K X E) :
    (m:ℝ)*(finrank K X:ℝ) ≤ 36 * Real.sqrt L * ((finrank K E:ℝ) - finrank K X) := by
  have he : ringChar K ≠ ringChar F := by
    rw [ringChar.eq F p]
    intro h
    exact hK (by rw [← h];exact CharP.cast_eq_zero _ _)
  let P := AddChar.FiniteField.primitiveChar F K he
  let K' := CyclotomicField P.n K
  have hh : (p:K') ≠ 0 := by
    rw [← map_natCast (algebraMap K K')]
    exact (map_ne_zero_iff (algebraMap K K') (algebraMap K K').injective).mpr hK
  have hc : (Fintype.card F:K') ≠ 0 := by
    obtain ⟨r,_,hr⟩ := FiniteField.card F p
    rw [hr,Nat.cast_pow]
    exact pow_ne_zero _ hh
  obtain ⟨x₀,hx⟩ : ∃ x₀, P.char x₀ ≠ 1 := by
    by_contra! hx
    apply P.prim (one_ne_zero : (1:F) ≠ 0)
    rw [AddChar.mulShift_one]
    ext x
    exact hx x
  let pr : Charts F K' (d+m) L :=
    ⟨p,hp,inferInstance,hh,hc,P.char,x₀,hx,by omega,hL,enough_length F hd hm hq hL'⟩
  letI := finiteGroup (F:=F) (V:=V)
  letI : Fintype (GroupOf F V) := Fintype.ofFinite _
  let w := (u.extend K').asFit hd (b:=finrank K X) (by rw [Module.finrank_baseChange])
  have hh' := w.foreign_bound pr hn
  simpa only [Module.finrank_baseChange] using hh'

end Index
