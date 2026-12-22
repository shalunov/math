module
public import ProjectivePivotField15
public import ProjectiveZariski15
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Pivot15
open Return14 StrictInitial
variable {n:ℕ} {Y:Set (Vec n)} {A:Type} [CommRing A] [Algebra ℂ A]
/-- Regular pullback on any reduced affine patch covering a dense subset of the
selected divisor. Closed points separate upstairs, and no field-valued point
is substituted for an actual dominating residue map. -/
theorem dominant_pullback (u:Fin n→A) (places:Set (A→ₐ[ℂ]ℂ))
    (sep:∀a:A,(∀τ∈places,τ a=0)→a=0)
    (maps:∀τ∈places,(fun j=>τ (u j))∈Y)
    (dom:Y⊆hull ((fun τ:A→ₐ[ℂ]ℂ=>fun j=>τ (u j)) '' places)) :
    ∃ι:CoordRing Y→ₐ[ℂ]A, Function.Injective ι ∧ ∀j,ι (variableAt Y j)=u j := by
  have ev (τ:A→ₐ[ℂ]ℂ) (P:MvPolynomial (Fin n) ℂ) :
      τ (aeval u P)=eval (fun j=>τ (u j)) P:=by
    rw [←aeval_eq_eval]
    have e:τ.comp (aeval u)=aeval (fun j=>τ (u j)):=by ext i;simp
    exact DFunLike.congr_fun e P
  have ker (p:MvPolynomial (Fin n) ℂ):p∈coordIdeal Y ↔ aeval u p=0 := by
    constructor
    · intro hp;apply sep;intro τ ht;rw [ev];exact hp _ (maps τ ht)
    intro z y hy;apply dom hy _ (poly_eval p)
    rintro _ ⟨τ,ht,rfl⟩;rw [←ev,z,map_zero]
  let ι:=Ideal.Quotient.liftₐ (coordIdeal Y) (aeval u) (fun p hp=>(ker p).mp hp)
  refine ⟨ι,(injective_iff_map_eq_zero _).mpr ?_,fun i=>aeval_X u i⟩
  rintro y;obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
  intro e;exact Ideal.Quotient.eq_zero_iff_mem.mpr ((ker p).mpr e)

variable {R:Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
theorem positive_order {r:R} (h:r∈IsLocalRing.maximalIdeal R) :
    0<IsDiscreteValuationRing.addVal R r:=by
  apply lt_of_le_of_ne (bot_le)
  intro e;exact (IsLocalRing.mem_maximalIdeal _).mp h ((IsDiscreteValuationRing.addVal_eq_zero_iff).mp e.symm)

def numerator (u:Fin n→R) (row:Fin n→ℤ):R:=∑j,(row j:R)*u j
theorem slow_order (u:Fin n→R) (row:Fin n→ℤ)
    (kill:∑j,(row j:IsLocalRing.ResidueField R)*IsLocalRing.residue R (u j)=0):
    0<IsDiscreteValuationRing.addVal R (numerator u row) := by
  apply positive_order;apply (Ideal.Quotient.eq_zero_iff_mem).mp
  change IsLocalRing.residue R (numerator u row)=0
  simpa [numerator] using kill

/-- If the numerator is nonzero, its signed pole after dividing by the fixed
denominator s is l−v(numerator); zero numerators have no pole. The maximum l is
attained by the unit pivot. All rows that vanish on the divisor are strictly below l. -/
theorem pole_budget (u:Fin n→R) (a:Fin n) (pivot:u a=1) (s:R) (l:ℕ)
    (ls:IsDiscreteValuationRing.addVal R s=l) (lp:0<l) :
    s≠0 ∧ l - (IsDiscreteValuationRing.addVal R (u a)).toNat=l ∧
    ∀row:Fin n→ℤ,(∑j,(row j:IsLocalRing.ResidueField R)*IsLocalRing.residue R (u j)=0) →
    numerator u row=0 ∨ ∃v:ℕ,IsDiscreteValuationRing.addVal R (numerator u row)=v ∧ (l:ℤ)-v<l := by
  have ns:s≠0:=by intro z;rw [z,IsDiscreteValuationRing.addVal_zero] at ls;exact ENat.top_ne_coe _ ls
  refine ⟨ns,by simp [pivot,IsDiscreteValuationRing.addVal_one],fun row he=>?_⟩
  by_cases z:numerator u row=0
  · exact Or.inl z
  right
  have nt:=IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr z
  obtain ⟨v,hv⟩:=ENat.ne_top_iff_exists.mp nt
  have po:=slow_order u row he;rw [←hv] at po
  have vp:0<v:=by exact_mod_cast po
  exact ⟨v,hv.symm,by omega⟩
end EAC.ResultI.Pivot15
end
