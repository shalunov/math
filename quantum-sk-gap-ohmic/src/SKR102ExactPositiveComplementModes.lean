module

public import SKR102OriginalGenericSelectionFromPartition

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Finset Micro WardSpectral
open scoped Topology BigOperators Classical
namespace SK

/-- Literal finite auxiliary modes: each fixed base oscillator, and
the truncated positive present modes other than the *distinguished
mode itself*, which is inserted later as Option.none. -/
abbrev R102GenericAuxMode (U : Type*) (i m : ℕ) :=
  U ⊕ {j : Fin m // (j : ℕ) ≠ i}

def r102GenericAuxStrength {Γ β α : ℝ} {hb : 0<β} {K : Kern} {U : Type*}
    (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α) (A : U→ℝ) (i m : ℕ) :
    R102GenericAuxMode U i m→ℝ :=
  Sum.elim A (fun j=>f.strength j.val.val)

def r102GenericAuxFrequency {Γ β α : ℝ} {hb : 0<β} {K : Kern} {U : Type*}
    (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α) (W : U→ℝ) (i m : ℕ) :
    R102GenericAuxMode U i m→ℝ :=
  Sum.elim W (fun j=>f.freq j.val.val)

theorem r102_generic_aux_mode_positive {Γ β α : ℝ} {hb : 0<β} {K : Kern} {U : Type*}
    (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α)
    (A W : U→ℝ) (hA : ∀ u,0<A u) (hW : ∀ u,0<W u) (i m : ℕ) :
    (∀ j,0<r102GenericAuxStrength f A i m j) ∧
    (∀ j,0<r102GenericAuxFrequency f W i m j) := by
  constructor <;> rintro (j | j)
  · exact hA j
  · exact f.str_pos j.val.val
  · exact hW j
  · exact f.freq_pos j.val.val

/-- The physically enumerated auxiliary bath is exactly the additive
Hilbert-kernel reference demanded by the existing fixed-generic binder.
No dummy zero-strength oscillator or invented base mark is used. -/
theorem r102_generic_finite_other_eq_positive_aux_sum {Γ β α : ℝ} {hb : 0<β} {K : Kern}
    {U : Type*} [Fintype U] (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α)
    (A W : U→ℝ) (hK : K=∑ u,A u • probeMark hb (W u)) (i m : ℕ) :
    f.finiteOther i m=
      ∑ j,r102GenericAuxStrength f A i m j • probeMark hb (r102GenericAuxFrequency f W i m j) := by
  rw [R102DensePresentGenericFamily.finiteOther,Fintype.sum_sum_type]
  change K+(∑ j∈Finset.range m,if j=i then (0:Kern) else f.strength j • probeMark hb (f.freq j))=
    (∑ u,A u • probeMark hb (W u))+
    (∑ j : {j : Fin m // (j:ℕ)≠i}, f.strength j.val.val • probeMark hb (f.freq j.val.val))
  rw [←hK,add_right_inj]
  rw [←Fin.sum_univ_eq_sum_range]
  let z (j : Fin m) := f.strength j.val • probeMark hb (f.freq j.val)
  have filt : (∑ j : {j : Fin m // (j:ℕ)≠i},z j.val)=
      ∑ j∈(Finset.univ : Finset (Fin m)).filter (fun j : Fin m => j.val≠i),z j := by
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ : Finset (Fin m)))
        (p:=fun j=>(j:ℕ)≠i) z)
  change (∑ j : Fin m,if (j:ℕ)=i then 0 else z j)=_
  rw [filt,Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _=>by
    by_cases h : j.val=i <;> simp [h]

#print axioms r102_generic_aux_mode_positive
#print axioms r102_generic_finite_other_eq_positive_aux_sum
end SK
