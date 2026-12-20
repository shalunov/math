module
public import SKColdLineMeshGeometry

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators ENNReal
namespace SKCold.Current

section Relabel
variable {V W : Type} [Fintype V] [Fintype W]

def spinRelabel (e : V ≃ W) : (V→Parity) ≃ (W→Parity) :=
  ⟨fun σ=>σ ∘ e.symm,fun σ=>σ ∘ e,
    fun σ=>by funext a; simp,fun σ=>by funext a; simp⟩

/-- The physical normalized two-pin expectation is invariant under
    the integer/Fintype reindex and an actual state-independent
    diagonal energy. The constant is canceled in both sectors. -/
theorem spinExpect_pair_transport (e : V ≃ W)
    (H₁ : (V→Parity)→ℝ) (H₂ : (W→Parity)→ℝ) (c : ℝ)
    (h : ∀ σ : V→Parity,H₁ σ=H₂ (spinRelabel e σ)+c)
    (a b : V) :
    spinExpect H₁ (endpointParity a b)=spinExpect H₂ (endpointParity (e a) (e b)) := by
  have h0 : spinPartition H₁ 0=Real.exp c*spinPartition H₂ 0 := by
    unfold spinPartition
    simp only [spinDot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,spinChar_zero,mul_one]
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (spinRelabel e)
    intro σ
    rw [h σ,Real.exp_add,mul_comm]
  have hA : spinPartition H₁ (endpointParity a b)=
      Real.exp c*spinPartition H₂ (endpointParity (e a) (e b)) := by
    unfold spinPartition
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (spinRelabel e)
    intro σ
    simp only [endpointParity,spinDot_add_right,spinDot_site,spinRelabel,Equiv.coe_fn_mk,
      Function.comp_apply,Equiv.symm_apply_apply]
    rw [h σ,Real.exp_add]
    simp only [spinRelabel,Equiv.coe_fn_mk]
    ring
  unfold spinExpect
  rw [h0,hA,mul_div_mul_left _ _ (Real.exp_pos _).ne']

end Relabel

section Orient
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Each off-diagonal ordered half-weight gives exactly one full
    ascending edge. Diagonal labels cost only their source-independent
    constant, and are not merged with any nearest-neighbor bond. -/
theorem physical_ordered_half_to_ascending (w : V→V→ℝ)
    (symm : ∀ a b,w a b=w b a) (σ : V→Parity) :
    (∑ q : V×V,(w q.1 q.2/2)*spinChar (σ q.1+σ q.2)) =
      (∑ q : V×V,if q.1<q.2 then w q.1 q.2*spinChar (σ q.1+σ q.2) else 0) +
        (∑ a : V,w a a)/2 := by
  let f (q : V×V) := w q.1 q.2*spinChar (σ q.1+σ q.2)
  let upper (q : V×V) := if q.1<q.2 then f q else 0
  let lower (q : V×V) := if q.2<q.1 then f q else 0
  let diag (q : V×V) := if q.1=q.2 then f q else 0
  have he (q : V×V) : f q=upper q+lower q+diag q := by
    rcases lt_trichotomy q.1 q.2 with hlt|heq|hgt
    · simp [upper,lower,diag,hlt,not_lt_of_ge hlt.le,hlt.ne]
    · simp [upper,lower,diag,heq]
    · simp [upper,lower,diag,hgt,not_lt_of_ge hgt.le,hgt.ne']
  have hh (q : V×V) : lower q.swap=upper q := by
    simp only [lower,upper,Prod.fst_swap,Prod.snd_swap,f,symm q.2 q.1,add_comm (σ q.2) (σ q.1)]
  have hl : (∑ q : V×V,lower q) = ∑ q : V×V,upper q :=
    ((Equiv.prodComm V V).sum_comp lower).symm.trans (Finset.sum_congr rfl (fun q _=>hh q))
  have hd : (∑ q : V×V,diag q)=∑ a : V,w a a := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · simp only [diag,if_true,f,addSelf,spinChar_zero,mul_one]
    · intro b _ h
      simp [diag,h.symm]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hf : (∑ q : V×V,f q)=2*(∑ q : V×V,upper q)+∑ a : V,w a a := by
    simp_rw [he,Finset.sum_add_distrib,hl,hd]
    ring
  have hhalf : (∑ q : V×V,(w q.1 q.2/2)*spinChar (σ q.1+σ q.2)) =
      (∑ q : V×V,f q)/2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun q _=>by unfold f;ring)
  rw [hhalf,hf]
  change _ = (∑ q : V×V,upper q)+(∑ a : V,w a a)/2
  ring

end Orient
end SKCold.Current
end

#print axioms SKCold.Current.spinExpect_pair_transport
#print axioms SKCold.Current.physical_ordered_half_to_ascending
