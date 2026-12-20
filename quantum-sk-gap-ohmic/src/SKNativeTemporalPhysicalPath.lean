module
public import SKNativeTemporalCurrentCount
public import SKColdOpenArrayRow

@[expose] public section
noncomputable section
open Finset Filter Topology Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

def temporalSegment {n : ℕ} (a b : Fin (n+1)) : Finset (MeshEdge n) :=
  univ.filter fun e=>match e with
    | Sum.inl i => min a.val b.val ≤ i.val ∧ i.val < max a.val b.val
    | Sum.inr _ => False

theorem temporalSegment_swap {n : ℕ} (a b : Fin (n+1)) :
    temporalSegment a b=temporalSegment b a := by
  simp [temporalSegment,min_comm,max_comm]

private theorem temporalForwardWalk {n : ℕ} (cap : MeshEdge n→ℕ)
    (a b : Fin (n+1)) (hab : a.val≤b.val)
    (h : ∀ e∈temporalSegment a b,0<cap e) :
    Nonempty (CopyWalk (meshSrc n ∘ Sigma.fst : Copies cap→Fin (n+1))
      (meshDst n ∘ Sigma.fst) a b) := by
  generalize hd : b.val-a.val=k
  induction k generalizing a with
  | zero =>
    have he : a=b := Fin.ext (by omega)
    subst b
    exact ⟨CopyWalk.nil _⟩
  | succ k ih =>
    let e : Fin n := ⟨a.val,by have := b.isLt; omega⟩
    let a' : Fin (n+1) := Fin.succ e
    have hsrc : Fin.castSucc e=a := Fin.ext rfl
    have ha' : a'.val=a.val+1 := rfl
    have ha'b : a'.val≤b.val := by omega
    have hm : (Sum.inl e : MeshEdge n)∈temporalSegment a b := by
      simp only [temporalSegment,mem_filter,mem_univ,true_and,min_eq_left hab,max_eq_right hab]
      exact ⟨le_rfl,by change a.val<b.val; omega⟩
    let ep : Copies cap := ⟨Sum.inl e,⟨0,h _ hm⟩⟩
    have hQ (f : MeshEdge n) (hf : f∈temporalSegment a' b) : 0<cap f := by
      apply h
      cases f with
      | inl j =>
        simp only [temporalSegment,mem_filter,mem_univ,true_and,min_eq_left hab,max_eq_right hab]
        simp only [temporalSegment,mem_filter,mem_univ,true_and,min_eq_left ha'b,max_eq_right ha'b] at hf
        exact ⟨by omega,hf.2⟩
      | inr p => simp [temporalSegment] at hf
    obtain ⟨tail⟩ := ih a' ha'b hQ (by omega)
    refine ⟨CopyWalk.step ep (Or.inl ⟨?_,?_⟩) tail⟩
    · exact hsrc
    · rfl

private def reverseCopyWalk {E V : Type} {src dst : E→V} {a b : V}
    (p : CopyWalk src dst a b) : CopyWalk src dst b a := by
  induction p with
  | nil _ => exact .nil _
  | step e he _ ih =>
    exact ih.append (.step e he.symm (.nil _))

theorem temporalSegment_connects {n : ℕ} (cap : MeshEdge n→ℕ) (a b : Fin (n+1))
    (h : ∀ e∈temporalSegment a b,0<cap e) : ¬missedPair (meshSrc n) (meshDst n) cap a b := by
  by_cases hab : a.val≤b.val
  · intro hd
    exact hd (temporalForwardWalk cap a b hab h)
  · have hba : b.val≤a.val := le_of_lt (lt_of_not_ge hab)
    have h' (e : MeshEdge n) (he : e∈temporalSegment b a) : 0<cap e :=
      h e (by rwa [temporalSegment_swap] at he)
    obtain ⟨p⟩ := temporalForwardWalk cap b a hba h'
    intro hd
    exact hd ⟨reverseCopyWalk p⟩

/-- Exact free edge value (not a first-order time-discretization). -/
theorem meshFreeBond_tanh {r : ℝ} (h₀ : 0≤r) (h₁ : r<1) :
    Real.tanh (meshFreeBond r)=r := by
  have hden : 0<1-r := sub_pos.mpr h₁
  have hnum : 0<1+r := by positivity
  have hpos : 0<(1+r)/(1-r) := div_pos hnum hden
  let g := meshFreeBond r
  have hg := Real.exp_pos g
  have he : g+g=Real.log ((1+r)/(1-r)) := by unfold g meshFreeBond; ring
  have hsq : (Real.exp g)^2=(1+r)/(1-r) := by
    rw [pow_two,←Real.exp_add,he,Real.exp_log hpos]
  change Real.tanh g=r
  rw [Real.tanh_eq,Real.exp_neg]
  apply (div_eq_iff (add_pos hg (inv_pos.mpr hg)).ne').mpr
  apply (mul_right_cancel₀ hg.ne')
  calc
    _ = (Real.exp g)^2-1 := by rw [sub_mul,inv_mul_cancel₀ hg.ne',pow_two]
    _ = r*((Real.exp g)^2+1) := by rw [hsq]; field_simp; ring
    _ = _ := by rw [mul_assoc,add_mul,inv_mul_cancel₀ hg.ne',pow_two]

end SKCold.Current
end
#print axioms SKCold.Current.temporalSegment_connects
#print axioms SKCold.Current.meshFreeBond_tanh
