import IU254HomogeneousObstruction

open Set Function TopologicalSpace

namespace InvariantsUniversality.LeastSupports.IdealField

def shiftXor (t u : Shift) : Shift := fun k => Bool.xor (t k) (u k)

theorem shiftXor_cancel (t u : Shift) : shiftXor t (shiftXor t u) = u := by
  funext k
  unfold shiftXor
  cases t k <;> cases u k <;> rfl

theorem continuous_shiftXor : Continuous (fun q : Shift × Shift => shiftXor q.1 q.2) := by
  apply continuous_pi
  intro k
  have h : Continuous (fun p : Bool × Bool => Bool.xor p.1 p.2) :=
    continuous_of_discreteTopology
  have he : Continuous (fun t : Shift => t k) := continuous_apply k
  have hp : Continuous (fun q : Shift × Shift => (q.1 k,q.2 k)) :=
    (he.comp continuous_fst).prodMk (he.comp continuous_snd)
  exact h.comp hp

variable {D : Type*} [TopologicalSpace D]

/-- The printed simultaneous change of variables. In the binary
translation group subtraction and addition agree, so the same map
recovers all three input coordinates. -/
def changeOfVariables (T : D → Shift → D)
    (hc : Continuous (fun q : D × Shift => T q.1 q.2))
    (hinv : ∀ d t, T (T d t) t = d) :
    (D × Shift × Shift) ≃ₜ (D × Shift × Shift) := by
  let f (q : D × Shift × Shift) := (T q.1 q.2.1,q.2.1,shiftXor q.2.1 q.2.2)
  have h : Continuous f :=
    (hc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_shiftXor.comp continuous_snd))
  have hf : Involutive f := by
    rintro ⟨d,t,u⟩
    change (T (T d t) t,t,shiftXor t (shiftXor t u)) = (d,t,u)
    rw [hinv,shiftXor_cancel]
  exact ⟨⟨f,f,hf,hf⟩,h,h⟩

theorem changeOfVariables_apply (T : D → Shift → D)
    (hc : Continuous (fun q : D × Shift => T q.1 q.2))
    (hinv : ∀ d t, T (T d t) t = d) (d : D) (t u : Shift) :
    changeOfVariables T hc hinv (d,t,u) = (T d t,t,shiftXor t u) := rfl

/-- Drop the middle coordinate after the change of variables. -/
theorem pair_projection_open (T : D → Shift → D)
    (hc : Continuous (fun q : D × Shift => T q.1 q.2))
    (hinv : ∀ d t, T (T d t) t = d) :
    Continuous (fun q : D × Shift × Shift => (T q.1 q.2.1,shiftXor q.2.1 q.2.2)) ∧
    IsOpenMap (fun q : D × Shift × Shift => (T q.1 q.2.1,shiftXor q.2.1 q.2.2)) := by
  let dropMiddle (q : D × Shift × Shift) := (q.1,q.2.2)
  have hc' : Continuous dropMiddle := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have ho : IsOpenMap dropMiddle := IsOpenMap.id.prodMap isOpenMap_snd
  exact ⟨hc'.comp (changeOfVariables T hc hinv).continuous,
    ho.comp (changeOfVariables T hc hinv).isOpenMap⟩

theorem translate_open (T : D → Shift → D)
    (hc : Continuous (fun q : D × Shift => T q.1 q.2))
    (hinv : ∀ d t, T (T d t) t = d) :
    IsOpenMap (fun q : D × Shift => T q.1 q.2) := by
  let f (q : D × Shift) := (T q.1 q.2,q.2)
  have h : Continuous f := hc.prodMk continuous_snd
  have hf : Involutive f := by
    rintro ⟨d,t⟩
    change (T (T d t) t,t) = (d,t)
    rw [hinv]
  let e : (D × Shift) ≃ₜ (D × Shift) := ⟨⟨f,f,hf,hf⟩,h,h⟩
  exact isOpenMap_fst.comp e.isOpenMap

#print axioms shiftXor_cancel
#print axioms continuous_shiftXor
#print axioms changeOfVariables
#print axioms changeOfVariables_apply
#print axioms pair_projection_open
#print axioms translate_open

end InvariantsUniversality.LeastSupports.IdealField
