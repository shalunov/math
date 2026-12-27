import IntegralTensor1636

/-! A singleton cover for the actual unrestricted binary tensor
problem. The same tensor works below all conditions. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1631 IU1632 IU1645 Sec Mixed
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A]
    (C : Code (inner A)) (O : Code (outer A)) (H : SquareHost A)
    {T : Tensor A}

theorem global (ht : decodes H) (h : T.Laws ⊤) : T.embeds (host C O H) ⊤ := by
  obtain ⟨E⟩ := exhaust h.out
  let m := E.embedding (fun _ _ => Test.atom (zeroColor uncountable_lam.le))
  obtain ⟨f,g,he⟩ := fit C H ht (Guest.into h m)
  refine ⟨pair (f.label C) (g.label C),m.diag.label O,?_,m.diag.embeds O,?_⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact f.embeds C
    · exact g.embeds C
  intro p hp x hx
  let a := extend (h.inputs 0) (x 0)
  let b := extend (h.inputs 1) (x 1)
  have e : p ≤ (T.op x).agree (Guest.op h a b).val := by
    refine h.congr _ hp _ _ hx (fun i => le_top.trans (Guest.typed h a b i)) ?_
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact rev (extends_at _ (hx 0))
    · exact rev (extends_at _ (hx 1))
  refine Test.trans (m.diag.labelAt O (h.mem _ hp x hx) e) (O.exact_code.mpr ?_)
  have hfit := he p a b
  exact (outer A).symm ((outer A).trans ((matrix C H).product_bi.congr
    (C.read (f.run a)) (C.read (g.run b))) hfit)

theorem every (ht : decodes H) {p : A} (h : T.Laws p) :
    T.embeds (host C O H) p := by
  let d := Pad.fromLE A uncountable_lam.le (le_refl lam)
  have hK := d.tensor_laws h
  exact through_tensor (d.tensor_embeds p T) (global C O H ht hK) le_top h hK

abbrev problem (A : Type) [CompleteBooleanAlgebra A] := tensors A (Fin 2) lam lam

theorem universal (ht : decodes H) (p : A) :
    UniversalAt (problem A) p (host C O H) :=
  ⟨(laws C O H).restrict le_top,fun q hq _ _ hg => ⟨q,hq,le_rfl,every C O H ht hg⟩⟩

include C O in
theorem minimum (ht : decodes H) : (problem A).Exact 1 :=
  Problem.ofBounds (fun p => (universal C O H ht p).cover)
    (Problem.shorterOne _ (tensorWitness uncountable_lam.le))
end IU.Model1636.Integral
