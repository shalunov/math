import IUGregoryActualRawMembershipBorel
import IUGregoryCanonicalDeltaWFPartCore

open Set Function MeasureTheory
open scoped Classical

universe u
namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

/-- Pointwise bounded set-theoretic truth is Borel on the actual
instrumented raw E,t code family, including its bound address
at every nested quantifier. -/
theorem measurableSet_raw_realize {Z : Type u} [MeasurableSpace Z]
    {n : ℕ} (q : DeltaFormula n) (E : Z→ℕ→ℕ→Bool) (t : Z→Fin n→ℕ)
    (hE : ∀ a b,Measurable (fun z=>E z a b))
    (ht : ∀ i,Measurable (fun z=>t z i)) :
    MeasurableSet {z | q.realize (rawMem (E z)) (t z)} := by
  induction q with
  | equal i j =>
    change MeasurableSet {z | t z i=t z j}
    have eq : {z | t z i=t z j} =
        ⋃ k : ℕ,((fun z=>t z i) ⁻¹' {k}) ∩ ((fun z=>t z j) ⁻¹' {k}) := by
      ext z
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
      exact ⟨fun h=>⟨t z j,h,rfl⟩,fun ⟨_,h₁,h₂⟩=>h₁.trans h₂.symm⟩
    rw [eq]
    exact MeasurableSet.iUnion (fun k=>
      ((measurableSet_singleton k).preimage (ht i)).inter ((measurableSet_singleton k).preimage (ht j)))
  | mem i j =>
    exact measurableSet_rawMem_varying E (fun z=>t z i) (fun z=>t z j) hE (ht i) (ht j)
  | neg p ih =>
    exact (ih t ht).compl
  | and p q ihp ihq =>
    exact (ihp t ht).inter (ihq t ht)
  | @boundedExists w b p ih =>
    let st (a : ℕ) (z : Z) : Fin (w+1)→ℕ :=
      Fin.snoc (α:=fun _ : Fin (w+1)=>ℕ) (t z) a
    have hs (a : ℕ) (i : Fin (w+1)) : Measurable (fun z=>st a z i) := by
      refine Fin.lastCases ?_ (fun j=>?_ ) i
      · simpa only [st,Fin.snoc_last] using (measurable_const : Measurable (fun _ : Z=>a))
      · simpa only [st,Fin.snoc_castSucc] using ht j
    have eq : {z | (.boundedExists b p : DeltaFormula _).realize (rawMem (E z)) (t z)} =
        ⋃ a : ℕ,{z | rawMem (E z) a (t z b)} ∩ {z | p.realize (rawMem (E z)) (st a z)} := by
      ext z
      simp only [DeltaFormula.realize,st,mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    rw [eq]
    exact MeasurableSet.iUnion (fun a=>
      (measurableSet_rawMem_varying E (fun _=>a) (fun z=>t z b) hE measurable_const (ht b)).inter
        (ih (st a) (hs a)))

end DeltaFormula
end InvariantsUniversality.GregoryFragment
