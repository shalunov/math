import IUGregoryNativeRawPairAndRunValueStock

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment.DeltaFormula

def actualNumeralSuccessorF {n : ℕ} (old new : Fin n) : DeltaFormula n :=
  (DeltaFormula.mem old new).and
    ((bAll old (fun up i=>DeltaFormula.mem i (up new))).and
      (bAll new (fun up i=>(DeltaFormula.mem i (up old)).bOr (.equal i (up old)))))

theorem realize_actualNumeralSuccessorF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (old new : Fin n) (t : Fin n→D) :
    (actualNumeralSuccessorF old new).realize R t ↔
      ∀ x,R x (t new) ↔ R x (t old) ∨ x=t old := by
  simp only [actualNumeralSuccessorF,DeltaFormula.realize,realize_bAll,realize_bOr,
    Fin.snoc_castSucc,Fin.snoc_last]
  constructor
  · rintro ⟨h₀,h₁,h₂⟩ x
    exact ⟨h₂ x,fun h=>h.elim (h₁ x) (fun e=>e.symm ▸ h₀)⟩
  · intro h
    exact ⟨(h _).mpr (Or.inr rfl),fun x hx=>(h x).mpr (Or.inl hx),fun x=>(h x).mp⟩

end InvariantsUniversality.GregoryFragment.DeltaFormula
