module
public import StrictSliceSqueeze15
public import StrictEtaleConsumer14
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.StrictCone
variable {n d : ℕ} {W : Set (Point n)}

/-- A theorem at a point avoiding any countable family of polynomial zeros
can simultaneously be imposed on a given nonempty principal open. -/
theorem generic_inside_principal {G B : Point n → Prop}
    (generic : ∀ {ι : Type} [Countable ι] (Q : ι → MvPolynomial (Signals n) ℂ),
      (∀ i,∃ p∈W,eval (signals p) (Q i)≠0) → ∃ w∈W,(∀ i,eval (signals w) (Q i)≠0) ∧ G w)
    (good : ∃ f, Principal W B f) {ι : Type} [Countable ι]
    (Q : ι → MvPolynomial (Signals n) ℂ) (nz : ∀ i,∃ p∈W,eval (signals p) (Q i)≠0) :
    ∃ w∈W,(∀ i,eval (signals w) (Q i)≠0) ∧ B w ∧ G w := by
  obtain ⟨f,hf,⟨v,hv,hn⟩,op⟩ := good
  obtain ⟨P,hP⟩ := as_polynomial hf
  let P' := rename (raw (n:=n)) P
  have test (x : Point n) : eval (signals x) P' = f (coords x) :=
    (reindex_C (signals x) raw P).trans (hP (coords x)).symm
  let Q' : Unit ⊕ ι → MvPolynomial (Signals n) ℂ := Sum.elim (fun _ => P') Q
  obtain ⟨w,hw,hq,g⟩ := generic Q' (fun i => by
    cases i with
    | inl _ => exact ⟨v,hv,(test v).symm ▸ hn⟩
    | inr i => exact nz i)
  exact ⟨w,hw,fun i => hq (.inr i),op w hw ((test w) ▸ hq (.inl ())),g⟩

/-- Upper Ax inequality for *all* compatible sliced germ representations
at the specified point, with the matrix and the branch chosen afterwards. -/
def SliceUpperAt (W : Set (Point (d+2))) (H : Submodule ℂ (Vec (d+2))) (w : Point (d+2)) : Prop :=
  ∀ (k : ℕ) (A : Rows k (d+2)), k < d+2 → Indep A →
  ∀ (S : Type) (μ : Filter S) (x : S → Vec (d+2)) (y : S → Point (d+2)) (b : Vec (d+2)),
  (∀ᶠ t in μ, x t - b ∈ H ∧ addMap A (x t) = addMap A b) →
  (∀ᶠ t in μ, y t ∈ W ∧ monMap A (y t).2 = monMap A w.2) →
  ∀ (K : Type) [Field K] [Algebra ℂ K] (u v : Fin (d+2) → K),
  (∀ P : MvPolynomial (Fin (d+2)) ℂ, (∀ᶠ t in μ, eval (x t) P = 0) → aeval u P = 0) →
  torusGermIdeal μ y ≤ RingHom.ker (aeval v).toRingHom →
  Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (range u ∪ range v)) ≤ (d+2-k : ℕ)

end EAC.ResultI.StrictCone
end
