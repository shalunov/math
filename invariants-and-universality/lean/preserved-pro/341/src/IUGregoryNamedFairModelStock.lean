import IUGregoryNamedSaturationStock

open Set Function Filter
open scoped Classical
universe u v w w'

namespace InvariantsUniversality.GregoryFragment
namespace NamedCommitment
variable {D : Type u} {P : SubformulaFragment} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}
local notation "State" => NamedCommitment P finitePairBaseReduct R Legal

abbrev Agenda (B : SubformulaFragment) {W : Type v} (arity : W→ℕ) :=
  D ⊕ ((Σ n : ℕ,(B.formulas n) × (Fin n→D)) ⊕
    ((Σ k : ℕ,ℕ × (Fin k→D)) ⊕ (Σ w : W, Fin (arity w)→D)))

/-- One real countable schedule deals with original names, all formulas
with all assignments, all old atoms and both saturation clauses
(the nonindexed case is the singleton index family). -/
theorem fair_same_carrier_model [Countable D] {W : Type v} [Countable W]
    (A : State) (hPos : 0<A.width) (B : SubformulaFragment)
    {arity : W→ℕ} {J : W→Type w} {C : W→Type w'}
    (suite : ∀ w, UniformSaturationTest B (arity w) (J w) (C w))
    (hRead : ∀ (S : State), S.theory ⊆ B.formulas S.width)
    (hFalse : ∀ n,Formula.pureFalse n∈P.formulas n)
    (hTypes : ∀ w j, (suite w).types j ⊆ B.formulas (arity w+1))
    (names : ∀ a, Request (fun S : State=>a∈range S.names))
    (formulas : ∀ n (p : Formula n), p∈B.formulas n → ∀ t,
      Request (fun S : State=>S.FormulaSolved p t))
    (atoms : ∀ k l t, Request (fun S : State=>S.OldAtomSolved k l t))
    (tests : ∀ w t, Request (fun S : State=>S.TestServed (suite w) t)) :
    ∃ I : RelationTape D, finitePairBaseReduct D I=R ∧
      theoryRealizes A.theory I A.names ∧ ∀ w,(suite w).holds I := by
  let _ : Nonempty D := ⟨A.names ⟨0,hPos⟩⟩
  let _ (n : ℕ) : Countable (B.formulas n) := (B.countable n).to_subtype
  let K := Agenda (D:=D) B arity
  let _ : Countable K := inferInstanceAs (Countable (Agenda (D:=D) B arity))
  let _ : Nonempty K := ⟨.inl (A.names ⟨0,hPos⟩)⟩
  obtain ⟨e,he⟩ := exists_surjective_nat K
  let Q : K→State→Prop := fun k S =>
    match k with
    | .inl a => a∈range S.names
    | .inr (.inl ⟨_,p,t⟩) => S.FormulaSolved p.val t
    | .inr (.inr (.inl ⟨k,l,t⟩)) => S.OldAtomSolved k l t
    | .inr (.inr (.inr ⟨w,t⟩)) => S.TestServed (suite w) t
  have hTask : ∀ k, Request (Q k) := by
    rintro (a|⟨n,p,t⟩|⟨k,l,t⟩|⟨w,t⟩)
    · exact names a
    · exact formulas n p.val p.property t
    · exact atoms k l t
    · exact tests w t
  obtain ⟨H,hA,hH,finished⟩ := scheduled_countable A Q e he hTask
  have hWidth (i : ℕ) : 0<(H i).width := by
    obtain ⟨j,_,_⟩ := hH (Nat.zero_le i)
    let start : Fin (H 0).width := hA.symm ▸ (⟨0,hPos⟩ : Fin A.width)
    exact Nat.zero_lt_of_lt (j start).isLt
  let M (i : ℕ) : (H i).Reading := Classical.choice ((H i).hasReading (hWidth i) (hFalse _))
  let G := readings H M
  have hc : G.Coherent atTop B := readings_coherent H M hH B
    (fun a=>finished (.inl a)) (fun n p hp t=>finished (.inr (.inl ⟨n,⟨p,hp⟩,t⟩)))
  have hI : finitePairBaseReduct D (G.finalTape atTop)=R :=
    readings_base_exact H M hH (fun k l t=>finished (.inr (.inr (.inl ⟨k,l,t⟩))))
  have hTheory := readings_keeps_stage H M hH B hc (fun i=>hRead (H i)) 0
  rw [hA] at hTheory
  refine ⟨G.finalTape atTop,hI,hTheory,fun w=>?_⟩
  exact readings_saturation H M hH B hc (fun i=>hRead (H i)) hI (suite w)
    (hTypes w) (fun t=>finished (.inr (.inr (.inr ⟨w,t⟩))))

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.fair_same_carrier_model
