import SharpActualEMIsolated
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v I Z Y σ τ L M : V.obj} {G : SharpEMDecoder V}
variable {H : V.obj → Prop} {i j X W Q D F T U O C E S p d a : V.obj}

/-- Literal first conjunct of sharpEMUncovered. -/
def sharpEMOffTailReturns (G : SharpEMDecoder V) (A : V.obj) (P J : V.obj → Prop) :=
  ∀ i j, P i → P j → V.mem i j → ¬ (J i ∧ J j) → ∀ K W O Q C E S D F T,
    sharpEMCutFrame V A i K O C E S → sharpEMCutFrame V A j W Q D F T →
      sharpEMNegativeClosed G K W Q T

/-- For any word with one high adherent realization, every prescribed
off-tail pair reduces to the indicated gaps in its initial set. -/
theorem SharpEMBoundedTest.off_tail (test : SharpEMBoundedTest G A γ k v I Z)
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (hv : sharpEMAdherent V H v)
    (facts : SharpEMCandidateFacts V A γ (sharpEMWordWitness V γ σ τ L M))
    (hj : sharpEMAdherent V H j) (kj : V.mem k j)
    (pj : sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) j)
    (low : ∀ i, V.mem i Y ↔ sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) i ∧ V.mem i k) :
    let w := sharpEMWordWitness V γ σ τ L M
    (sharpEMOffTailReturns G A (sharpEMWordPoint V A w) H ↔ sharpEMIsolatedReturns G A Y H) ∧
    (sharpEMCheck V A w ↔ sharpEMIsolatedReturns G A Y H ∧
      ∀ W Q D F T, sharpEMCutFrame V A v W Q D F T →
        sharpEMNegativeStep G A W Q T (fun z => V.mem z Y)) := by
  intro w
  have ord (i) (iy : V.mem i Y) :=
    And.intro ((low _).mp iy).2 (facts.points _ ((low _).mp iy).1).2
  have iso := test.isolated og ag tail hv ord
  obtain ⟨returns,accept⟩ := (test.transport og ag tail hv hj kj).point facts pj low
  constructor
  · rw [← iso,← returns]
    refine ⟨?_,fun all i j pi pj ij _ => all _ _ pi pj ij⟩
    intro off i j pi pj ij K W O Q C E S D F T f g
    by_cases both : H i ∧ H j
    · exact sharp_actual_em_tail_closed og ag tail G both.1 both.2 ij f g
    exact off i j pi pj ij both _ _ _ _ _ _ _ _ _ _ f g
  obtain ⟨_,_,_,_,_,_,h,_,_,steps⟩ := test.data
  rw [accept,steps,iso]
  refine and_congr Iff.rfl ⟨?_,fun all => all _ _ _ _ _ h⟩
  intro ok W Q D F T g
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_actual_em_cut_unique g h
  exact ok

end IU13B2.Dyadic.InternalTree.Loom
