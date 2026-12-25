import TauMeagre
import Mathlib.Data.Nat.Pairing

/-!
The Baire-category step of Galvin's two-color theorem for Cantor pairs.
We use the public dense-open fusion map, repeating each input coordinate
once for every dense open set. Distinct inputs therefore meet all the
requirements, including avoidance of the diagonal.
-/

namespace InvariantsUniversality.HomogeneousHost

open Set Filter PiNat Function

private theorem dense_distinct_cantor_pairs :
    Dense {p : (ℕ → Bool) × (ℕ → Bool) | p.1 ≠ p.2} := by
  apply dense_iff_inter_open.mpr
  rintro W hW ⟨⟨x,y⟩,hxy⟩
  obtain ⟨U,V,hU,_,hx,hy,sub⟩ := isOpen_prod_iff.mp hW x y hxy
  obtain ⟨_,⟨a,n,rfl⟩,_,subU⟩ :=
    (isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx hU
  refine ⟨(update a n (!y n), y), sub ⟨subU (update_mem_cylinder _ _ _), hy⟩, ?_⟩
  intro he
  have h := congrFun (show update a n (!y n) = y from he) n
  simp at h

/-- A Borel pair test on Cantor space becomes open off the diagonal
after restriction along a continuous injection. -/
theorem borel_pair_pullback (V : Set ((ℕ → Bool) × (ℕ → Bool))) (m : MeasurableSet V) :
    ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧ Function.Injective f ∧
      ∃ U : Set ((ℕ → Bool) × (ℕ → Bool)), IsOpen U ∧
        ∀ x y, x ≠ y → ((f x,f y) ∈ V ↔ (x,y) ∈ U) := by
  obtain ⟨O,hO,agree⟩ := m.residualEq_isOpen
  rw [Filter.eventuallyEqSet_iff] at agree
  obtain ⟨T,sub,hT,dT⟩ := mem_residual.mp agree
  obtain ⟨G,hG,rfl⟩ := isGδ_iff_eq_iInter_nat.mp hT
  let D (n : ℕ) := G (Nat.unpair n).2 ∩ {p : (ℕ → Bool) × (ℕ → Bool) | p.1 ≠ p.2}
  have hD (n : ℕ) : IsOpen (D n) :=
    (hG _).inter (isOpen_ne_fun continuous_fst continuous_snd)
  have dD (n : ℕ) : Dense (D n) :=
    (dT.mono (iInter_subset G (Nat.unpair n).2)).inter_of_isOpen_left
      dense_distinct_cantor_pairs (hG _)
  obtain ⟨ψ,cψ,hit,_⟩ := TauCeti.exists_continuous_odometerRel_hom_orientedHJ
    (J := univ) (fun r => ⟨r,mem_univ _,List.prefix_rfl,List.prefix_rfl⟩) hD dD
  let r (x : ℕ → Bool) (n : ℕ) := x (Nat.unpair n).1
  let f := ψ ∘ r
  have cf : Continuous f := cψ.comp (continuous_pi fun n => continuous_apply (Nat.unpair n).1)
  have hits (x y : ℕ → Bool) (hne : x ≠ y) (k : ℕ) :
      (f x,f y) ∈ G k ∧ f x ≠ f y := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hd : r x (Nat.pair i k) ≠ r y (Nat.pair i k) := by
      simpa only [r,Nat.unpair_pair] using hi
    simpa only [D,Nat.unpair_pair,mem_inter_iff,mem_ofPred_eq,f,Function.comp_apply] using
      hit (Nat.pair i k) (r x) (r y) hd
  refine ⟨f,cf,fun x y h => Classical.byContradiction fun hne => (hits x y hne 0).2 h,
    (fun p => (f p.1,f p.2)) ⁻¹' O,
    hO.preimage ((cf.comp continuous_fst).prodMk (cf.comp continuous_snd)), ?_⟩
  intro x y hne
  exact sub (a := (f x,f y)) (mem_iInter.mpr fun k => (hits x y hne k).1)

#print axioms borel_pair_pullback

end InvariantsUniversality.HomogeneousHost
