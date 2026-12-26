import IU931HyperConfig

namespace InvariantsUniversality.ProductsAndOrbit931
open Set MeasureTheory HKLTerminal

universe u

/-- Encode vertex and edge data by tables on the finite range of the input cut.
Only the tests for membership in B need a countable intersection. The edge
equations are closed for each fixed input, with no regularity needed of b. -/
theorem hyperHeads_analytic {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {v : Baire → X} {e : ℕ → ℕ → Baire → ℕ → X}
    (cv : Continuous v) (ce : ∀ n m, Continuous (e n m))
    (b : ℕ → ℕ → Baire → Baire) (a : ℕ → ℕ) (n : ℕ)
    (p : Baire → Baire) (q : ℕ → Baire → Baire) {B : Set X}
    (mb : MeasurableSet B) (s : Baire) :
    AnalyticSet (hyperHeads v e b a n p q B s) := by
  let I := ↥(range (cutBox a n))
  let : Finite I := (finite_cutBox a n).to_subtype
  let T := (I ⊕ (ℕ × I)) → Baire
  let ix (x : Baire) : I := ⟨cutBox a n x, mem_range_self x⟩
  let P (d : T) (x : Baire) := d (.inl (ix x))
  let Q (d : T) (m : ℕ) (x : Baire) := d (.inr (m, ix x))
  have fr (f : I → Baire) : finiteRead a n (fun x => f (ix x)) := by
    intro x y h
    apply congrArg f
    apply Subtype.ext
    change cutBox a n x = cutBox a n y
    funext j
    by_cases hj : j < n
    · simp [cutBox, hj, h j hj]
    · simp [cutBox, hj]
  have cp (x : Baire) : Continuous (fun d : T => P d x) := continuous_apply _
  have cq (m : ℕ) (x : Baire) : Continuous (fun d : T => Q d m x) := continuous_apply _
  have cc : Continuous (cutOut n) := by
    refine continuous_pi fun j => ?_
    by_cases h : j < n
    · delta cutOut
      simp only [ite_eq_left h]
      exact continuous_apply j
    · delta cutOut
      simp only [ite_eq_right h]
      exact continuous_const
  let M := {d : T | ∀ i : I, v (d (.inl i)) ∈ B}
  have hM : MeasurableSet M := by
    simp only [M, ofPred_forall]
    exact MeasurableSet.iInter fun i => mb.preimage (cv.measurable.comp (measurable_pi_apply _))
  let E := {d : T | ∀ m < n, ∀ x i, e m (a m) (Q d m x) i = v (P d (b m i x))}
  have hE : IsClosed E := by
    simp only [E, ofPred_forall]
    refine isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_iInter fun x => isClosed_iInter fun i => ?_
    exact isClosed_eq ((continuous_apply i).comp ((ce m (a m)).comp (cq m x)))
      (cv.comp (cp (b m i x)))
  let F := {d : T | ∀ x, cutOut n (P d x) = cutOut n (p x)}
  have hF : IsClosed F := by
    simp only [F, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (cc.comp (cp x)) continuous_const
  let G := {d : T | ∀ m < n, ∀ x, cutOut n (Q d m x) = cutOut n (q m x)}
  have hG : IsClosed G := by
    simp only [G, ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_iInter fun x => isClosed_eq (cc.comp (cq m x)) continuous_const
  have eq : hyperHeads v e b a n p q B s = (fun d : T => v (P d s)) '' (M ∩ E ∩ F ∩ G) := by
    ext y
    constructor
    · rintro ⟨p', q', ⟨fp, fq, hb, he⟩, hp, hq, hv⟩
      let d : T := Sum.elim (fun i => p' i.val) (fun z => q' z.1 z.2.val)
      have pe (x : Baire) : P d x = p' x := read_cut fp x
      have qe (m : ℕ) (hm : m < n) (x : Baire) : Q d m x = q' m x := read_cut (fq m hm) x
      refine ⟨d, ⟨⟨⟨fun i => hb i.val, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro m hm x i
        rw [qe m hm, pe]
        exact he m hm x i
      · intro x
        rw [pe]
        exact hp x
      · intro m hm x
        rw [qe m hm]
        exact hq m hm x
      · exact (congrArg v (pe s)).trans hv
    · rintro ⟨d, ⟨⟨⟨hb, he⟩, hp⟩, hq⟩, hv⟩
      exact ⟨P d, Q d, ⟨fr (fun i => d (.inl i)), fun m _ => fr (fun i => d (.inr (m, i))),
        fun x => hb (ix x), he⟩, hp, hq, hv⟩
  rw [eq]
  have h : MeasurableSet (M ∩ E ∩ F ∩ G) :=
    ((hM.inter hE.measurableSet).inter hF.measurableSet).inter hG.measurableSet
  exact h.analyticSet.image_of_continuous (cv.comp (cp s))

end InvariantsUniversality.ProductsAndOrbit931
