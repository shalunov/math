module

public import LocalDichotomy
public import TauMeagre
public import TauKU

@[expose] public section

open Set Function Filter MeasureTheory Topology PiNat
open scoped Topology

namespace InvariantsUniversality.HKLEmbedding

open HKLColoring HKLTerminal HKLSuccessor HKLFusion

/-- The odd list pairs used by the backported Proposition 11 are exactly
the odd words of the previously checked literal Miller graph. -/
def oddWordPairs (h : (n : ℕ) → Bool → Word n) : Set (List Bool × List Bool) :=
  {p | ∃ k, k % 2 ≠ 0 ∧ p = (wordList k (h k false),wordList k (h k true))}

theorem prependWord_wordList {n : ℕ} (w : Word n) (t : Cantor) :
    prependWord (wordList n w) t = prefixed w t := by
  funext j
  by_cases hj : j < n
  · have hj' : j < (wordList n w).length := by rwa [wordList_length]
    rw [prependWord_apply_of_lt hj',prefixed,dite_eq_left hj]
  · have hj' : (wordList n w).length ≤ j := by rw [wordList_length]; omega
    rw [prependWord_apply_of_le hj',wordList_length,prefixed,dite_eq_right hj]

theorem branch_eq_prependWord {X : Type*} (D : Diagram X) (k : ℕ) (i : Bool) (t : Cantor) :
    branch D k i t = prependWord (wordList k (D.head k i) ++ [i]) t := by
  calc
    _ = prependWord (wordList (k+1) (snoc (D.head k i) i)) t :=
      (prependWord_wordList (snoc (D.head k i) i) t).symm
    _ = _ := congrArg (fun w => prependWord w t) (wordList_succ (D.head k i) i)

theorem prefix_of_cut_agrees {k m : ℕ} (w : Word k) (a : List Bool) (hm : m ≤ k)
    (ha : a.length ≤ m) (t : Cantor)
    (he : cut (prefixed w t) m = cut (prependWord a t) m) :
    a <+: wordList k w := by
  apply List.prefix_iff_eq_take.mpr
  refine List.ext_getElem (by simp only [List.length_take, wordList_length]; omega) fun j hj _ => ?_
  rw [List.getElem_take]
  have hjm : j < m := hj.trans_le ha
  have h := (cut_eq_cut_iff _ _ m).mp he j hjm
  rw [← prependWord_wordList,prependWord_apply_of_lt (by rw [wordList_length]; omega),
    prependWord_apply_of_lt hj] at h
  exact h.symm

theorem oddWordPairs_dense (h : (n : ℕ) → Bool → Word n) (hr : RichHeads h) :
    ∀ r : List Bool × List Bool, ∃ s ∈ oddWordPairs h, r.1 <+: s.1 ∧ r.2 <+: s.2 := by
  intro r
  let m := max r.1.length r.2.length
  let zero : Cantor := fun _ => false
  obtain ⟨k,hkm,hk,h₀,h₁⟩ := hr.2 m (cut (prependWord r.1 zero) m) (cut (prependWord r.2 zero) m)
  exact ⟨_,⟨k,hk,rfl⟩,prefix_of_cut_agrees _ _ hkm (le_max_left _ _) _ h₀,
    prefix_of_cut_agrees _ _ hkm (le_max_right _ _) _ h₁⟩

theorem oddWordPairs_exact {X : Type*} (D : Diagram X) {x y : Cantor} :
    (x,y) ∈ TauCeti.orientedHJ (oddWordPairs D.head) ↔
      BirthEdge D (fun k => k % 2 ≠ 0) x y := by
  constructor
  · intro h
    obtain ⟨_,⟨k,hk,rfl⟩,t,h₀,h₁⟩ := TauCeti.mem_orientedHJ_iff.mp h
    exact ⟨k,t,hk,h₀.trans (branch_eq_prependWord D k false t).symm,
      h₁.trans (branch_eq_prependWord D k true t).symm⟩
  · rintro ⟨k,t,hk,rfl,rfl⟩
    exact TauCeti.mem_orientedHJ_iff.mpr ⟨_,⟨k,hk,rfl⟩,t,
      branch_eq_prependWord D k false t,branch_eq_prependWord D k true t⟩

/-- The category step just before Proposition 11 in Miller Theorem 13:
odd edges stay in R, every even edge escapes R, so no R-class can be
nonmeager. The actual graph is meager by the verified Kuratowski–Ulam
theorem; no Fσ or closed hypothesis on R is introduced. -/
theorem graph_meagre_of_parity {A : Type*} (D : Diagram A)
    (hRich : RichHeads D.head)
    (hEq : ∀ k, k % 2 = 0 → D.head k false = D.head k true)
    (R : Setoid Cantor) (hRB : MeasurableSet (graphOf R))
    (hOdd : ∀ x y, BirthEdge D (fun k => k % 2 ≠ 0) x y → R x y)
    (hEven : ∀ x y, EvenGraph D x y → ¬ R x y) :
    IsMeagre (graphOf R) := by
  apply hRB.baireMeasurableSet.isMeagre_of_forall_isMeagre_curry_left
  intro z
  let A := {x | R z x}
  have hAB : MeasurableSet A := hRB.preimage (measurable_const.prodMk measurable_id)
  have hInv (k : ℕ) (hk : k % 2 ≠ 0) (t : Cantor) :
      branch D k false t ∈ A ↔ branch D k true t ∈ A := by
    have h := hOdd _ _ ⟨k,t,hk,rfl,rfl⟩
    exact ⟨fun h₁ => R.trans h₁ h,fun h₁ => R.trans h₁ (R.symm h)⟩
  rcases odd_zero_one D hRich hAB hInv with hm | hc
  · exact hm
  · obtain ⟨x,hx,y,hy,hedge⟩ :=
      exists_even_edge_in_nonmeagre_borel D hEq hRich hAB (not_isMeagre_of_mem_residual hc)
    exact (hEven _ _ hedge (R.trans (R.symm hx) hy)).elim

/-- The topological embedding arm, including closed range because Cantor
space is compact and the target is Hausdorff. Both directions of eventual
equality are part of the conclusion. -/
def EmbeddingArm {X : Type*} [TopologicalSpace X] (E : Setoid X) : Prop :=
  ∃ j : Cantor → X, IsClosedEmbedding j ∧
    ∀ x y, TauCeti.eZero x y ↔ E (j x) (j y)

theorem embedding_of_parity_hom {X A : Type*} [TopologicalSpace X] [T2Space X]
    {E : Setoid X} {D : Diagram A}
    (hE : AnalyticSet (graphOf E)) (hEc : AnalyticSet (graphOf E)ᶜ)
    (hRich : RichHeads D.head)
    (hEq : ∀ k, k % 2 = 0 → D.head k false = D.head k true)
    (h : HomArm D E (graphOf E)ᶜ) : EmbeddingArm E := by
  obtain ⟨φ,hφ,hEven,hOdd⟩ := h
  let R := E.comap φ
  let Φ (v : Cantor × Cantor) := (φ v.1,φ v.2)
  have hΦ : Continuous Φ := (hφ.comp continuous_fst).prodMk (hφ.comp continuous_snd)
  let : PolishSpace Cantor := by
    let f (x : Cantor) : Baire := fun n => if x n then 1 else 0
    have hc : Continuous f := continuous_pi fun n =>
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℕ) else 0)).comp
        (continuous_apply n)
    have hi : Injective f := by
      intro x y h
      funext n
      have h' := congrFun h n
      change (if x n then 1 else 0) = (if y n then 1 else 0) at h'
      cases hx : x n <;> cases hy : y n <;> simp_all
    exact (hc.isClosedEmbedding hi).polishSpace
  let : PolishSpace (Cantor × Cantor) := inferInstance
  have hRa : AnalyticSet (graphOf R) := hE.preimage hΦ
  have hRca : AnalyticSet (graphOf R)ᶜ := hEc.preimage hΦ
  have hm : IsMeagre (graphOf R) := graph_meagre_of_parity D hRich hEq R
    (hRa.measurableSet_of_compl hRca)
    (fun x y he => hOdd x y (Relation.EqvGen.rel _ _ he)) hEven
  let C : Set (Cantor × Cantor) := {v | φ v.1 = φ v.2}
  have hC : IsClosed C := isClosed_eq (hφ.comp continuous_fst) (hφ.comp continuous_snd)
  have hCR : ∀ p ∈ C, R p.1 p.2 := by
    intro p hp
    change E (φ p.1) (φ p.2)
    exact (show φ p.1 = φ p.2 from hp) ▸ E.refl (φ p.1)
  obtain ⟨ψ,hψ,havoid,hreduce⟩ := TauCeti.exists_continuous_reduction_eZero_of_isClosed
    (oddWordPairs_dense D.head hRich) hm
    (fun {y z} hz => hOdd y z (Relation.EqvGen.rel _ _ (oddWordPairs_exact D |>.mp hz))) hC hCR
  have hInj : Injective (φ ∘ ψ) := by
    intro x y he
    by_contra hne
    exact havoid hne he
  exact ⟨φ ∘ ψ,(hφ.comp hψ).isClosedEmbedding hInj,hreduce⟩

/-- Eventual equality does not have a Borel classifier. An allegedly
residual E₀ class cannot meet its global bitwise-complement image. -/
theorem not_smooth_eZero : ¬ Smooth TauCeti.eZero := by
  classical
  rintro ⟨f,hf,hr⟩
  obtain ⟨head,hh,_⟩ := exists_richHeads
  let D := sourceDiagram head
  have hodd (k : ℕ) (t : Cantor) :
      TauCeti.eZero (branch D k false t) (branch D k true t) := by
    rw [TauCeti.eZero_iff,eventually_atTop]
    refine ⟨k+1,fun j hj => ?_⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [branch,prefixed_tail]
  obtain ⟨z,hz⟩ := odd_borel_generically_constant D hh hf
    (fun k _ t => (hr _ _).mpr (hodd k t))
  let flip (x : Cantor) : Cantor := fun j => !(x j)
  have hflip : Continuous flip :=
    continuous_pi fun j => (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply j)
  have hinv : LeftInverse flip flip := fun x => funext fun j => Bool.not_not (x j)
  let H : Cantor ≃ₜ Cantor :=
    { toFun := flip, invFun := flip, left_inv := hinv, right_inv := hinv,
      continuous_toFun := hflip, continuous_invFun := hflip }
  have hShift : ∀ᶠ x in residual Cantor, f (flip x) = z :=
    tendsto_residual_of_isOpenMap H.continuous H.isOpenMap hz
  have hgood : {x : Cantor | f x = z ∧ f (flip x) = z} ∈ residual Cantor :=
    (show ∀ᶠ x in residual Cantor, f x = z from hz).and hShift
  obtain ⟨x,hx,hy⟩ := (dense_of_mem_residual hgood).nonempty
  have h := (hr x (flip x)).mp (hx.trans hy.symm)
  rw [TauCeti.eZero_iff,eventually_atTop] at h
  obtain ⟨n,hn⟩ := h
  have hbad : x n = !(x n) := hn n le_rfl
  cases hb : x n <;> simp [hb] at hbad

/-- Full Harrington–Kechris–Louveau dichotomy, Miller Theorem 13, for a
bi-analytic equivalence relation on a Hausdorff space with its Borel
structure. The second arm is a continuous closed embedding, not merely a
homomorphism or an arbitrary Borel reduction. -/
theorem hkl_dichotomy {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (E : Setoid X)
    (hE : AnalyticSet (graphOf E)) (hEc : AnalyticSet (graphOf E)ᶜ) :
    (Smooth E ∨ EmbeddingArm E) ∧ ¬ (Smooth E ∧ EmbeddingArm E) := by
  refine ⟨?_,?_⟩
  · obtain ⟨h,hr,he⟩ := exists_richHeads
    have hSymm (x y : X) (hp : (x,y) ∈ (graphOf E)ᶜ) : (y,x) ∈ (graphOf E)ᶜ :=
      fun hny => hp (E.symm hny)
    rcases (local_miller_dichotomy E (graphOf E)ᶜ hE hEc hSymm h hr he).1 with hc | hhom
    · obtain ⟨F,hEF,hF,c,hc,hproper⟩ := hc
      exact Or.inl (smooth_of_local_coloring hEF hE hEc hF ⟨c,hc,hproper⟩)
    · exact Or.inr (embedding_of_parity_hom hE hEc hr he hhom)
  · rintro ⟨⟨f,hf,hsep⟩,j,hj,hred⟩
    exact not_smooth_eZero ⟨f ∘ j,hf.comp hj.continuous.measurable,
      fun x y => (hsep _ _).trans (hred x y).symm⟩

/-- Purely measurable form on a standard Borel space, by stock Polish
upgrade. The topology-sensitive embedding remains separately available. -/
theorem hkl_standardBorel {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (E : Setoid X) (hE : MeasurableSet (graphOf E)) :
    (Smooth E ∨ ∃ r : Cantor → X, Measurable r ∧ Injective r ∧
      ∀ x y, TauCeti.eZero x y ↔ E (r x) (r y)) := by
  let := upgradeStandardBorel X
  rcases (hkl_dichotomy E hE.analyticSet hE.compl.analyticSet).1 with h | ⟨j,hj,hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨j,hj.continuous.measurable,hj.isEmbedding.injective,hr⟩

end InvariantsUniversality.HKLEmbedding
end
