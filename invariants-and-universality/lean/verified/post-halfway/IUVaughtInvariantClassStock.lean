import IUVaughtInvariantCosetStock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open MarkedFreeze.ExhaustionRoster (IsPi03 isPi03_of_bank)
open scoped Classical Topology
noncomputable section
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
variable {X : Type v} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]
variable {Y : Type z} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem closed_preimage_coset_gate (B : QuotientChartBasis.{u,w} G)
    (r : X→Y) (U : ℕ→Set Y) (hU : IsTopologicalBasis (range U))
    (roots : ℕ→VaughtCode X) (hroot : ∀ i,(roots i).read = r ⁻¹' U i)
    {F : Set Y} (hF : IsClosed F) (b : FiberIndex B) (p : GateGraph B roots) :
    p.val.1∉deltaOn B (r ⁻¹' Fᶜ) b ↔
      ∀ i : ℕ,U i⊆Fᶜ→p.val.2 ⟨roots i,VaughtCode.root_mem_codeBank roots i⟩ b=false := by
  let W (i : ℕ) : Set X := if U i⊆Fᶜ then r ⁻¹' U i else ∅
  have hW : r ⁻¹' Fᶜ = ⋃ i,W i := by
    ext x
    constructor
    · intro hx
      have hx' : r x∈Fᶜ := hx
      obtain ⟨A,⟨i,hi⟩,hA,hsub⟩ := hU.exists_subset_of_mem_open hx' hF.isOpen_compl
      have hs : U i⊆Fᶜ := hi.symm ▸ hsub
      exact mem_iUnion.mpr ⟨i,by
        rw [show W i=r ⁻¹' U i from ite_eq_left hs]
        exact hi.symm ▸ hA⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      by_cases hs : U i⊆Fᶜ
      · exact hs (by simpa only [W,ite_eq_left hs,mem_preimage] using hi)
      · simp [W,hs] at hi
  have hBit (i : ℕ) :
      p.val.2 ⟨roots i,VaughtCode.root_mem_codeBank roots i⟩ b=false ↔
        p.val.1∉deltaOn B (r ⁻¹' U i) b := by
    rw [gateGraph_bits_exact B roots p (roots i) (VaughtCode.root_mem_codeBank roots i)]
    unfold actualVaughtBits
    dsimp only
    rw [hroot]
    split_ifs <;> simp_all
  rw [hW,deltaOn_iUnion]
  constructor
  · intro h i hi
    apply (hBit i).mpr
    intro hx
    exact h (mem_iUnion.mpr ⟨i,by simpa only [W,ite_eq_left hi] using hx⟩)
  · intro h hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    by_cases hu : U i⊆Fᶜ
    · exact (hBit i).mp (h i hu) (by simpa only [W,ite_eq_left hu] using hi)
    · have hf : p.val.1∈deltaOn B ∅ b := by simpa only [W,ite_eq_right hu] using hi
      have hempty : {g : G | g • p.val.1∈(∅ : Set X)}∩fiberAt B b=∅ := by ext g; simp
      exact hf (hempty.symm ▸ (show IsMeagre (∅ : Set G) by simp [IsMeagre]))

theorem lifted_invariant_borel_read_pi03 (B : QuotientChartBasis.{u,w} G) [∀ n,Countable (B.K n)]
    (r : X→Y) (mr : Measurable r) (U : ℕ→Set Y) (hU : IsTopologicalBasis (range U))
    (roots : ℕ→VaughtCode X) (hroot : ∀ i,(roots i).read = r ⁻¹' U i)
    {A : Set Y} (hA : IsPi03 A) (hInv : ∀ (s : G) (x : X),r (s • x)∈A↔r x∈A) :
    IsPi03 {p : GateGraph B roots | r p.val.1∈A} := by
  obtain ⟨F,hF,rfl⟩ := hA
  let : Countable (FiberIndex B) := inferInstanceAs (Countable (Σ n,B.K n))
  let : Nonempty (FiberIndex B) := ⟨⟨0,1⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ×FiberIndex B)
  let C (q : ℕ×FiberIndex B) (i : ℕ) : Set (GateGraph B roots) :=
    if fiberAt B (e i).2⊆fiberAt B q.2 then
      ⋂ n : {n : ℕ // U n⊆(F q.1 (e i).1)ᶜ},
        {p | p.val.2 ⟨roots n,VaughtCode.root_mem_codeBank roots n⟩ (e i).2=false}
    else ∅
  have hc (q : ℕ×FiberIndex B) (i : ℕ) : IsClosed (C q i) := by
    dsimp only [C]
    split_ifs
    · exact isClosed_iInter fun _=>(bitClosed B roots _ _ false).preimage continuous_subtype_val
    · exact isClosed_empty
  have hC : {p : GateGraph B roots | r p.val.1∈(⋂ m,⋃ j,F m j)} = ⋂ q,⋃ i,C q i := by
    ext p
    change r p.val.1∈(⋂ m,⋃ j,F m j) ↔ _
    rw [invariant_read_pi03_coset B r mr F hF hInv]
    constructor
    · intro h
      refine mem_iInter.mpr (fun q=>?_ )
      obtain ⟨j,b,hb,hC⟩ := h q.1 q.2
      obtain ⟨i,hi⟩ := he (j,b)
      have he₁ : (e i).1=j := congrArg Prod.fst hi
      have he₂ : (e i).2=b := congrArg Prod.snd hi
      refine mem_iUnion.mpr ⟨i,?_⟩
      simp only [C,he₂,ite_eq_left hb,mem_iInter,mem_ofPred_eq]
      intro n
      have hn : U n.val⊆(F q.1 j)ᶜ := by simpa only [he₁] using n.property
      exact (closed_preimage_coset_gate B r U hU roots hroot (hF q.1 j) b p).mp hC n hn
    · intro h m a
      obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp h (m,a))
      refine ⟨(e i).1,(e i).2,?_⟩
      by_cases hsub : fiberAt B (e i).2⊆fiberAt B a
      · simp only [C,ite_eq_left hsub,mem_iInter,mem_ofPred_eq] at hi
        exact ⟨hsub,(closed_preimage_coset_gate B r U hU roots hroot (hF m _) _ p).mpr
          (fun n hn=>hi ⟨n,hn⟩)⟩
      · simp [C,hsub] at hi
  rw [hC]
  exact isPi03_of_bank C hc

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.lifted_invariant_borel_read_pi03
